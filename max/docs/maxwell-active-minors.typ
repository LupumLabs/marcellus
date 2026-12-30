#set document(title: "Excluding an active Coulomb pole below linear log depth")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let aw = link("maxwell-active-witnesses.typ")[stationary witness theorem]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball theorem]
#let pj = link("maxwell-pair-jensen.typ")[pair inequalities]
#let ng = link("maxwell-null-graph.typ")[null graph theorem]
#let dp = link("maxwell-distance-priority.typ")[distance priority proof]
#let pd = link("maxwell-projection-disks.typ")[projection disk estimates]
#let gl = link("maxwell-green-levels.typ")[Green level proof]
#let td = link("maxwell-transfer-depth.typ")[depth transfer]
#let card = math.op("card")
#let diam = math.op("diam")
#let re = math.op("Re")
#let intt = math.op("int")
#let ii = math.upright("i")
#let db = $partial_(overline(t))$

= Excluding one active pole

In the counting problem for signed Coulomb
equilibria consider a large component high
up in the Green function of all the physical
marks. The #aw shows that a charge at
logarithmic depth above a sufficiently large
power of the number of sites has negligible
field contribution there.

We give a *sublinear* threshold under the same
site margins and with arbitrary nonzero strengths.
The argument selects a high level where one pole
nearly maximizes its distance depth. The #pj then
protect all the other roots needed in a model of
the field. The #ng gives a transverse coefficient
on the graph of one field equation.

We use the coefficient in a sign test on local
analytic graphs. The number of graph charts can
be exponential in a fractional power of the
number of sites. A Green estimate for overlaps
will only pay for nearby charts. These are
paper results. Inactive poles can still have
very small denominators.

#pagebreak()
= Data

Fix $A,m>=1$, $c>0$. Use $n>=4$ real sites
$p_i$ in the unit ball in three dimensions,
with least singular value at least $(n+2)^(-A)$
for every four distinct columns among
$
          (1,p_i,norm(p_i)^2), quad (0,0,1) .
$
The last column has zero middle block. Use
nonzero complex charges normalized by
$abs(q_i)<=abs(q_1)=1$. Put $ell=log(n+2)$,
$D_i=-log abs(q_i)$ and
$
 u=z dot z, quad b_i=p_i-p_1, quad k_i=norm(b_i)^2, \
 G_i=1-2b_i dot z+k_i u=v_i^2!=0, quad v_1=1, \
 s_i=-log abs(G_i), quad C_i=(z-u b_i,z times b_i), \
 lambda_i=q_i/v_i^3, quad W_i=lambda_i C_i, quad
                         H_I=sum_(i in I) W_i .
$
Use bilinear products and Hermitian norms,
$z in CC^3$, and write $H$ for the full sum.

Use the normalization of the curve of the #pa
cut by two fixed rows on $H$, and the region
$Omega={norm(H)<r}$ for regular $1<r<2$.
As in the #ee mark one point per off-site
real equilibrium $x$, with positive roots and
$z=(x-p_1)/norm(x-p_1)^2$. Let $g$ be the sum
of the positive Green functions in $Omega$
with these poles, each of unit logarithmic
weight.

All assertions are for sufficiently large $n$
depending only on $A,m,c$. Constants $C$ may
increase and depend only on these parameters.

#pagebreak()
= The conclusion

*Theorem.* On every connected subset $S$ of
$ {g>=exp(c n)}$ with $diam z(S)>=exp(-n^m)$,
$
 D_j>=n^(0.90) quad ==> quad
                 norm(W_j)<exp(-n^(0.002)) .                 quad (1)
$
More precisely, put $B=ceil(exp(n^(0.005)))$.
For $n^(0.90)<=D_j<=B$ we have
$
                    abs(lambda_j)<exp(-2n^(0.002)) .         quad (2)
$
All the conclusions hold simultaneously on $S$.
Thus for $P_0={i:D_i<n^(0.90)}$ we have
$norm(H_(P_0))<=2n exp(-n^(0.002))$ there.

For every $epsilon>0$ the same estimates apply
at all but at most $exp(epsilon n)$ physical
marks, taking $c$ sufficiently small. Indeed
take a regular level $F in [e^(c n),2e^(c n)]$.
At a mark all but at most one $G_i$ are positive
and at least $n^(-C)$. This follows from
$G_i=k_i (z-y_i) dot (z-y_i)$ for $i!=1$ with
$y_i=b_i/k_i$, since the inverted sites have
polynomial separation by the margins.
In a component above $F$ of smaller diameter
in $z$ than in the theorem the corresponding
roots stay in their right half-planes up to the
boundary by continuity. The possible exceptional
label and four choices of half-plane suffice to
cover such exits. By (1) of the #ee the number
of marks in these components is at most
$n^C (1+F)$. This proves the assertion. We obtain
no count here of the remaining marks.

#pagebreak()
= Selecting levels

On $overline(Omega)$ we use
$
 norm(H)<=r e^(-g), quad
 norm(z)+max_i (abs(G_i)+norm(W_i))<=n^C, \
                         -C ell<=s_i<= D_i+C ell .          quad (3)
$
These are the bounds on page two of the #aw.
Even for arbitrary complex $z$ of norm at most
$n^C$ at most three $abs(G_i)$ are below
$n^(-C')$ for $C'$ sufficiently large, by the #pa.
Take the component containing $S$ above each
of our levels below $e^(c n)$, including its
closure when taking maxima.

Throughout the component above $e^(c n/2)$
the terms with $D_i>B$ satisfy
$norm(W_i)<e^(-n^2)$ by the #aw with $a=2$,
using lower level $e^(c n/4)$ and decreasing
its rate constant. Thus it suffices to prove
(2). Fix $j$ in its range.

For two regular levels $F<F'$ in
$[e^(c n/4),e^(c n)]$ with ratio at least
$exp(n^(0.86))$, call a point of $g>=F'$
exceptional if some packet has exit probability
at least $exp(-n^(0.85))$ from $ {g>F}$.
A packet specifies one open half-plane through
zero for each root. By (5) of the #ee and (3)
the exceptional projections in $z$ lie in balls
of total radii at most
$
                       exp(-exp(n^(0.86)/2)) .              quad (4)
$
A window below prescribes angular distance
at most $pi/5$ from a direction for each root.
It is contained in a packet.

#pagebreak()
= Leaving a vertex

A point in the closure of our upper component
can be replaced within $2e^(-4B)$ in $z$ by a
nonexceptional interior point. Indeed start
arbitrarily close in the component and follow a
path there to displacement $e^(-4B)$, possible
by the diameter hypothesis. The displacement
interval cannot be covered by the projections
of (4) under this distance function. This works
also for any fixed number of such collections.
By (3) the change of any $s_i$ with $D_i<=B$ is
at most $e^(-2B)$.

There is a constant $C_1$ for which throughout
our component above $e^(c n/2)$
$
                      s_j<=2 D_j/3+C_1 ell .               quad (5)
$
To see this, consider the region
$s_j>2 D_j/3+C_2 ell$ for a large fixed $C_2$.
There $abs(lambda_j)$ is large, so $C_j$
is small by (3). More explicitly,
$
   norm(z-y_j)<=n^C (norm(z-u b_j)+abs(G_j)) .
$
This follows by substitution in $G_j$.
Thus the region lies in a sufficiently small
inverse polynomial ball about $y_j$ that all
other $G_i$ stay in disks avoiding zero.

If the depth exceeds this threshold by two,
take two regular levels near $e^(c n/3)$ and
$e^(0.45c n)$ and replace the point as above.
Stop at the lower level or the threshold.
The bounded harmonic $s_j$ gives probability
at least $1/(2B)$ to a level exit by (3).
Along such paths all other root choices are
fixed within half-planes. Four packets suffice,
contradicting nonexceptionality. This proves (5).

#pagebreak()
= A cap near the maximum

Suppose (2) fails somewhere in $S$. Select
$floor(n^(0.13))$ successive blocks of four
regular levels in $(e^(c n/2),e^(c n))$,
all successive ratios at least $exp(n^(0.86))$.
This is possible since $0.13+0.86<1$.
The maxima of $s_j$ on the corresponding
closed components decrease by a total of
$O(n^(0.002)+ell)$ by (5) and the failure
of (2). In one block the decrease is therefore
$o(tau)$ for
$
                         tau=n^(-0.12) .
$
Write the four levels as $F_0<F_1<F_2<F_3$
and the respective open components as $V_a$,
$0<=a<=3$. Put $m_a=max_(overline(V_a)) s_j$
and $m_*=m_1$. Then
$
              m_*=2D_j/3+O(n^(0.002)+ell) .
$
On the cap
$
                 Q in overline(V_1), quad s_j>=m_*-tau        quad (6)
$
we claim for $i!=j$, $D_i<=B$ that
$
            s_i<=K+C (1+D_i) tau/D_j+C/B, quad
                        K=C_0 ell^9 .                        quad (7)
$
Here $C_0$ is sufficiently large in the #pj.
Use their (6) with $theta=0.005$, $rho=0.84$,
and levels $F_0,F_1$. Replace $Q$ within
$2e^(-4B)$ as on page five to avoid (3)
of that proof, which is also small enough.
If $i=1$ or the new $s_i<=K$ there is
nothing to show.

#pagebreak()
= The retained charges

Otherwise apply that inequality on the component
of $s_i,s_j>K$ through the new point in $V_0$.
Take
$
           X_j=m_0, quad X_i=max(K+1,2D_i/3+C ell).
$
These are valid bounds on its internal boundary
by page six of the #pj. Multiplication by
$X_i-K$ gives
$
 s_i-K<=frac(X_i-K,m_0-K)(m_0-s_j+2/B)+2/B .
$
This implies (7) after the replacement error.
Set
$
          R=n^(1.01), quad P={i:D_i<=R} union {j} .
$
Throughout (6) we have
$
    s_i<=K+1 quad (i in P without {j}), quad
                       norm(H_P)<=e^(-0.9R) .                quad (8)
$
Indeed $R tau/n^(0.90)=n^(-0.01)$. For omitted
$D_i<=B$ we get $s_i=o(D_i)$ uniformly, so
$norm(W_i)<=e^(-0.99D_i)$ by the formula on
page two. Use page four for the others.

We next choose a point $Q_0 in V_2$ outside
the exceptions of (4) for $F_1,F_2$, with
$
     s_j>=m_*-10^(-6) tau, quad norm(z-y_j)>=n^(-C) .        quad (9)
$
Start in $V_3$ with $s_j>=m_*-o(tau)$,
avoiding (4) for $F_2,F_3$ by page five.
If inside the small ball about $y_j$ used
there, stop on leaving it, leaving $V_2$
or reaching $s_j=m_*-10^(-7) tau$.

#pagebreak()
= An actual region

The probability of the last stop is $o(1)$
by harmonicity and $s_j<=m_*$ on
$overline(V_2)$. Level exits while in the
closed ball use only four packets, hence
also have probability $o(1)$. We obtain a
point in $V_2$ away from $y_j$ with the
required depth slack. Replace once more
as on page five to obtain (9).

Fix a coordinate $h$ and a unit row $L$
on $CC^6$ such that at $Q_0$
$
          abs(z_h-y_(j,h)), abs(L C_j)>=n^(-C) .
$
Use the inequality on page five and the small
$G_j$. Set
$
            a=n^(0.003), quad w=e^(D_j/3)v_j .
$
Let $U$ be the component through $Q_0$ in
$V_1$ where
$
          s_j>m_*-tau, quad
          abs(z_h-y_(j,h)), abs(L C_j)>e^(-a) .              quad (10)
$
We will prove there is a continuous test on
$overline(U)$ with values in $[0,1]$,
subharmonic inside, vanishing at every
internal wall of (10), and with
$
    "value at" Q_0 >= e^(-E), quad
    "positive set covered by" <= e^E "windows", \
                E=O(n^(5/6) ell^5).                         quad (11)
$
This suffices. Stopping Brownian motion on
leaving $U$ gives only exits on $partial V_1$
for positive values, with no smoothness needed
on the internal walls. Thus some packet has
exit probability at least $e^(-2E)$ from $V_1$.
This contradicts (9) for large $n$ since
$2E<n^(0.85)$.

#pagebreak()
= A holomorphic projection

Use $x=z_h$ and a unitary frame $(y,t)$ in
the other two coordinates. Embed the model in
$
            Z=(t,y,x,w,(v_i)_(i in P without {j})) .
$
Impose the equations
$
 v_i^2=G_i quad(i in P without {j}), quad v_1=1, \
              G_j=e^(-2D_j/3)w^2, quad L H_P=0 .            quad (12)
$
Here the multiplier $lambda_j$ is
$(q_j/abs(q_j)) w^(-3)$. Use only nonzero roots.
Write $s_j=2D_j/3-2 log abs(w)$ on this model.

Project every point of $overline(U)$ to (12)
keeping $y,t$ and moving $Z$ by at most
$e^(-0.8R)$. This is well defined and holomorphic
locally. Indeed $w$ and its reciprocal are at
most $exp(O(n^(0.002)+ell))$ by (6). Take
the other roots on their local branches, using
(8). In the equations for $x,w$ the first row
has derivatives
$
                 2 k_j (x-y_(j,h)), quad -2e^(-2D_j/3)w ,
$
and the second has $w$ derivative
$-3 lambda_j L C_j/w$. Thus the Jacobian has
inverse bounded by $e^(C a)$. The same bound
holds on derivatives through order two on a
ball of radius $e^(-C a)$, enlarging $C$.
Use Taylor's estimate and contraction with
the inverse at the center, taking a smaller
ball of such a radius for uniqueness. The
residual bound (8) gives the stated movement.
The local solutions agree near each actual
point by this uniqueness.

#pagebreak()
= Controlled charts

Write $I=P without {j}$ and use $Z$ also for
the projected actual points. On (12) set
$
 cal(A)=max lr((
 frac(norm(z),n^(C_3)), max_(i in I) frac(e^(-2K),abs(G_i)),
 frac(e^(-a),2 abs(L C_j)), frac(e^(-a),2 abs(x-y_(j,h)))
 )), \
 cal(A)_* = max lr((cal(A),frac(m_*-s_j,2 tau),
                 10^6 frac(s_j-m_*,tau))) .
$
Choose $C_3$ sufficiently large. The projections
have $cal(A)_*<=1$ by (8), (10) and the movement
bound. We work in $cal(A)_*<3$. Its closure is
compact, with $norm(Z)<=e^(C a)$. In estimates
on this set write $J$ for a changing bound
$e^(C a)$.

Every point here has a uniform graph chart over
$(y,t)$ on a bidisk of radius $1/J$ with first
and second derivatives bounded by $J$. In the
embedded ball of a possibly smaller such radius
there is only this sheet. The proof on page
nine applies throughout, since all the required
inverse bounds are still $J$. The charts agree
by uniqueness on small overlapping neighborhoods
of close centers. Use slightly enlarged bounds
for the functions on charts even at the edge
of the controlled set. All entries of $H_P$ and
their first derivatives are bounded by $J$.

At the projected $Q_0$ use (3) of the #ng
on the retained list. Its geometry parameter
can be $C a$ by (8), (9), the site margins
and (6), and $s_j>=c' n^(0.90)$ with $c'>0$.
The graph there is (12) locally by uniqueness.

#pagebreak()
= Two launch estimates

Put
$
             b_0=n^(0.006), quad T=n^(1.008) .
$
Choose the entry $f$ of $H_P$ and frame with
$y$ along the direction supplied on page ten.
At the projected launch the supremum of $abs(f)$
on the $y$ disk of radius $e^(-100 b_0)$ is at
least $exp(-C n b_0)$ by the coefficient estimate
and Cauchy's formula. Consequently on the
concentric circle of radius $e^(-50 b_0)$,
$
               "mean" log abs(f)>=-C n b_0=-o(T).             quad (13)
$
Apply the Poisson bound at a point realizing the
supremum to the nonpositive subharmonic
$log abs(f)-log J$. Zeros on the circle are
allowed by truncation. Throughout the projected
actual region $abs(f)<=e^(-0.7R)$ by (8) and
the projection estimate.

We also need a cyclic weight as in the #td.
Take the cyclic order of
#link("maxwell-contact-transfers.typ")[contact transfers],
restricted to $I$. Choose $abs(alpha_l)=1$ so
$u_l=alpha_l v_l$ is positive at the projected
launch and put
$
    W=product_(l arrow.r k)
      lr((abs(frac(1+u_l/u_k,2))^2+n^(-4)))^(1/2),
        quad X=n^(2/3)ell+K .
$
Thus $log W$ is plurisubharmonic and Lipschitz
with bound $J$ on small charts. By the geometric
mean $W>=1$ at launch.

#pagebreak()
= How many sheets are needed

We have $log W<=C X$ on $cal(A)_*<3$. Moreover
the roots on $I$ with $log W>=-C' X$ there are
covered by $exp(O(X))$ windows, for every fixed
$C'$. We give details as in (20) of the
#link("maxwell-deep-cone.typ")[deep cone proof].

The total variation of $log abs(v_l)$ on the
cycle is $O(X)$, integrating the $O(n^(2/3))$
edge crossings of modulus thresholds down to
$n^(-C)$ and then using that only three roots
can be smaller, and $s_l<=2K+O(1)$. Hence
the product of the factors
$
                (abs(u_l)^2+abs(u_k)^2)/(2abs(u_k)^2)
$
is at most $exp(C X)$. Dividing $W^2$ edge by
edge by these factors leaves
$
              frac(1+epsilon_l epsilon_k d_(l k),2)
                         +O(n^(-4)), quad abs(d_(l k))<=1,
$
where $epsilon_l$ is a sign from a fixed
half-open choice of square root. The numbers
$d_(l k)$ are twice the real part of the product
of the reference values, one conjugated, divided
by the sum of their squared moduli.

Round them to mesh $1/n$ and add $2/n$ per
factor to bound from above. The sum of this
product over signs is bounded by a constant
since only the empty and full edge selections
survive expansion. A singleton is immediate.
There are polynomially many rounded lists
jointly with angular sectors of width $pi/8$
for the reference choices, by polynomial sign
conditions in the six real coordinates of $z$,
eliminating at most two radicals in fixed
degree per test. This proves both claims.

#pagebreak()
= One budget on the graphs

For a sufficiently large $C_4$ put
$
 psi=&10 lr((frac(s_j-m_*,tau)-10^(-5)))
              +frac(log W-C_4 X,10^4 C_4 X) \
      &+frac(10,a) lr((log abs(L C_j)
                         +log abs(x-y_(j,h))-C_4 ell)) .
$
This is nonpositive and plurisubharmonic on
$cal(A)_*<3$, with local Lipschitz bound $J$.
It is at least $-0.01$ at the projected launch
by (9). At projections from any wall of (10)
it is below $-3$, even after the movement of
page nine. Also $psi>=-3$ implies
$log W>=-C X$.

For $b>=b_0$ use the graph chart to put
$
 cal(D)_(b)(Z)=T(1+psi(Z))+
   integral_0^(2pi) log abs(f(y+e^(-b+ii theta),t))
                      frac(dif theta,2pi) .                  quad (14)
$
These functions are plurisubharmonic by circle
averaging, continuous with value $-infinity$
allowed. Indeed at a fiber not identically zero,
factor the zeros on a slightly larger disk with
zero-free boundary. The roots vary continuously
as a multiset, and the remaining factor is a
unit by Weierstrass preparation or the Cauchy
formula. At an identically zero fiber use
uniform smallness. Local charts give the same
averages by uniqueness and $e^(-b_0)<<1/J$.

Throughout the graphs $cal(D)_b<=T+log J$. On
projected actual points $cal(D)_(4T)<=0$ by page
eleven and the derivative bound, since $T=o(R)$.

#pagebreak()
= Maximizing the precision

On fibers not identically zero write $m_s$ for
the number of zeros of $f$ within $e^(-s)$ of
$y$ with multiplicity, on its chart sheet.
Jensen's formula gives
$
       cal(D)_b-cal(D)_d=integral_b^d m_s dif s
                           quad (b_0<=b<=d) .                quad (15)
$
Use the geometric grid starting at $b_0$,
ratio $r_*=51/50$, through its first value above
$2T$. On projected actual points put
$
               Phi=max(0,max_b b cal(D)_b) .
$
This is continuous and at most $4T^2$. If
$cal(D)_b>0$ there is a zero within $e^(-b)$
by (15) with $d=4T$. Then
$cal(D)_b<=T+log J-(b-b_0)$, so the last grid
value gives no positive term. At $Q_0$ we have
$Phi>=30 b_0 T$ by (13) at the grid point
just below $50 b_0$, using monotonicity.
On the walls of (10), $Phi=0$.

As in pages six and seven of the #dp, set
$gamma=kappa=10^(-5)$. Take successive priority
bands $[p,(1+gamma)p)$ from $10 b_0 T$ through
$4T^2$, with ratio $1+gamma$. For a band and
an interior grid point $b$ put
$
     h_b=b cal(D)_b/p, quad d=p/b^2, quad
                         R_l=e^(-(1+l kappa)b) .
$
Call an actual point in the band a launch for
$b$ if $b cal(D)_b=Phi$. Every actual point in
the band has such a scale since the initial
scale gives at most $2b_0 T$.

#pagebreak()
= A surface of nearby zeros

The following implication holds on the actual
region, evaluating all functions at the projection.
$
 Phi<(1+2gamma)p, quad h_b>=1-11gamma \
   ==> quad m_((1-10kappa)b)<1.04d, quad
                        m_((1+10kappa)b)>0.97d .             quad (16)
$
Indeed (15) on $[b/r_*,b]$ bounds the first
count divided by $d$ by
$
     frac((1+2gamma)r_*-(1-11gamma),1-1/r_*-10kappa) .
$
On $[b,r_* b]$ the first $10kappa b$ costs at
most $1.04d$ per unit. The lower bound for
the second count divided by $d$ is therefore
$
   frac(1-11gamma-(1+2gamma)/r_*-1.04 dot 10kappa,
                                     r_*-1-10kappa) .
$
These are strictly inside the stated bounds.

Use the following open set of witnesses in (12),
independently of actual points. In each count
use the zeros on the chart sheet in this fiber,
with multiplicity.
$
 cal(A)_*<2, quad 1-10gamma<h_b<1.5, \
    card { abs(y_"zero"-y)<R_6 }>0.80d, \
    card { abs(y_"zero"-y)<=R_(-6) }<1.35d .                 quad (17)
$
The inequalities are open by local factorization.
In particular the scalar germ cannot vanish
identically in this fiber. All witnesses satisfy
$psi>=-2$ and thus the windows of page twelve.

#pagebreak()
= Identifications and compact subsets

Identify witnesses with equal $t$, on the same
local sheet and within $R_(-3)$ in $y$. The
sheet convention means using one chart at this
scale, equivalently imposing also embedded
distance $<=e^(-b/2)$ by page ten. Even five
times the distance tolerances imply distance
below $2R_6$ in $y$. Otherwise the inner lists
are disjoint and contribute more than $1.60d$
to one outer list. This proves transitivity,
with embedded distance at most $2J R_6$.

The quotient is a Riemann surface with coordinate
$t$, as on page eight of the #dp. Saturations
of open sets are open by moving equivalent
witnesses with fixed $y$ in their charts. Small
bidisks therefore project to coordinate disks.
The quotient is second countable, and distinct
classes over one $t$ have disjoint neighborhoods
by the strict distance gain.

Define compact sets $K_0,K_1$ on this surface
as images of the following closed witness tests
in place of (17).
$
 cal(A)_*<=v, quad l<=h_b<=h, \
 card {abs(y_"zero"-y)<=R_i}>=u d, \
 card {abs(y_"zero"-y)<R_(-i)}<=w' d, \
 mat(delim: #none,
      v,l,h,i,u,w';
      1.8,1-9gamma,1.4,7,0.82,1.30;
      1.5,1-8gamma,1.3,8,0.84,1.25
 ) .
$
Use compactness on page ten and continuity at
finite levels on page thirteen. We have
$K_1 subset intt K_0$, and all launches for
this band and scale project into $K_1$ by (16).

#pagebreak()
= Local root estimates

Take a relatively compact domain $O$, possibly
disconnected, with analytic boundary, containing
$K_1$ and with closure in $intt K_0$. Use a
smooth cutoff and a regular value, then approximate
boundary loops in $t$ by trigonometric polynomials
in $C^1$ and lift locally as on page nine of the
#dp. Empty $K_1$ requires no test.

At any witness take a uniform chart of bidisk
radius $20r$, $r=e^(-C_5 a)$, with room to spare
in the chart and uniqueness estimates on page
ten. At this $t$, $abs(f)$ is at least $e^(-2T)$
somewhere within $e^(-b)$ of $y$ by (14). Thus
there are only $O(T)$ zeros within $8r$ by
Jensen about that point. On some circle about
$y$ of radius in $[3r,4r]$ all distances to those
zeros are at least $c' r/T$ with a fixed $c'>0$.
On this circle $abs(f)>=e^(-n^C)$.

Indeed remove the zeros by Blaschke factors
in a disk about $y$ of radius in $[6r,7r]$ with
zero-free boundary. The remaining unit has
log modulus at most $log J$ by the maximum
principle and at least $-2T$ at the stated point.
Harnack's inequality gives a lower bound $-C T$
for that logarithm out to $5r$. Each removed
factor costs at most $C ell$ in negative log
on the chosen circle. Its truncated logarithm
in the average (14) uses
$log max(abs(y-y_"zero"),e^(-b))$ for the
numerator, up to the fixed normalization.

#pagebreak()
= Stability at a witness

For movement of the averaging center in this
fiber by at most $r$ we have
$
   abs(h_(b)(y',t)-h_(b)(y,t))<=J e^b abs(y'-y).                 quad (18)
$
Indeed the truncated terms on page seventeen
are Lipschitz with bound $e^b$, and the unit
and denominator terms have log modulus gradient
$O(T/r)$ in sum by harmonic estimates.

There is a fixed $V=n^C>=1000T$ such that for
$t$ movement up to $10 e^(-V)$ with fixed $y$
the roots within the chosen circle admit a
matching to the central list with displacements
$<=e^(-100T)$. The same holds for perturbations
of $f$ on the chart of sup norm at most $e^(-V)$.
Indeed, outside disks of radius $e^(-200T)$
about central zeros, the Blaschke proof gives
a lower bound $e^(-n^C)$ out to $4r$ with an
exponent chosen before $V$. Use Cauchy's bound
on the change, then Rouché on the circle and on
the components of the union of the disks, with
a small generic enlargement if needed. The
components have diameter $O(T e^(-200T))$.

The change in $h_b$ with fixed $y$ for this
$t$ motion is at most $e^(-50T)$. Indeed use
the circle formula with Blaschke factors for
the chosen circle. The log modulus of the unit
at the center is the boundary mean of $log abs(f)$
there, stable by the lower bound. The factors
are stable by matching and truncation. In
particular each point of $K_0$ has a section
over a disk of radius $e^(-V)$ in $t$ with $y$
fixed, using the slack from page sixteen to (17).

#pagebreak()
= A net in the embedded space

Take a maximal separated set of witnesses for
embedded distance
$
           sigma=e^(-C_6 a)<<r/J
$
where this comparison uses the chart constants
of page ten, with $C_6$ chosen sufficiently large
after $C_5$. Refer to the centers as charts.
Each is used within $10sigma$ of its center, and
we call centers within $50sigma$ neighbors.

The number of centers is at most $exp(C X)$.
Indeed cover the bounded polynomial range of
$z$ and the range $abs(w)<=J$ by nets of
sufficiently small mesh $e^(-C_7 a)$. For each
window on page twelve, the other retained roots
in any such box vary by at most $J$ times the
mesh, by factoring the difference of squares
and the angle bound. The constant here uses the
root lower bounds of page ten. Thus each box and
window gives at most one center. On the other hand
any ball of radius $100sigma$ meets at most $J$
centers since they are on one local graph with
Lipschitz bound $J$ over two complex coordinates.
Here and below the changing $J=e^(C a)$ may
include constants chosen after $C_6$.

Every fiber of the witness surface has size at
most $exp(C X)$. Over one $t$ in a chart with
witnesses in range, take a witness there as
reference. Page seventeen gives $O(T)$ roots
in a disk containing the inner lists of all
these witnesses, and distinct classes use
disjoint inner lists. This proves the claim.

#pagebreak()
= Local polynomials and disks

In each chart take the Taylor polynomial of $f$
of sufficiently large polynomial degree in
$(y,t)$, with uniform error $<=e^(-2V)$ on
the bidisk of radius $8r$. This follows from
Cauchy on the bidisk of radius $20r$. Add a term
of one higher degree in $y$ with sufficiently
small nonzero constant coefficient so the error
is still below $e^(-V)$. Thus the $y$ roots form
a finite cover with multiplicities. The local
matching of page eighteen applies near every
witness in range, including the entire circle
used for that matching.

In the $t$ plane of each chart cover the disk of
radius $12sigma$ about the center coordinate by
concentric thirds of disks $I'$ with radii
$r_(I')$ between $e^(-2V)$ and a sufficiently
small $e^(-C_8 a)$. Require the following.
+ At most $J$ disks are used per chart, with
  bounded overlap of their doubles there.
+ On regular disks all polynomial roots split
  on the fourfold disk. On the double, any root
  of modulus at most $n^(C_3+2)$ somewhere
  has oscillation at most $e^(-C_8 a)$. For
  differences between any two roots divided by
  $R_l$, $l=3,4,5$, require oscillation at most
  $1/2$ if of modulus at most one somewhere.
  Include roots of all neighboring charts.
+ Terminal disks have radius $<=e^(-V)/100$.

Take $C_8$ so large that oscillation in $y,t$
of $10 e^(-C_8 a)$ moves a point on the local
graph by less than $sigma/100$.

#pagebreak()
= Construction and assignment

These are the disks on pages twelve and thirteen
of the #dp. For clarity, mark projections of
ramification on the compact normalizations and
of poles. Mark also the tests of a rectangular
grid for each root and each indicated rescaled
difference, ignoring constant functions. Pages
eleven to fourteen of the #pd give the stated
oscillations by omission of values. The grid
sizes are polynomial in range and reciprocal
tolerance, hence $<=J$. The number of marks
is $<=J$ by the polynomial degrees, including
on the fiber product for differences by Bézout
in fixed dimension. Each chart uses at most $J$
neighbor pairs. Start a square subdivision at
side $e^(-C_8 a)/10$, subdivide within 200 side
lengths of marks and stop at first side below
$e^(-V)/1000$. Use radius four times the side.
Only $O(1)$ squares per mark split per level,
and near-mark final squares are terminal.

For a chart and disk containing the $t$ of a
witness in range, use an inner root from (17)
and its match among the polynomial roots at $t$.
Transport this polynomial root to the disk center,
by its branch if regular. In the terminal case
match to the polynomial roots at the center by
page eighteen using the witness as reference.
Join polynomial roots at the center by edges
at distance at most $R_5$. Assign the witness
to the connected block reached by this rule.

For equivalent witnesses in range the assignment
is the same. Their inner roots differ by at most
$4R_6$, so the regular oscillation at scale $R_5$
or the terminal matching makes the center
distance less than $R_5$.

#pagebreak()
= Local representatives

The assignment is locally constant on the
surface wherever in range. Move one witness
with fixed $y$ and follow a nearby member of its
inner list by strict slack. A matched polynomial
root can be followed locally up to a negligible
change by continuity. On terminal disks one
can use the same groups of page eighteen about
the original witness throughout a neighborhood,
since their components are disjoint. Thus the
same block works, independently of the choices.

Write $D$ for a disk with its chart. Fix one
polynomial root per used block and continue it
as $y_(D)(t)$ on $2D$ by its regular branch or
its constant center value for a terminal disk.
For every assigned witness we have
$
                   abs(y_(D)(t)-y)<=R_4 .                      quad (19)
$
Indeed each regular edge remains of length at
most $2R_5$ by page twenty. A chain has at most
polynomial length so this costs $o(R_4)$.
Terminal edges are taken at the center and the
matching cost is at most $e^(-100T)$ per match.
In particular the representative is bounded and
inside the graph chart throughout $2D$ by the
oscillation estimate. Lift $(y_(D)(t),t)$ there
to the exact graph, giving $Z_(D)(t)$, holomorphic
even for terminal disks. It is within $J R_4$
of every assigned witness at that $t$, and its
oscillation on $2D$ is below $sigma/100$.

When using assignments on the quotient, take
the open part on which some witness is within
$10sigma$ of the center. Equivalent witnesses
differ by at most $2J R_6$. Any cutoff supported
at representative distance $<=8sigma$ from
the center can therefore extend by zero at the
edge of this part inside $intt K_0$, by compactness
of the first row on page sixteen.

#pagebreak()
= Comparing derivatives

Suppose two assignments apply at the same
surface point with $t$ in both disks, denoted
by $D,E'$. The charts are neighbors. Put
$rho=min(r_D,r_(E'))$ and use primes for
$t$ derivatives on the indicated branches.
Then
$
   norm(Z_D-Z_(E'))<=J R_4, quad
   norm(Z'_D-Z'_(E'))<=J R_3/rho .                           quad (20)
$
Indeed (19) applies with equivalent witnesses.
Consider the disk of radius $rho/4$ about the
overlap point in $t$. The representatives over
it stay in a common graph chart by page twenty-two
and the choice of $sigma$. If both are regular,
the scaled differences of page twenty for the
smaller disk include the two polynomial branches.
They agree with the chosen continuations by
uniqueness on the overlap. Hence the difference
in $y$ remains bounded by $2R_3$. If either
disk is terminal, the radius is below $e^(-V)$.
A regular branch then stays in one group of
page eighteen over the small disk, using an
assigned witness as reference. In fact its
initial point is near the reference by (19),
and throughout this disk the polynomial roots
nearby stay in disjoint groups about the true
zeros in the reference fiber. A continuous
choice stays in its first group. Thus its
movement is below $e^(-100T)$, and a terminal
$y$ is constant. In every case lift along the
common graph and apply Cauchy's formula to
the difference to get (20).

Only the bound at the point of overlap used a
witness on the surface. The nearby disk used
for Cauchy's formula need not carry a section
of this surface.

#pagebreak()
= A smooth map on the surface

On $intt K_0$ take a smooth bump for each disk
assignment. Use a product of a bump in $t$, one
on $D/3$ and supported in $2D/3$, and a bump
in $Z_D$, one within $2sigma$ of its chart center
and supported within $4sigma$. Take values in
$[0,1]$, using fixed smooth functions of squared
rescaled distances. At least one bump equals one
by the net, (19) and the cover by thirds.
Normalize by the sum to obtain weights $psi_D$.
Set
$
   Z_*=sum_D psi_D Z_D, quad
   cal(R)=sum_D xi_D/r_D^2 ,
$
using smooth enlarged product cutoffs $xi_D$,
one on $(5/6)D$ up to $5sigma$, supported in
$D$ up to $7sigma$. Use $Z_*$ for the averaged
embedded vector and $z_*$ for its spatial part.
They need not lie on the graph.

At most $J$ summands enter at any point by the
local net count. The first two derivatives of
each original bump are bounded by $J/r_D$ and
$J/r_D^2$ by Cauchy, since $1/sigma<=J$.
Consequently on this surface
$
    norm(db Z_*)^2+norm(Delta Z_*)<=e^(-b/2) cal(R), \
                    norm(nabla Z_*)^2<=J cal(R) .            quad (21)
$
Here derivatives and areas use the flat coordinate
$t$. Indeed for the normalized weights the bounds
are $J/rho,J/rho^2$ with $rho$ the least radius
in the active supports, so $rho^(-2)<=cal(R)$.
In differentiated sums subtract one representative
in terms with derivatives on weights. Use (20)
for mixed terms and $J R_3<<e^(-b/2)$, since
$b>=n^(0.006)$ and $log J=O(n^(0.003))$.

#pagebreak()
= Global area and local occupation

The area integral over $O$ satisfies
$
                       integral_O cal(R)<=exp(C X) .         quad (22)
$
Indeed there are at most $exp(C X)$ disks by
pages nineteen and twenty. Integrate each
cutoff by the fiber bound of page nineteen and
the area of its disk.

We need much less cost for the positive Green
function $g_q$ of one pole $q in O$. We claim
$
                         integral_O g_q cal(R)<=J .          quad (23)
$
Use Brownian motion started at $q$ in flat
$t$ time and killed at the boundary of $O$.
Its occupation density is a fixed multiple
of $g_q$. The expected lifetime is finite by
the bounded coordinate $t$, using its squared
modulus. All integrals below for fixed data
are finite by compactness and the positive
minimum disk radius.

Divide the path into intervals ending when
$Z_*$ moves by $sigma$ from its value at the
last stop, or at killing. On one such interval
all contributing charts have centers within
$10sigma$ of the initial $Z_*$ by (19), (20)
and the support conditions. There are at most
$J$ available disks, determined at the start.
For each, the conditional expected integral of
$1_(t in D) / r_D^2$ in time is polynomial,
since
$
                log(abs(t-t_D)^2+r_D^2)
$
has polynomial oscillation by the radius bounds
and Laplacian at least $1/r_D^2$ in $D$, everywhere
nonnegative. Here $t_D$ denotes its center.
Thus the expected cost per interval is at most
$J$, with no factor from the total chart count.

#pagebreak()
= Number of intervals

Let $M$ be the expected occupation integral of
$cal(R)$ and $N$ the number of completed
displacements of $Z_*$. Itô's formula for
$norm(Z_*)^2$ on the entire motion and (21)
give
$
        bb(E) integral norm(nabla Z_*)^2 dif s
                      <=J(1+e^(-b/2) M),
$
where $s$ denotes elapsed time. We used
$norm(Z_*)<=J$. Apply the same formula on
successive intervals to squared displacement
from the start of each. Summing first through
a finite cutoff and using monotone convergence
for the completed displacements gives
$
               sigma^2 bb(E) N<=J(1+e^(-b/2) M).
$
The gradient term is bounded by the preceding
estimate and the Laplacian term by (21).
By page twenty-five and the strong Markov
property
$
           M<=J(1+bb(E)N)<=J'(1+e^(-b/2) M)
$
with $J'=exp(O(a))$. Absorb the last term
to prove (23).

We next need to carry $h_b$ to the boundary.
The bump average $U_*=sum_D psi_D h_(b)(Z_D)$
is continuous near $overline(O)$ and differs
from $h_b$ at every witness by at most
$e^(-3 kappa b)$ by (18), (19). Indeed the
centers of evaluation in each term differ in
$y$ by at most $R_4+2R_6$, in a common chart
at the same $t$. In particular $U_*<=1.5$ on
$overline(O)$ by page sixteen. Each individual
term before weighting is subharmonic wherever
assigned since $Z_D$ is holomorphic.

#pagebreak()
= The boundary test

From any point in $O$ choose one assignment
with original bump one and keep evaluating
$h_(b)(Z_D)$ until $t$ moves by $r_D/2$ or the
path is killed. Choose the first such assignment
in a fixed ordering, and repeat. The assignment
continues throughout each interval, with
$xi_D=1$. Indeed $t$ stays in $(5/6)D$, and
the representative moves by less than $sigma/100$.
The assigned class persists along the path by
openness and local constancy. At a putative
first loss, take first-row witnesses converging
along a subsequence from before the loss.
Their limit is still in range by (19), with
the same block, so this loss is impossible.

The expected number of completed intervals is
at most $J$. Apply Itô's formula to squared
$t$ displacement divided by $r_D^2$ on each,
so each completion contributes $1/4$ while the
total expected integral is at most $C M$ by
$xi_D=1$. Each switch loses at most
$2e^(-3 kappa b)$ in the comparisons with $U_*$.
Subharmonicity and boundedness on assignments
thus give
$
          integral_(partial O) U_* dif omega_q
                       >=U_*(q)-J e^(-3 kappa b)
$
by stopping first for finitely many intervals.
Use continuous boundary data $0<=F<=1$ equal to
one where $U_*>=1-3gamma$, zero where
$U_*<=1-5gamma$. At every launch on this
surface $U_*>=1-e^(-3 kappa b)$, so
$
                  integral F dif omega_q>=gamma .           quad (24)
$
Indeed the mean of $U_*$ otherwise is at most
$1-3gamma+gamma (0.5+3gamma)$.

#pagebreak()
= Penalties for changing signs

Take $delta=n^(-C_9)$ sufficiently small after
(3) and page ten. Put $G=hat(G)_i=G_(i)(z_*)$,
using *all* labels. Its modulus is at most
$n^C$ since the spatial coordinates are
polynomially bounded. At most three have modulus
$<=delta$ by page four. For every witness
$
       abs(hat(G)_i-G_(i)(z))<=J R_4,
$
where $z$ is the witness position, by (19).
By (21) and holomorphy of the polynomial,
$
 abs(db G)^2+abs(Delta G)<=eta=e^(-b/5) cal(R), \
                       norm(nabla G)^2<=J cal(R) .           quad (25)
$
Indeed a second derivative of the polynomial in
the Laplacian is multiplied by a derivative in
$overline(t)$ and one in $t$. This costs
at most $n^C sqrt(J) e^(-b/4) cal(R)$,
absorbed since $log J=o(b)$.

As on pages seventeen and eighteen of the #dp,
$
       integral_(abs(G)>=delta/5) g_q
                         frac(norm(nabla G)^2,abs(G)^2)
                                       <=C ell^2 .           quad (26)
$
To check this, put $x'=log abs(G)$ away from
zero and smooth $(x'+log(1/delta)+3)_+^2$ by
convolution on $[-1/4,1/4]$. Denote the resulting
function of $x'$ by $u'$, extending the composite
by zero near $G=0$. On the support of derivatives
we have $abs(G)>=e^(-4) delta$ and
$
 abs(Delta x')<=n^C (eta+norm(nabla G)sqrt(eta)), \
 frac(norm(nabla G),abs(G))<=C norm(nabla x')+n^C sqrt(eta)
$
by the chain rule and (25).

#pagebreak()
= Cost in the Green argument

The smoothed square has scalar first derivative
squared at most $C ell^2$ times the second by
Cauchy–Schwarz. The latter equals two on
$abs(G)>=delta/5$. Thus the Laplacian of the
composite is bounded below by
$
      1_(abs(G)>=delta/5) norm(nabla x')^2 - n^C eta .
$
Indeed use page twenty-eight to bound the
first derivative error and absorb half of
the nonnegative Hessian term. Green's formula,
the upper bound $C ell^2$ and (23) imply (26).

Take all choices $w_i^2=hat(G)_i$. Use the
cutoffs $phi,chi$ on page six of the #gl.
For arbitrary $abs(c_i)<=1$ put
$
   Z'_i=phi(w_i/sqrt(delta)), quad
                  K_c=sum_i abs(Z'_i-c_i)^2 .
$
The first cutoff gives direction for squares
of modulus at least $delta$ and zero below
$delta/4$. In local continuous choices away
from zeros one has $abs(Delta K_c)<=F_0$ with
$
 F_0=C sum_i frac(chi(abs(hat(G)_i)/delta)
                  norm(nabla hat(G)_i)^2,(abs(hat(G)_i)+delta)^2)
                                +C n eta/delta .
$
Use the first and second derivative bounds
$C/abs(G)$ and $C/abs(G)^2$ as functions of
the square above cutoff. Terms from small
squares are constant near zeros independently
of choices. The second cutoff is zero up to
$1/5$. By (22), (23), (25), (26),
$
       integral_O F_0<=exp(C X), quad
                        integral_O g_q F_0<=C n ell^2 .      quad (27)
$

#pagebreak()
= The surface test

We specify the use of pages nineteen through
twenty-two of the #dp. For each input window
there is a continuous function $0<=H'<=1$
on all choices over $overline(O)$, bounded
above by $F$ on the boundary. It is invariant
under flips at $abs(hat(G)_i)<=delta/4$ and
subharmonic inside in local evaluations. One
may choose the nonzero squares' roots locally
and ignore the labels zero at the point in a
neighborhood where they are below cutoff.
With
$
                  E_0=C(X+sqrt(n X) ell) ell ,
$
the value is at least $e^(-E_0)$ over every
launch matching the input directions within
$pi/4$ at labels with $abs(hat(G)_i)>delta$.
The positive set is covered by $e^(E_0)$ lists
of directions to tolerance $pi/8$ there.

To verify the application start at any point
$q in K_1$ with (24). Compare $g_q$ with
$log(frac(n^C,abs(t-t(q))))$, valid by the maximum
principle. A regular upper level of height
$S' in [2V,2V+1]$ therefore bounds a connected
upper region lying on the section of page
eighteen. Indeed $abs(t-t(q))<e^(-V)$ there
and coincidence with the section is open and
closed. By that section with fixed $y$, the
chart derivative bound and page twenty-eight,
the $hat(G)_i$ vary by less than $delta/100$
there. The upper choices matching at $q$ can
thus be continued with angular tolerance $pi/3$,
ignoring up to three labels and taking both
signs on these. This is the open and closed
part used on page twenty of the #dp.

#pagebreak()
= Number of records

Use
$
             l=ceil(ell sqrt(n/X))
$
and regular levels of heights $S'(1-1/l)^i$
down to the first height at most $e^(-C X)$,
then exit. Choose $C$ large after (27) and
$S'$ avoiding critical levels as on page eight
of the #gl. There are $O(l X)$ steps since
$V$ is polynomial. By (6) there, on the centered
bands with half-width height divided by $l$,
full height at the last band, the sum of the
flux means of the zero-boundary solutions of
$-Delta P'=F_0$ is at most
$
               C(1+n ell^2/l) .
$
Indeed the tents are bounded by $2g_q/l$
before the last band with bounded overlap,
and by $e^(-C X)$ on the last. Use (27).

Thus the construction on page twenty-one of
the #dp applies with penalty budget
$C(1+n ell^2/l)/gamma$ and boundary mean (24).
The comparison is superharmonicity of $K_c+P'$
and gives a value at least $2^(-O(l X))gamma/4$.
As there, compactness of starts in $K_1$ with
(24) and the closed direction conditions allows
a finite maximum with half this lower bound.

Record the 64 sectors of each root at successive
positions. Modulo 32 these give polynomially
many words per position by the sign conditions
on the polynomials $G_i$ in $z_*$, including
zero with sector zero. The initial word costs
a polynomial by the input angles. By page
twenty-two there at most
$O(l X+1+n ell^2/l)$ sign errors need recording
by step and label. This proves page thirty,
including the claimed logarithmic cost $E_0$.

#pagebreak()
= Attaching the projection

Work where $Phi<(1+2gamma)p$. Attach an actual
point to a class in $overline(O)$ if the projected
point and a witness are in one $t$ fiber on
the same local sheet, within $R_2$ in $y$.
Use the sheet convention of page sixteen.

Even with twice the distance tolerances, (18)
and (17) give the hypotheses of (16). The
projected point and the witness must have a
common root in their respective lists at radii
$R_(10)$ and $R_6$. Indeed both lists lie within
the outer radius of (17) and their counts sum to
more than $1.35d$. Hence they are within $2R_6$,
also for every equivalent witness by the same
argument. This proves uniqueness and gives
a closed relation in the indicated open region
times $overline(O)$ by taking first-row
witnesses from page sixteen and passing to a
subsequence. Interior attachments persist
locally by moving the witness with fixed $y$.
The attachment is then holomorphic along the
actual curve since $t$ is a coordinate.

On a boundary attachment $F=0$. Otherwise
$U_*>1-5gamma$ and (18), (19) give
$h_b>1-6gamma$ at the projected point, also
$h_b<1+2gamma$. By (16) and $cal(A)_*<=1$
the projected point satisfies the second row
on page sixteen. Thus it gives this same class
in $K_1 subset O$, a contradiction.

At every attachment the original, unprojected
$v_i$ satisfy
$
                 abs(v_i^2-hat(G)_i)<delta/1000
$
by the projection error, (19) and page
twenty-eight.

#pagebreak()
= Pulling back to the actual region

For $abs(hat(G)_i)>=delta/4$ use the choice
$w_i$ closest in angle to $v_i$. The angle
error is below $1/100$ and this choice is
continuous even down to $delta/5$ by page
thirty-two. For smaller squares the function
of page thirty is independent of the choice.

Use $H'$ with these choices on the interior
attachments and zero elsewhere in
$Phi<(1+2gamma)p$. This gives a continuous
function, subharmonic on the interior of the
actual region there. Indeed on the attachments
to $O$ use the local evaluations of page thirty.
At other points use closedness, compactness
and zero values on attached boundary points
for continuity. Nonnegativity then gives the
local submean inequality at zero.

At every launch in the given input window the
value is at least $e^(-E_0)$ by angular slack
and (24). The positive set is covered by at
most $exp(C E_0)$ output windows with tolerance
$pi/5$, recording the at most three omitted
labels and their directions to this tolerance
at polynomial cost. Take the maximum over all
interior scales for this band, absorbing their
number into this list bound. Call the function
$U_p$, its common lower bound in the input
window in the band $lambda=e^(-E_0)$, and the
list bound $L'=exp(C E_0)$.

These functions all vanish where $Phi=0$.
Indeed an attachment forces $h_b>=1-11gamma$
by page thirty-two. This handles in particular
the walls of (10).

#pagebreak()
= Iterating the bands

Use the iteration on page twenty-five of the
#dp, processing bands from higher to lower.
After $k$ bands, for any input window take
functions between zero and one on $overline(U)$,
continuous and subharmonic inside, vanishing on
the walls of (10), with lower bound $lambda^k$
on that window within the processed bands.
Start with zero functions.

For the next band and a given input, let $W'$
be the maximum of the previous functions for
that input and all output windows of $U_p$.
Use
$
 cases(
 max(W',lambda^k U_p) & "if" Phi<(1+2gamma)p,
 W' & "otherwise".)
$
On $(1+gamma)p<=Phi<(1+2gamma)p$ the previous
bands give $W'>=lambda^k$ wherever $U_p>0$.
Thus this pasting is continuous and subharmonic
inside, has the required wall zeros and gives
the lower bound $lambda^(k+1)$ in all processed
bands. The output list size satisfies
$
          L_(k+1)<=L'+(1+L') L_k, quad L_0=0 .
$
Only finitely many windows are needed for the
final input.

There are $O(ell)$ bands, and the projected
$Q_0$ has priority in their range by page
fourteen. Choose any input window containing
the actual roots there. Both logarithmic costs
are $O(ell E_0)=O(n^(5/6) ell^5)$ by page thirty.
This proves (11) and hence the theorem. There
has been no lower bound on the strengths or
on the omitted denominators.
