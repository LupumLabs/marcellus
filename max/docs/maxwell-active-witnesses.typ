#set document(title: "A polynomial depth threshold for active Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ac = link("maxwell-active-cone.typ")[active cone estimate]
#let dc = link("maxwell-deep-cone.typ")[deep cone proof]
#let pw = link("maxwell-pair-windings.typ")[pair winding proof]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain theorem]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let ii = math.upright("i")
#let wedge = $∧$
#let diam = math.op("diam")
#let dist = math.op("dist")
#let card = math.op("card")
#let grad = math.nabla
#let poly = math.op("poly")

= A polynomial threshold for active contacts

In the #ac a charge of sufficiently large
logarithmic depth makes a negligible contribution
on large components of high Green levels. We
reduce the required depth from
$exp(C log^8 (n+2))$ to $n^C$ for $n$ sites
with inverse polynomial margins. We allow any
ratios of nonzero strengths and arbitrary signs.
There is no sparsity hypothesis.

The key is a test on a neighborhood of points
where a potential has a specified value and is
almost stationary. Its radius can be much larger
than the error in the potential. To control the
square root signs, a motion through this
neighborhood may use a different nearby stationary
point at each trial. The argument counts critical
values with an extra complex variable for the
displacement of a trial endpoint.

We obtain the specified value from the launch on
the actual Coulomb curve. Stopping the potential
costs very little probability even at the branch
points of an extra square root. This leaves
enough room to transport signs without a sparse
interval among the logarithmic depths.

These results are on paper. The conclusion
bounds the *contributions* of the weak charges.
A distance to an inactive charge could still
be very small.

#pagebreak()
= Data

Take $n>=4$ real sites in the unit ball in three
dimensions. Put $N=n+2$, $ell=log N$. Assume
that each four distinct columns among
$
                    (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $N^(-A)$,
with $A>=1$ fixed. Use nonzero complex strengths
normalized by $max_i abs(q_i)=abs(q_1)=1$ and
put $D_i=-log abs(q_i)$. Use bilinear dot and
cross products, and Hermitian norms. Set
$
 b_i=p_i-p_1, quad k_i=norm(b_i)^2, quad u=z dot z, \
 G_i=1-2 b_i dot z+k_i u=v_i^2!=0, quad v_1=1, \
 C_i=(z-u b_i,z times b_i), quad W_i=q_i C_i/v_i^3 , \
 H=sum_i W_i, quad d_i=-log abs(G_i) .
$
Use the normalized curve cut by two fixed rows
on $H$ in the #pa. On $norm(H)<=3$ we have
$
 norm(z)+max_i (abs(G_i)+norm(W_i))<=n^C, \
                   -C ell <= d_i <= D_i+C ell .             quad (1)
$
Here and below $C$ can increase. At most three
$d_i$ can exceed $C_0 ell$ for a suitable $C_0$.
When two or three exceed it their columns $C_i$
have least singular value at least $n^(-C)$.

In $Omega={norm(H)<r}$ with regular $1<r<2$
use the sum $g$ of positive Green functions
from one mark per off-site physical equilibrium,
at $z=(x-p_1)/norm(x-p_1)^2$ with positive roots.
Each pole is logarithmic with coefficient one.
In particular $norm(H)<=r e^(-g)$ by the #gc.

#pagebreak()
= The result

Fix $a,m>=1$ and $c>0$. Suppose
$
 F>=exp(c n), quad (F'-F)/(1+F)>=exp(c n).
$
Let $U$ be any connected subset of
$ {g>=F'}$ with $diam z(U)>=exp(-n^m)$.

*Theorem.* There is $C_*$ depending only on
$A,a,m,c$ such that for all sufficiently large
$n$ in terms of the same parameters,
$
    D_j>=n^(C_*) quad ==> quad
          norm(W_j)<exp(-n^a) quad "everywhere on" U .       quad (2)
$
For example discarding all such charges changes
$H$ there by less than $n exp(-n^a)$.

We may decrease $c$, take a regular lower level
and work with $V={g>F}$, retaining the hypotheses
also for upper level $F'/2$. On $overline(V)$
we have $norm(H)<=2e^(-F)$. A packet prescribes
an open half-plane through zero for each root.
Write $omega_Q$ for harmonic measure at exit
from $V$, started at $Q$. By the #ee the set
of points $Q in {g>=F'/2}$ satisfying
$
           omega_Q (Pi)>=exp(-c n/2)                         quad (3)
$
for some packet $Pi$ projects in $z$ into balls
of total radii at most $exp(-exp(c n/4))$.
Indeed the flux estimate costs $n^C (1+F)$
per packet and the level ratio absorbs both
the reciprocal probability and all polynomial
factors. The packet can depend on $Q$.

#pagebreak()
= Which launches suffice

Put $M=n^(a+m+2)$ and take $T=n^(C_1)$ with
fixed power sufficiently large after $M$.
Fix $j$ as in (2), with $D_j$ much larger
than $T$. Write
$
 y_l=b_l/k_l quad(l!=1), quad Z=z-y_j, \
              L(Z)=Z_h-ii Z_(h+1)
$
using any cyclic choice of $h$. It suffices
to prove (3) at each launch with
$
 norm(W_j)>=e^(-M), quad abs(L(Z))>=e^(-M), \
                        d_l<=2T quad(l!=j) .                 quad (4)
$
This reduction is on pages four to six of the
#ac. We recall why it applies. The set in
$overline(V)$ with $d_j>=4T$ and some other
$d_i>=T/2$ projects into balls with sum of
diameters at most $exp(-sqrt(T)/4)$. This is
the two-contact estimate there, using the
exterior product $H wedge C_j$. On any
connected piece all the $W_i$ vary by at most
$exp(-sqrt(T)/5)$. Use continuity of the
ordinary roots, then the left inverse from (1)
for the exceptional terms.

From a violation of (2) one has
$d_j>=2(D_j-n^a-C ell)/3$. In the open
component of $ {g>F'/2}$ containing $U$,
move towards a point of $U$ at distance
at least $e^(-n^m)/3$ in $z$. If necessary
stop when the other depths are at most $T$.
The preceding estimates ensure this happens
before $d_j$ can fall to $4T$, and at the stop
$norm(W_j)>=e^(-n^a)/2$.

#pagebreak()
= The vertex and the auxiliary root

If $norm(Z)<e^(-n^(a+m+1))$ move first to
equality. All other $G_i$ are bounded away
from zero in inverse polynomial units there
by the gaps of the inverted sites $y_i$.
By subtracting their contributions from $H$,
we retain $norm(W_j)>=e^(-n^a)/3$. The matrix
of the three linear forms $L$ is invertible.
Choose one giving $abs(L(Z))>=2e^(-M)$.
Moving to a first displacement $e^(-C T)$
in $z$ with $C$ large preserves (4), since
the other terms have derivative cost $e^(O(T))$
on their local branches. Thus (3) for (4)
contradicts the ball bound on page three.

For the rest of the proof fix such a launch.
We will use $J_0$ a large fixed power of $n$,
with $D_j>=10J_0$ and $J_0$ much larger than
$T$. Thus $d_j>J_0$ at launch. Inside
$
                     V inter {d_j>J_0}                      quad (5)
$
adjoin $w_*^2=u$ and use the potential
$
                       cal(V)=w_* sum_i q_i/v_i .
$
Use the normalized cover, fixing either lift
at launch. If $u$ vanishes identically take
$w_*=0$ and use the original component.
Otherwise zeros may give ramification points.
Harmonic functions on $V$ pull back to harmonic
functions, including at these points. We use
a conformal Brownian motion upstairs stopped
no later than leaving (5).

#pagebreak()
= Variation of the potential

Throughout (5), $norm(z)>=n^(-C)$ by the
formula for $G_j$. Put
$
 (A',B',C')=sum_i frac(q_i,v_i^3) (1,b_i,k_i) .
$
On the lifted curve,
$
 H=(A' z-u B',z times B'), \
 dif cal(V)=(A'-2 z dot B') dif w_*+w_* B' dot dif z .       quad (6)
$
Indeed $sum_i q_i/v_i=A'-2z dot B'+u C'$,
and differentiation of the sum on the
left gives $B' dot dif z-C' dif u/2$.
Write $B'=lambda z+B''$ with $B''$
Hermitian orthogonal to $z$. The cross
product has norm $norm(z) norm(B'')$.
Thus
$
              norm(B'')+abs(A'-lambda u)<=n^C norm(H) .
$
The $lambda$ terms cancel since
$z dot dif z=w_* dif w_*$. Consequently
all coefficients of (6) in $dif w_*,dif z$
after this cancellation are at most
$n^C e^(-F)$, including at $w_*=0$.

Let $V_*$ be the initial value of $cal(V)$.
By (1), the expectation of the total quadratic
variation of the bounded holomorphic coordinates
$z,w_*$ up to exit is at most $n^C$ by the
martingale square identity. We sum the variations
of the real and imaginary parts.
The same estimate with an extra factor
$n^C e^(-2F)$ holds for $cal(V)$ by (6).
The maximal inequality bounds the probability
of stopping at
$
                  abs(cal(V)-V_*)=e^(-F/2)                  quad (7)
$
by $n^C e^(-F)$. The argument also follows by
smooth exhaustion and passage to the limit.

#pagebreak()
= A single cutoff for strengths

Put $S={1,...,n} without {j}$. Choose
$R=n^b$ with $b$ a sufficiently large fixed
power to be specified. Choose $W in [R,2R]$
so $(W,W+R/(2N)]$ contains no $D_l$ for
$l in S$, by subdivision. Use
$
          I={l in S:D_l<=W}, quad O=S without I .
$
The visible list $I$ contains $1$. It will
also be the *entire* list used to define a
model curve. In particular a charge just above
the small empty interval need only be treated
as an omitted label.

On the exact cone $G_j=0$, take spinor
coordinates $w=(s,t)$ as in the #dc,
$
 z=y_j+Psi(w), quad Y=(1,s,t,s^2,s t,t^2), \
           Psi(w)=(s^2-t^2,ii(s^2+t^2),2s t).
$
For indices in $I$ take the graph of the
nonzero roots $v_l$ as on page two. A missing
root only requires the polynomial $G_l$,
with $d_l=+infinity$ at zero. Put
$
 H_I=sum_(l in I) W_l, quad F_I=H_I wedge C_j, \
                 cal(V)_I=sqrt(u) sum_(l in I) q_l/v_l .
$
When $norm(F_I)<=3$, $norm(Y)$ and all
$abs(q_l/v_l^3)$ for $l in I$ are at most
$n^C$, and at most two $d_l$ for $l in S$ can
exceed $C ell$. This is (6) of the #dc,
including the count for the full geometry.
No choice of the root of $u$ enters $F_I$.

#pagebreak()
= A thicker region in the cone

A witness on the visible graph satisfies
$
      norm(F_I)+min_(sqrt(u)) abs(cal(V)_I-V_*)<=eta, \
                        eta=e^(-W-R/(4N)).                  quad (8)
$
Use distance $d_*$ to this set in the ambient
coordinates $(w,(v_l)_(l in I))$. It is a
Lipschitz function with constant one there.
All applications have a witness, as shown by
projection below. No regularity of the set
in (8) is required.

Use fixed powers $a_0>=10T$, $a_1>=10a_0$
and $a_2$ sufficiently large after $a_1$,
chosen in that order. Put $rho=e^(-a_2)$.
Use the open region
$
 norm(Y)<n^C, quad d_*<5rho, \
     d_l<2a_0 quad(l in I), quad d_l<2a_1 quad(l in O).       quad (9)
$
Use ample room in the position bound. Allow
enlargements up to $10rho$, depths $3a_i$
and twice the position bound. Throughout the
enlargement $norm(F_I)<=1$, since within
$11rho$ of a witness the visible denominators
change relatively by at most $e^(-a_2/2)$.
One uses the bounds in (9) at the tested point,
and the derivative costs $n^C e^(C a_0)$.
In particular the bounds on page seven apply.

We will need to work on (9) without assuming
the potential there is within $eta$ of $V_*$.
In fact $b$ will be chosen so large that
$R/N$ dominates $a_2$ and all the log precision
costs of the model construction.

#pagebreak()
= A visible sign test

*Lemma.* On (9), given an input packet on
$I$, there is a continuous nonnegative
plurisubharmonic function $V_0$, at least one
on the packet, with the following estimates,
$
 V_0<=n^C, quad
       "number of output packets" <= exp(C B_0), \
                       B_0=N^(2/3) ell^3 .                  quad (10)
$
The output packets cover its positive set.
The supremum power can be fixed after $a_0$
and before $a_1,a_2,b$. On the compact parts
used below its local Lipschitz cost in spinor
coordinates is $exp(n^C)$ with a power fixed
before $b$.

We prove the lemma by changing the local
winding argument on pages eighteen through
thirty of the #dc. Put
$
               K=C_2 (sqrt(N)+ell^8) ell
$
with a sufficiently large fixed $C_2$.
Fix $i in I without {1}$. Use any finite chain
of analytic disks in the enlarged region
with $d_i>K$, starting in one visible packet.
Each step takes a conformal Brownian exit
from a disk at the center, with measurable
adaptive choices and early stopping as there.

For every fixed $C_3$, except for probability
$n^(-C_3)$, the endpoint roots lie in a common
list of $exp(O(log^3 N))$ windows of angular
tolerance $pi/8$ per root. We allow dependence
on $C_3,b$ in the big O here. The proof needs a
bound for trial endpoints, to which we turn now.

#pagebreak()
= The parameter of a trial

On this enlarged region with $d_i>K$, use
the conic parameter $tau$ of (7) in the #dc.
Explicitly write $z=y_j+lambda D$ with $D$
the spinor quadratic evaluated at an affine
direction, after unitary change of coordinates.
Use $h_l=y_l-y_j$, $r_l=norm(h_l)^2$ and
$B_l=2h_l dot D$ for $l!=1,j$, including
an extra index $*$ with $y_*=0,k_*=1,G_*=u$.
Then with $v=v_i$,
$
 lambda=frac(r_i-v^2/k_i,B_i), quad
                 G_l=A_l+B'_l v^2 , \
 A_l=k_l frac(r_l B_i-r_i B_l,B_i), quad
               B'_l=frac(k_l B_l,k_i B_i).                 quad (11)
$
Use $A_1=1$, $B'_1=0$. One zero of $B_i$
is at infinity. The position and direction
bounds on page seven of the #dc make $tau$
holomorphic and polynomially bounded here.
We are an inverse polynomial distance from
the vertex and the poles in projective
coordinates. In particular the parameter
changes by at most $n^C rho$ on going to any
witness within $11rho$. This follows also
by taking the ratio of the two linear spinor
coordinates in the changed basis.

Mark both zeros of $A_l$ for $l in I$ other
than $1,i$. They have inverse polynomial
separations, including from the poles and
the zeros of $A_*$, by the four-column
calculation on page eight there.

#pagebreak()
= Separation and displaced witnesses

Take the trial circles of radius $2r'$ around
these points, $r'$ a sufficiently small inverse
power as on page nine of the #dc. Set
$k=ceil(C_4 ell)$ for a large constant to be
chosen. For each fixed list of at most $k$
marked labels and each trial circle, outside
arc fraction $e^(-c' k)$ we have
$
   abs(sum_(l in J) (plus.minus q_l)/sqrt(A_l))
      >= exp(-C k^6 ell) max_(l in J) abs(q_l)               quad (12)
$
for all nonempty sublists $J$ and all signs.
This is (8) there, using the valence of
the sum on one-variable disks and the separate
singularities of the marked labels. We need
no slope tests. On the entire circle all the
$A_l$ in use other than $A_i$, including $A_*$,
have polynomial upper and reciprocal bounds
by the separations. These estimates hold on
a neighborhood of inverse polynomial width.

Fix such a typical endpoint $tau_0$. When a
trial survives to this endpoint take a witness
within $11rho$, with parameter $tau'$ and
root $v'$ at $i$. By (9), (11),
$
  e^(-2a_0)<=abs(v')<=2e^(-K/2), quad
                 abs(tau'-tau_0)<=n^C rho .
$
The other visible roots, and either choice
of $sqrt(u)$, are holomorphic units in $(v,tau)$
near $(0,tau_0)$ with polynomial bounds through
one derivative, on a bidisk of inverse polynomial
radius. The signs of the other visible roots
at the witness agree with those obtained from
the endpoint by these local branches, since
the roots are close and bounded away from zero.

#pagebreak()
= Stationarity in two variables

Use the unit bidisk in variables
$
 X_1=v/e^(-K/4), quad X_2=(tau-tau_0)/e^(-K/2) .
$
The displaced witness has $norm(X)_infinity<1/8$.
For fixed other signs, allowing words $sigma$
on the marked list, write $V_sigma=cal(V)_I$
in these coordinates with a fixed local choice
of $sqrt(u)$. Use both choices separately.

At a witness of the word with the specified
choice in (8),
$
       abs(V_sigma-V_*)+norm(grad_X V_sigma)<=n^C eta .     quad (13)
$
Indeed $norm(C_j)>=n^(-C)$ by the two contacts,
so at this point adding the free term $a' C_j$
to $H_I$ makes its norm at most $n^C eta$.
Use (6) in the two directions in (11), adding
$a'(1,b_j,k_j)$ to the sums defining
$(A',B',C')$. This leaves the two scalar
identities for the potential calculation
unchanged by $G_j=dif G_j=0$ on the cone.
There is no differentiation of $a'$. The
same cancellation as on page six applies.
The $X$ derivatives of $z,sqrt(u)$ have
polynomial bounds by (11) and the circle
bounds. This proves (13) even though the
term $q_i/v$ can have a large derivative
before summing.

We claim at most $n^(C(1+b))$ words can have
these witnesses for fixed other signs and
$V_*$. The coefficient in the exponent can
be fixed before $C_4,b$. A nonempty test
uses $b>=1$ and we take $R/N$ much larger
than $a_2$.

#pagebreak()
= Two different rescalings

For the claim write
$
 V_sigma=frac(q_i T'(X), e^(-K/4) X_1) + U_sigma^0 (X),
                       quad T'=sqrt(u) .
$
Approximate $T'$ and the regular parts by
Taylor polynomials in $X$ of total degree
$ceil(C_5 R)$, with large absolute $C_5$.
They are bounded by $n^C$ on the doubled bidisk
by (11). Thus the resulting rational functions
$U_sigma$ have errors through first derivatives
at witnesses at most $e^(-4R)$, by Cauchy and
the lower bound on $abs(v')$. Take the same
truncation of the pole for every word.
Allow a further common generic polynomial
of degree two with errors at most $e^(-4R)$.
By Sard applied to the linear part after a
generic quadratic part, the gradient pairs
$P_sigma=grad_X U_sigma$ have nonconstant
components and finitely many zeros off
$X_1=0$, simultaneously. Use Bézout after
regularity. Their degree bound is $d<=C R$.

These pairs diverge in norm at $X_1=0$ in
the closed bidisk. The truncated $T'$ is
bounded below in modulus by $n^(-C)$ and
its $X_1$ derivative is at most
$n^C e^(-K/2)$. Indeed the unscaled functions
are analytic in $v^2,tau-tau_0$ on a bidisk
of inverse polynomial radius. Their scaled
coefficients of bidegree $(2l,m')$ are
bounded by $n^C (n^C e^(-K/2))^(l+m')$ by
Cauchy. The same estimate holds for the
regular parts, including separately for
each summand with its strength factored out.

#pagebreak()
= Splitting the words

Suppose words differ at moduli at most
$delta$. The pole cancels and
$
 U_sigma-U_(sigma')=c_(sigma sigma')+E_(sigma sigma'), \
   abs(E_(sigma sigma'))+norm(grad E_(sigma sigma'))
                      <=delta n^C e^(-K/2)                  quad (14)
$
throughout the bidisk. This uses the two
rescalings on page thirteen. The constant is
the difference of regular parts at zero.
If the largest differing modulus is $delta$,
then (12) gives
$
            abs(c_(sigma sigma'))>=delta e^(-C k^6 ell)
$
using also $abs(A_*)>=n^(-C)$.

Choose a witness for each successful word.
Use the splitting on pages twenty-one and
twenty-two of the #pw. In any group with at
least two words let $delta$ be the largest
differing modulus. Split by fixing the signs
above a gap of ratio at least
$exp(K/(30(k+1)))$ in
$[delta e^(-K/30),delta]$, fixing the upper
endpoint too. Such an open gap exists by the
at most $k$ moduli. For one representative
$U_sigma$ of the group, at every witness
$
                    norm(P_sigma)<=delta e^(-2K/5).
$
Indeed $delta>=e^(-W)$, so (13), (14) and the
approximation errors suffice. At witnesses
from different parts the values of $U_sigma$
differ by at least $delta e^(-K/20)$, since
the difference of their constant translations
has modulus at least
$delta exp(-K/30-C k^6 ell)$, and all words
use the same $V_*$.

#pagebreak()
= The nested count with one pole

Take the components of
$norm(P_sigma)_infinity<delta e^(-K/6)$ in the
bidisk off $X_1=0$ containing witnesses.
Each serves only one part, by the polynomial
path length estimate on page six of the #pw
and $log d=O_b (ell)$. Recur on the words in
each such component. With
$H_0=exp(K/(1000(k+1)))$, each new threshold
plus the gradient change is less than the old
threshold divided by $H_0^6$, by the gap and
(14). Also $log H_0$ dominates $k+log d$.
Thus child components lie in their parents.
There are at most $2^(k+1)$ vertices and at
most $k+1$ levels, since a split fixes a new
bit and each internal vertex has two or more
children.

The nested count (7) of the #pw applies with
only the axis $X_1=0$ deleted. To clarify the
minor change in its hypotheses, all compactness
arguments on pages six through thirteen there
use divergence at the *deleted* axes. Points
on $X_2=0$ here are ordinary points throughout,
including for the algebraic arcs. In sampling
coordinate lines one can avoid lines where
the pair vanishes identically since its zeros
are finite. On each sampled line the generic
scalar combination is therefore nonzero as
a function, even on a line with no pole. The
level-direction exclusion, degree bound for
zeros after clearing denominators and Rouché
comparison on compact line components are
unchanged. This gives at most $C(k+d)^C$
vertices with absolute powers. Each successful
word is a leaf, proving the claim, with a
single word immediate.

#pagebreak()
= Winding trials

This is the only new endpoint estimate required
on pages twenty-four through twenty-six of the
#dc. We give the probability details relevant
to its use. The parameter $tau$ along a disk
chain is planar Brownian motion run on a changed
clock and stopped, allowing constant steps.
This follows from equality of the two coordinate
quadratic variations and zero cross variation,
preserved at joins. Continue a free planar path
up to exit from a polynomial disk containing
the region and marks well inside.

Use a trial at first entry in an $r'$ disk of
a new marked label, ending at first exit from
the double disk. Use whichever mark of a label
is visited first, setting aside a possible
initial label. Disks of radius $100r'$ are
disjoint. The chance of completing $k$ trials
in the original chain is at most $e^(-c' k)$
for a sufficiently large $C_4$ depending on
$b$. To see this, condition in the free path
on the trial endpoints and intervening pieces,
excluding trial durations. The parities about
the respective centers are independent, with
both probabilities bounded below by an absolute
constant, by strong Markov and the disk Poisson
kernel on the square root cover, at starting
relative radius $1/sqrt(2)$.

The same lower bound holds after conditioning
a trial to avoid its concentric disk of radius
$e^(-K/2)$. Indeed the chance of entering it
is $O(1/K)$, and after entry the endpoint
density on the outer circle is bounded relative
to uniform measure. The last endpoint is
typical for (12) except for probability
$e^(-c' k)$ by its density from the last
entrance, where the trial list is known.

#pagebreak()
= The cost of the visits

A label is affected if the $e^(-K/2)$ disk
at either of its marks is hit before completion.
Apart from the initial label, the chance of
at least $epsilon k$ affected labels up to
the end of this batch is at most
$
                   (C k ell/K)^(ceil(epsilon k))
$
for small fixed $epsilon>0$. Use the annulus
probability from distance $r'$ as on page
twenty-five of the #dc, applied after each
new hit to the already tried marks and at the
first entrances for new ones. The full disk
of continuation has polynomial radius.
Condition further on hit or avoidance during
each trial. For an unaffected label, by (11)
the continued radical differs from a continued
$sqrt(A_l)$ by a near-one factor all along
the path, since the relative square error
is at most $e^(-K/3)$. Thus each unaffected
trial supplies a bit with the preceding
conditional bounds, up to fixed exterior data.

At a typical last endpoint allow the affected
signs, the initial exception, $v_i$ and the
choice of $sqrt(u)$ freely. By the witness
count the probability of the necessary test is
at most
$
       C n^(C(1+b)) 2^(epsilon k) (1-c')^((1-epsilon) k) .
$
We have used the free path, bounding survival
without conditioning on survival. All endpoints
of surviving chains admit the required nearby
witness by the enlarged distance condition.
Choose $epsilon$ small and $C_4$ large after
$b,C_3$. In particular for large $n$ only
$O_(b,C_3)(ell)$ labels are visited except
for probability $n^(-C_3)/2$.

#pagebreak()
= The visible function

The subdivision and recording on page
twenty-six of the #dc now give the stated
list on page nine. In detail, bisect a square
containing the marks down to side between
$r'/10$ and $r'/5$. At each scale the chance
of reaching an $r'$ disk of an assigned mark
before leaving a fixed enlargement of a visited
square is at least $c'/ell$. Each such attempt
meets only boundedly many new squares at that
scale before leaving the enlargement. The
conditional exponential bound on failures
gives $O_(b,C_3)(ell^2)$ visits per scale
to enlarged occupied squares, except for the
remaining probability $n^(-C_3)/2$. Record
the visited tree, one parity for each unvisited
occupied leaf, the few free signs, the common
denominator parity and both endpoints on an
inverse polynomial mesh. The factors from an
unvisited leaf are controlled by its center
and (11). Subdivide the input directions as
there for angular slack. This proves the
disk assertion.

Use that assertion in the construction on
pages twenty-seven to thirty of the #dc.
For each input there, take the decreasing
disk envelope of a continuous payoff one in
the successful windows, zero outside angular
radius $pi/6$. All its disk infima are on
the enlarged open set with $d_i>K$. The
translation and measurable choice proof there
uses openness alone. Thus the limit is
plurisubharmonic and at least $1-n^(-C_3)$
on the input. For $d_i>3K/2$ on (9) smooth by
radial averaging at radius $e^(-n^C)$ in
spinor coordinates. An exponent fixed after
$a_2$ suffices by the depth bounds and the
Lipschitz property of $d_*$ in graph coordinates.
The windows grow at most to $pi/5$.

#pagebreak()
= Uniformity of the visible bounds

For clarity, the cyclic construction there
uses a truncated product with log cost
$
             X_0=N^(2/3) ell + K .
$
The product uses the roots and clips each
depth at $2K+1/2$. Its power $1/X_0$ is
bounded, and clipping this power from below
at a fixed positive threshold leaves at most
$exp(C X_0)$ possible input packets for the
preceding envelopes. This uses only the
polynomial position bounds and at most two
small labels on page seven. With $H'$ the
smoothed envelopes, the corrections used at
each $i$ are maxima of
$
   sum_(l in {1,1/2})
         (10 a_0 (H'-1)+l (d_i-3K/2))_+^2 .
$
They are bounded by $C a_0^2$ regardless
of the number of envelopes. Choose $C_3$ so
$10a_0 n^(-C_3)<1/100$. In the curvature strip
$2K<=d_i<=2K+1$ where correction is required
both squares of any maximizing term are active.
Their two gradients control the differential
of $d_i$ as in the cited calculation. This
repairs the negative curvature. A polynomial
number of deletions and rotations suffices to
obtain the lower bound on the whole input.

The resulting $V_0$ therefore satisfies (10).
The sum of the log costs $C X_0+O_(b,C_3)(ell^3)$
is absorbed by $C B_0$ for each fixed $b$.
The size power depends just on the cyclic
choices and $a_0$. For the Lipschitz bound
use smoothing, the clipped power away from
zero and the derivative bounds from (9).
All required exponents are fixed before $b$.

#pagebreak()
= A model with only the visible signs

We detail the transfer from (10), specifying
the inputs that change from the #ac.
Use the model graph on $I$ over the cone,
with no roots for $O$. As on pages nine
and ten there take
$
 p(X)=1/2 log frac(norm(X)^2+e^(-4P),n^(2C')), \
 h=V_0-delta' sum_(l in O) (d_l+C' ell)
                +epsilon' (p(H_I)+p(L(Z))) .                quad (15)
$
Choose $C'$ for nonnegative summands and
nonpositive $p$ terms on (9), by page seven.
Thus $h$ is plurisubharmonic with $h<=V_0$.
Choose inverse powers $delta',epsilon'$ so
$h>=1/2$ on the visible packet when
$
 max_(l in S) d_l<=3T, quad
       min(norm(H_I),abs(L(Z)))>=e^(-2M) .                  quad (16)
$
Take $a_1$ and $P$ large enough to have,
on $h>0$,
$
 d_l<=a_1/4 quad(l in O), quad
         min(norm(H_I),abs(L(Z)))>=e^(-P) .                 quad (17)
$
Use the supremum in (10), fixed after $a_0$,
and take $P$ much larger than $M$. The extra
terms in (15) respect the local Lipschitz
bound $exp(n^C)$ with power fixed before $b$.

Use the size function on the model
$
 A_0=max lr({ d_* /rho,n^(-C'') norm(Y),
   max_(l in I) e^(d_l-a_0), max_(l in O) e^(d_l-a_1) }) .
$
Drop an empty maximum. Take $C''$ sufficiently
large for page seven and enlarge the position
bound in (9) so $A_0<=3$ is compact inside it.

#pagebreak()
= Transfer statement

Restore the roots for $O$. On the cone impose
$
 d_*<rho/1000, quad norm(F_I)<e^(-2 T_0), \
    d_l<3a_0/4 quad(l in I), quad
                         d_l<a_1/2 quad(l in O).             quad (18)
$
Here $T_0$ will be polynomially bounded in $n$
with the bound chosen before $b$. Take the
visible projection in evaluating $d_*$ and
$h$. Then $A_0<=1/100$ on (18), taking
$C''$ large and using page seven.

On (18) there is a continuous nonnegative
plurisubharmonic $V'$ for each input packet
on $S$, with
$
      V'>=1 quad "on the input under" (16), \
      V'>0 quad ==> quad h>0, \
 V'<=exp(E_1), quad
      "number of output packets"<=exp(E_1), \
                     E_1=C N^(5/6) ell^C .                 quad (19)
$
This is the construction on pages thirty
through forty-eight of the #dc with the
present size cutoff, model $I$ and function
(15). We verify the application below. In
particular one may impose (18) on an open
set without a requirement that the size
cutoff itself be plurisubharmonic. The
priority used for the submean inequality
will involve only $h$ and the root masses.
The size serves to leave room around each
actual point in the model charts.

#pagebreak()
= Precision of the approximation

Use the same transverse equation as on pages
thirty and thirty-one there, a fixed scalar
row $g_0$ of $F_I$ and a fixed unitary frame
$(y,t')$ in the spinor plane. Choose the frame
and row by (21) there so on the $y$ lines the
leading coefficients of the nonconstant $G_l$
are separated from zero and the anchor dominates
for sufficiently large polynomial modulus. The
local fiber valence is at most $k_0<=n^C$,
with multiplicity. The contour separation
and unit bounds on the compact charts have
log costs polynomial in $n$, by (22), (23)
there. They use only the polynomial position
bounds, the depth cutoffs and the anchor.

Thus we may take $A_2=n^C$ to cover these
log costs as well as the log Lipschitz costs of
$A_0,h$ and chart radii on $A_0<=3$. In
particular $d_* /rho$ costs at most
$n^C e^(a_2+C a_0)$ locally, even for the
very small tolerance in (8). Use the scales
of the #dc,
$
 P_s=1000^s P_0, quad P_0=n^(C') A_2, \
 s_*=ceil(frac(log(10k_0),log(1.005))), quad
                     T_0=100 k_0 P_(s_*) .
$
Take $C'$ large for the comparisons there.
All these powers are fixed before $b$.
By (18), $abs(g_0)<=e^(-2 T_0)$, so there
is a model root on this line on the same
visible sheet within $e^(-40 P_(s_*))$
by the unit bound and the fiber count.
This is the required approximation to a
model root. The root itself need not be
a witness for (8).

#pagebreak()
= Area and attachment

On $A_0<=3$, $h>0$ of the reduced curve
$g_0=0$ the integral of $norm(grad Y)^2$ is
at most $exp(C B_0)$. Indeed (10) restricts
*all* its signs, so (25) of the #dc applies
by the polynomial valence per packet on
almost every coordinate line. The model and
its fiber square have log algebraic degrees
at most $n^C$ independent of strengths by
clearing the radical equations. The open
restriction by $A_0$ is applied after using
the complete model to construct projection
disks. No degree for the boundary of (8)
is used.

Here are more details on the size cutoff.
The root comparison and the priorities
$
   S_s=log(1.005^s M_(P_s)/h^2), quad S_*=min_s S_s
$
on $h>0$ are those on pages thirty-four and
thirty-five there, using the positive
plurisuperharmonic root masses of $g_0$.
Use the open representative sets with
$A_0<2$, compact sets with $A_0<=1.5$ and
$A_0<=1$, and the same inequalities for
the priorities and the numbers of close roots
as on page thirty-six there. Representatives
here mean centers of the groups of roots.
They differ from the potential witnesses of
(8). The room in these inequalities and the
local Lipschitz bounds give the required open
sections on disks of radii at least
$e^(-poly(P_s))$, where $poly$ denotes a fixed
polynomial. Root overlap and attachment use
only the mass comparison in each fiber and
the Lipschitz cost of $h$. In particular a
tested point of (18) has room in $A_0$ for
the inner compact set at every attachment.

#pagebreak()
= The sign cost

The holomorphic representatives on projection
disks stay inside $A_0<=3$, with $h>0$, by
the same comparisons. Thus on those disks
$
                        1.005^(-s) h^2/M_(P_s)
$
is subharmonic, by the convex perspective
inequality. This is the function giving (27)
on page forty-one of the #dc. The boundary
attachment argument on page forty-eight
there uses $A_0<=1$ at the actual point, so
extends by zero on (18) as before. These are
the required uses of the size restriction.

For the omitted distance functions use the
same linear forms of $Y$ with lower bound
$e^(-2a_1)$ after approximation. The log
cost $log P_s$ is $O(ell)$ and $log(4/p)$
in the exit estimate (27) there is $O(ell)$
by the polynomial bounds for $h$ and the
priority. The weighted Green steps on pages
forty-two through forty-seven there therefore
apply with the same $B_0$ as there. For
$b'=ceil(N^(1/6))$ they use $O(b' B_0)$
jumps and penalty budget $O(1+N ell^3/b')$.
The log cost per priority band is at most
$
                    C(b' B_0+1+N ell^3/b') ell .
$
The $O(ell)$ bands and the visible lists
give (19) by the same gluing. Positive
values on every band require $h>0$ at the
actual projection. This finishes the proof
of the transfer statement.

#pagebreak()
= Order of choices

To summarize the scale dependence, first
fix $M,T$ and $a_0$. Fix $K$ and the exponent
$C_3$ of the disk error using $a_0$. The size
power in (10) is now fixed, so we can choose
$delta',epsilon',a_1,P$ and then $a_2$.
In (9) all the smoothing and local comparison
radii can then be fixed, as can the log costs
used to choose $A_2$ and $T_0$. All algebraic
degree requirements on projection disks concern
a scalar equation on at most $n$ labels with
no dependence on the height of the coefficients.

Now fix $b$ so large that
$
        R=n^b, quad R/N>=n^2 (T_0+a_2+P+a_1) .              quad (20)
$
The count on pages thirteen through fifteen
costs $n^(C(1+b))$, so increase $C_4$ in
the trial count after this. For each fixed
$C_4$, $K$ still dominates $k^6 ell$ and
$k (k+log d)$. The larger lists in the disk
step change only the constant in a log cost
$O_(b,C_3)(ell^3)$, absorbed in $B_0$. They
enter maxima with a common Lipschitz bound.
All the powers in (20) remain valid, increasing
the lower bound on $n$ if necessary.

Take $J_0=R^6$ and fix $C_*$ so $n^(C_*)>=10J_0$.
In particular $F>=10J_0$ for large $n$.
We next work on the lifted curve of page five
with the additional stopping rule (7).

#pagebreak()
= Projection to the witnesses

Before stopping, use the open part of (5)
with
$
 abs(L(Z))>e^(-2P), quad d_l<2a_0/3 quad(l in I), \
                           d_l<a_1/3 quad(l in O).           quad (21)
$
As on page fifteen of the #ac, hold $L(Z)$
and $Z_(h+2)$ fixed and replace
$Z_h+ii Z_(h+1)$ by $-Z_(h+2)^2/L(Z)$.
This projects holomorphically to $G_j=0$
with displacement at most $n^C e^(-J_0+2P)$.
Use hats at the projected point and put
$
     hat(v)_l=v_l sqrt(hat(G)_l/G_l) quad(l in S)
$
using the factor near one. Changes of these
depths, angles and contributions are at most
$e^(-J_0/2)$ by (20), (21) and polynomial
coordinate bounds.

The terms indexed by $O$ in $H$ before projection
cost at most $n^C exp(-W-R/(2N)+a_1)$.
Indeed $abs(v_l)^(-3)=e^(3d_l/2)$.
Since $H wedge C_j=(H-W_j) wedge C_j$,
we obtain
$
 norm(hat(H)_I+W_j)+norm(hat(F)_I)
                         <=e^(-W-R/(3N)).                  quad (22)
$
For the product term use (1) and the small
change of $C_j$. All these bounds hold also
at the stopping boundaries by continuity.

For the potential we can choose the closer
of the two roots of $hat(u)$ to $w_*$. Its
distance is at most $abs(hat(u)-u)^(1/2)$
by factoring the difference of squares.
This is at most $e^(-J_0/3)$, with no
clearance required at $u=0$.

#pagebreak()
= Accuracy of the potential

By (21), the projection error for the visible
potential is at most $n^C e^(C a_0-J_0/3)$.
The omitted terms before projection cost at
most $n^C exp(-W-R/(2N)+a_1)$. For the charge
$j$ itself, by (1),
$
              abs(w_* q_j/v_j)<=n^C e^(-D_j/2) .
$
Together with (7) and (20) these give
$
              abs(hat(cal(V))_I-V_*)<=e^(-W-R/(3N)) .
$
Hence (22) supplies (8) at the projection
itself and $d_*=0$ there. In particular (18)
holds with room by (20). The choice for
$sqrt(hat(u))$ was only used at this point.
We never ask for a holomorphic choice of this
root on the projected surface.

At the launch (4), (21) holds and the projected
point satisfies (16), by (22). Use an input
packet containing the projected roots there.
Pull back $V'$ from (19), taking the maximum
over the two spinor lifts. These are locally
holomorphic since $L(Z)!=0$. This gives a
continuous subharmonic test $V''$ on (21),
at least one at launch and at most $e^(E_1)$.
By (17), (22), its positive set satisfies
$
 abs(L(Z))>=e^(-P), quad norm(W_j)>=e^(-2P), \
                      d_l<=a_1/4+1 quad(l in O).             quad (23)
$
In particular $d_j>=2(D_j-2P-C ell)/3$ there.
Thus we may paste zero across the walls in
(21) other than the visible depth walls.
The same bounds give zero near $d_j=J_0$.

#pagebreak()
= The remaining depth walls

Use the extension on pages eighteen and
nineteen of the #ac in the stopped domain.
For each $i in I$ other than $1$ take components
of $d_i>a_0/2$ there meeting the positive set
of the preceding test. The domain already
requires $d_j>J_0$. On these components put
$
 P_j=C' ell-log norm(W_j), \
            Z_i=e^(2E_1) (d_i-a_0/2-J_0^(-1/2) P_j)_+ .
$
Use zero elsewhere. Here $P_j>=0$ by (1),
and it is superharmonic since $W_j$ is
holomorphic and nonzero. Indeed its column
could vanish only at $z=0$ or $z=y_j$, both
excluded by $0<abs(G_j)<e^(-J_0)$.
Thus $Z_i$ is continuous and subharmonic,
pasting at $d_i=a_0/2$. For $J_0<d_j<=2J_0$
we have
$
 P_j>=D_j-3J_0-C ell>=6J_0, quad d_i<=2R+C ell ,
$
so $Z_i=0$. At positive points of $V''$ with
$d_i>=3a_0/5$ the bound $P_j<=C' ell+2P$
instead gives $Z_i>=V''$.

Consequently the maximum over the $Z_i$,
zero and $V''$ where defined gives a continuous
subharmonic function on the stopped open
domain. It is at least one at launch and
at most $e^(3E_1)$ for large $n$. One may
take boundary upper limits. All estimates
on the lower wall of (5) hold uniformly
near that wall.

#pagebreak()
= Packet cost and conclusion

The positive set on (21) uses at most
$e^(2E_1)$ original packets by (19). Subdivide
the projected angles to width $pi/8$ first,
using only $n^C$ choices per packet by the
linear tests of the #dc in $(hat(z),hat(u))$.
The changes of angle in projection are tiny.
The free root $v_j$ costs four half-planes.

On each component used for $Z_i$ the
two-contact estimate on page four bounds
displacement in $z$ by $exp(-sqrt(T)/4)$.
All roots except at most three thus stay
within angle $1/100$ of their values at
a positive point of $V''$ on it, by (1) and
continuity. Use the same angular subdivision
at those points and allow all choices of
the exceptions. This costs $n^C$ per packet
over *all* such components. We may enlarge
the sectors with slack to cover limits as
well. Hence at most $e^(3E_1)$ packets suffice
at ordinary exits carrying a positive upper
limit of our test. Denote this list by $cal(P)$.

Apply submean upstairs until exit from (5) or
the stop (7). The latter costs at most
$n^C e^(3E_1-F)$ in expectation and the
$d_j=J_0$ wall costs zero. The law of the
other exits projected onto $partial V$ is
dominated by $omega_Q$, by stopping nonnegative
harmonic extensions pulled back from $V$.
Equivalently use the Brownian motion on the
finite normalized cover of $V$ projected by a
change of clock. Thus
$
    1 <= n^C e^(3E_1-F)+e^(6E_1) max_(Pi in cal(P)) omega_Q (Pi) .
$
Since $E_1=o(n)$ this proves (3), completing
the proof of (2).
