#set document(title: "High entropy on a Coulomb polar curve")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let Re = math.op("Re")
#let Im = math.op("Im")
#let ii = math.upright("i")
#let pr = math.op("Pr")
#let ent = math.op("Ent")

= High entropy on a Coulomb polar curve

The #pa bounds the area in each packet of a curve
through the equilibria. It also bounds the exit
flux in each packet. Can a common short list of
packets capture a fixed share of the exits from
a physical equilibrium?

We give examples where this fails even for a single
start, for nearly all choices of the two polar
rows. The exit signs can have Shannon entropy
arbitrarily close to one bit per site. The expected
number of different labels visited very close to
their contacts can likewise be nearly the number
of sites.

However, the *largest* packet probability has order
$1/(log n)$. In particular these examples do not
preclude capturing an $exp(-o(n))$ share by a
short list. That smaller share could still suffice
for counting by the flux estimate.

== Mechanism

Four positive charges give a simple equilibrium and
a regular local polar curve. Add many weak charges
in a small cluster near the equilibrium. The
squared distances on the original curve have
separated zeros. On the perturbed curve we can
still use one complex coordinate, with its square
root choices, until reaching much smaller holes.
A planar Brownian path hits many of the larger
neighborhoods, and each visit can randomize a sign.
A faster escape has small but significant probability
and can avoid all these neighborhoods.

The proofs here are on paper. No multiplicity of
equilibria is inferred from the entropy.

#pagebreak()
= The exit law

Use the notation and normalization of the #pa.
In particular the anchor has largest absolute
charge, rescaled to one. For the holomorphic field
$H=(f,g)$ on the normalized distance graph, take
independent uniform complex unit rows $a,b$ on
$CC^6$ and use
$
           Y={a H=b H=0}, quad Omega={norm(H)<r}
$
on the normalization of the reduced curve, where
$1<r<2$ is any regular value there. At a simple
physical zero $P$ with transverse polar equations
there is a distinguished point of the normalization.
Use harmonic measure from it on $partial Omega$,
or equivalently the law of first exit by Brownian
motion on that surface.

A packet specifies for each signed distance ratio
$v_j$ an open half-plane through zero. One can also
use a half-open convention. We assign the sign
$
 s(w)=cases(
   +1 & Re w>0 " or " (Re w=0 " and " Im w>0),
   -1 & "otherwise"
 )
$
for $w!=0$. The possible lists $S=(s(v_j))$ will be
called the exit signs. For a finite random variable
$U$ write
$
         ent(U)=-sum_u p_u log_2 p_u, quad p_u=pr(U=u),
$
with zero terms omitted. All other logarithms
unless marked are natural.

We use conformal invariance of harmonic measure.
In a holomorphic coordinate with nonvanishing
differential, one may run ordinary planar Brownian
motion and lift, stopping where the coordinate
description ends. Indeed the Laplacian in such a
coordinate differs by a positive scalar, changing
time but not harmonic functions or exit laws.

#pagebreak()
= Statement

Fix $0<epsilon<1/4$. For all sufficiently large
$n$ there are $n$ sites in the real unit ball,
positive charges, and a simple physical equilibrium
$P$ with the following properties.

+ The four-column hypothesis including infinity
  in the #pa holds with $L=C log n$. The log ratio
  of the largest to the smallest strength is
  $n(log n)^2$.
+ With probability at least $1-epsilon$ over the
  rows, $Y$ is transverse off the finite base set
  $H=0$ and also at $P$. Both the area and flux
  bounds (1), (2) of the #pa hold simultaneously
  for every packet, with upper bound $e^(C L)$.
  For these same rows all the conclusions below
  hold at *every* regular $r$ in the indicated
  interval.

The exit signs satisfy
$
                         ent(S)>=(1-epsilon)n .                quad (1)
$
For any union $E$ of $N>=1$ packets, with arbitrary
directions and also allowing the half-open
convention, the exit law satisfies
$
         pr(E)<= C (frac(1,log n)+frac(log(N+1),n)).          quad (2)
$
Yet some single open packet has probability at least
$c/(log n)$. Thus the min entropy $-log_2 max_s pr(S=s)$
is $log_2 log n+O(1)$.

The positive constants $C,c$ may change from line
to line. They may depend on $epsilon$ but are independent of
$n$, the rows in the good event and $r$. The
absolute constants in the area argument will
suffice after enlarging $L$. We give a variant
at log ratio $C n log n$ at the end.

#pagebreak()
= The four large charges

Use dimensionless coordinates $X$ and sites $P_j$.
The physical positions will be $x=alpha X$ and
$p_j=alpha P_j$ with $alpha>0$ a small fixed
constant. Take the four sites
$
  P_1=-(1,1,1), quad P_2=e_1, quad P_3=e_2, quad P_4=e_3
$
with strengths $1,q,q,q$, where $q=1/(3 sqrt(3))$.
Write $R_j^2=(X-P_j) dot (X-P_j)$ with the bilinear
dot product. Use positive roots near the real
origin. The four-site dimensionless field
$
                  F^0=sum_(j=1)^4 q_j frac(X-P_j,R_j^3)
$
vanishes at zero. Its derivative there is
$q(I-b_0 b_0^t)$ for $b_0=(1,1,1)^t$, which is
invertible. Indeed the three coordinate sites
have derivatives summing to zero and the other
site gives this matrix.

For any of the arrays below put $F$ for the full
dimensionless field, and set
$
           K=(R_1 F,-alpha (X-P_1) times R_1 F) .             quad (3)
$
Thus $K=alpha H$ in these coordinates with anchor
one, $v_j=R_j/R_1$. This follows from the formulas
for $f,g$ on the real locus, or directly by
inversion about the anchor. Our local graph uses
$R_1$ nonzero on a fixed neighborhood of the
origin with a fixed root, so it gives local
coordinates for the normalized graph. In fact
$z=(X-P_1)/(alpha R_1^2)$ determines $X$ here.

Write $K^0$ for (3) with $F^0$. We first choose
rows and a small disk for this field before adding
the other terms.

#pagebreak()
= Typical row directions

At $alpha=0$ in (3) the derivative of $K^0$ at
zero has an invertible first block and zero second
block. With probability one the two linearized
rows $a K^0,b K^0$ have rank two and their common
kernel has a unique vector $h$ with $h_2=1$.
Also
$
               h dot h!=0, quad h_2^2+h_3^2!=0 .
$
Indeed the exceptional conditions are proper
polynomial conditions after clearing the nonzero
minor, as seen by taking kernel $CC e_2$.
One may generate the rows by normalizing independent
vectors with smooth complex Gaussian densities,
since the conditions are invariant under row
scaling.

Take a compact set of such row pairs of probability
at least $1-epsilon/2$. For $0<=alpha<=alpha_0$
with $alpha_0$ sufficiently small, the same tests
hold uniformly with positive margins, now taking
$h$ for the derivative at that $alpha$. Solve
the two polar equations for $(X_1,X_3)$ near zero
using
$
                            t=X_2
$
as parameter. This gives $X^0(t)=t h+O(t^2)$ on
a fixed disk, with uniformly bounded derivatives
on a smaller fixed disk. All implicit inverses
are uniformly bounded there. This follows from
the holomorphic implicit function theorem and
compactness, shrinking the disk and $alpha_0$
as necessary.

In particular, on the smaller disk
$
     c_0 abs(t)<=norm(K^0 (X^0 (t)))<=C_0 abs(t) .            quad (4)
$
The lower bound holds because the first block has
invertible derivative and $X_2^0=t$. The constants
are positive and uniform in the stated compact
ranges.

#pagebreak()
= Locating the weak sites

Choose a large fixed integer $A$, to be specified
in terms of $epsilon$. Put $sigma=n^(-A)$. The
other $m=n-4$ sites have the form
$
      P_j=(s_j,s_j^2,s_j^3), quad
               sigma<= s_j<=(1+eta) sigma, quad j>=5
$
for a fixed sufficiently small $eta>0$, in increasing
order with gaps at least $c sigma/n$.

Consider first the squared distances on the
*four-site* polar graph. Write
$
      Q_(j)(t)=(X^0 (t)-P_j) dot (X^0 (t)-P_j).
$
For a variable $s$ in place of $s_j$ the Taylor
expansion is
$
         (h dot h)t^2-2h_1 s t+s^2+O((abs(t)+abs(s))^3).
$
The polynomial $(h dot h)c^2-2 h_1 c+1$ has two
distinct nonzero roots $c_+,c_-$ by page five.
Their sizes and their separation have uniform
lower bounds, and their sizes are bounded above.
After $t=s c$ divide by $s^2$ and solve at these
roots. Thus the two zeros in a small fixed disk are
$
                     t_j^nu=c_nu s_j+O(s_j^2) ,
$
where the superscript and subscript $nu$ denote
the two choices of sign. There are no others on
this disk by Rouché on its boundary, first with
$s=0$ and then with $s$ small.

The two lists stay a distance at least $c sigma$
apart by taking $eta$ small. Within each list,
$
                abs(t_j^nu-t_l^nu)>=c sigma abs(j-l)/n .
$
Indeed the derivative in $s$ is $c_nu+O(s)$
uniformly by the same implicit calculation.

#pagebreak()
= Fixed sizes and margins

On a possibly smaller fixed disk containing all the
indicated zeros we have
$
   Q_(j)(t)=(t-t_j^+)(t-t_j^-) U_(j)(t), quad
                c<=abs(U_(j)(t))<=C .                          quad (5)
$
The bounds follow on a fixed circle by the
expansion and inside by the maximum principle for
the quotient and its reciprocal.

Fix a small rational $alpha>0$ with
$alpha<=alpha_0$, so that the disk $abs(t)<=R_+$
and an enlargement fit inside all previous disks,
where we use
$
             R_-=alpha/(4 C_0), quad R_+=frac(4 alpha,c_0) .
$
We may make $alpha$ smaller for the angular
estimate below. This also puts all actual sites
inside the unit ball.

The $s_j$ can be taken rational with common
denominator $n^(A+7)$ so that no four sites are
coplanar. Indeed assign disjoint intervals of
length $c sigma/n$ with gaps of that size. At
each stage avoid all planes through three already
chosen sites. The moment curve is in no such
plane, and each plane rules out at most three
points. There are $O(n^3)$ planes and at least
$c n^6$ available grid points in the assigned
interval. The initial tetrahedron is noncoplanar.
The induction excludes collinear triples as well.

Consequently every four columns including possible
use of infinity are independent. Without infinity
use the coordinates $(1,p_j)$, and with it use
noncollinearity and its last coordinate. All
entries have polynomially bounded common denominator
and bounded modulus. A nonzero minor thus gives a
least singular value at least $n^(-C)$, as needed.

#pagebreak()
= Adding positive charges

Use a depth $D>=n log n$ and give each of the
weak sites strength $e^(-D)$. Adjust just the
three strengths at $e_1,e_2,e_3$ so that $F(0)=0$.
The changes have size $O(n e^(-D) sigma^(-2))$
since their columns at zero are the negative
coordinate vectors. The derivative changes by
$O(n e^(-D) sigma^(-3))$. Thus the strengths stay
positive, the largest remains one, and zero is
a simple physical equilibrium. In particular the
polar rows are still transverse there. The main
case will be $D=n(log n)^2$.

Set
$
                    d=exp(-D/10).
$
On $abs(t)<=R_+$ remove the open holes of radius
$d$ centered at the $2m$ points $t_j^nu$. Use
the cover of the remainder obtained by taking
all roots $w_j^2=Q_(j)(t)$ for $j>=5$. Over this
cover there is a graph $X(t,w)$ solving the full
polar equations, holomorphic on a neighborhood,
with
$
    X_2=t, quad norm(X-X^0 (t))<=e^(-D/2), quad abs(R_j/w_j-1)<= e^(-D/5) quad (j>=5).             quad (6)
$
Here $R_j$ are the full distance roots evaluated
on the graph. The four other roots use their
original analytic choices near the origin.

The resulting graph passes through our physical
point with the positive choices. There is no
assumption about the rest of $Y$ over the same
$t$, or about its behavior inside the holes. We
only need the graph up to its own boundary.

#pagebreak()
= Verifying the graph

At each $(t,w)$ as on page eight use a ball of
radius $e^(-D/2)$ about the original transverse
coordinates, with $t$ fixed. By (5) each $Q_(j)(t)$
has modulus at least $c d^2$. On the ball the full
squared distance differs by $O(e^(-D/2))$, so can
be rooted using $w_j$ with the relative bound (6).
The four other roots stay uniformly off zero.

The change in the polar rows on the ball is
$O(n e^(-D) d^(-3))$ including the strength
corrections. Its first derivative is
$O(n e^(-D) d^(-5))$, by direct differentiation.
The first bound is $o(e^(-D/2))$ and the second
is $o(1)$. Apply the inverse of the original
transverse linearization at the center, which is
uniformly bounded by page five. Subtracting these
transformed full rows from the input gives a
contraction into the interior of the ball, with
derivative norm less than $1/2$. The original
rows have bounded second derivatives here.

This proves unique solvability on the ball,
transversality there at the solution, and
holomorphic continuation on the cover by local
uniqueness. At zero the exact physical solution
has the indicated roots and lies in its ball.
Different sign choices give different lifted
points by (6), and the coordinate $t$ is recovered
from $X$. This is an open portion of the smooth
polar curve, including at our start.

By (4) and the small perturbation, the full graph
has $norm(H)<1$ for $abs(t)<=R_-$ outside the holes,
and $norm(H)>2$ for $abs(t)=R_+$. The factor
$1/alpha$ in passing from $K$ to $H$ is fixed.

#pagebreak()
= Choosing transverse rows with small areas

For completeness we verify the simultaneous area
requirement. The proof of the #pa gives the stated
estimates with probability at least $1-epsilon/2$
for the rows, for large $n$. Here are the details
of the choice.

For almost every first row the scalar surface is
smooth off the finite base set. Its volume and
integral of $abs(log norm(H))$ on the enlarged
charts have bounds $e^(C L)$ independent of the
row by (5), (7) of that argument. For a uniform
independent second row $b$, the expectation of
$
                          frac(norm(H),abs(b H))
$
at any nonbase point is bounded by an absolute
constant. On each scalar surface chart of nonzero
volume, Jensen and Fubini bound the expected
exponential of the *mean* logarithm of this ratio
by the same constant. There are at most
$exp(C L+n log 2)$ charts including all ordinary
signs. Thus except on a set of probability at
most $epsilon/2$ all these means are bounded by
$C'(L+n)$, taking an absolute $C'$ sufficiently
large for $n$ large. Transversality off the base
set has conditional probability one by Sard's
theorem as in the same proof.

The remaining area and flux estimates of that
theorem are deterministic for these choices,
including all packets and regular radii. Intersect
with the compact set on page five. From now on
fix any pair in the intersection, of probability
at least $1-epsilon$. The formulas below are
uniform for all such pairs.

#pagebreak()
= A planar experiment

Start ordinary planar Brownian motion at $t=0$
and stop it at its first hit of $abs(t)=R_-$. For
now ignore the tiny holes. The path misses the
finitely many zeros $t_j^nu$ almost surely. Follow
the roots $w_j$ from the positive choices along
this planar path.

At the stopping circle the signs of these roots
can be recorded using reference roots defined on
an outer annulus. Indeed for
$
                  B sigma<=abs(t)<= R_+                         quad (7)
$
with a sufficiently large fixed $B$ all the zeros
lie inside its inner circle. Uniformly there
$
        Q_(j)(t)=(h dot h)t^2 (1+O(abs(t)+sigma/abs(t))).
$
Fix one square root $c_h$ of $h dot h$. Taking
$B$ large and $alpha$ sufficiently small makes
the roots near $c_h t$ single valued on this annulus,
with relative error less than $1/100$. We use
these as references, and let
$
                      Z in {1,-1}^m
$
be the signs relative to them at the stopping
circle. The choices of $B$ and $alpha$ use just
the uniform estimates of pages five through seven.

Until hitting a tiny hole the lift to (6) is a
Brownian experiment on the actual polar curve,
up to time change. This follows by page two,
using the ordinary covering coordinate $t$. One
can run it on the punctured disk by path lifting
and stop at the first hole or the field boundary.
If needed afterwards, continue intrinsically on
the curve using the Markov property.

#pagebreak()
= Comparing the exits

The probability of reaching *any* tiny hole before
$abs(t)=R_-$ is at most
$
                          C frac(n log n,D) .                       quad (8)
$
For a center at distance $l$ from zero, enlarge the
outer disk to one of radius $2R_-$ about this
center. The probability to reach its hole before
the enlarged boundary is
$
                   frac(log(2R_- / l),log(2R_- / d)),
$
by harmonicity of the logarithmic radius. Use
$l>=c sigma$ and sum over the holes. This formula
also shows that individual points are missed by
letting the inner radius go to zero.

After reaching $R_-$, the planar probability to
return to $B sigma$ before $R_+$ is
$
                     frac(log(R_+ / R_-),log(R_+ /(B sigma)))
                                      <=C/(log n) .               quad (9)
$
Except for (8), (9), the actual exit therefore occurs
on (7) on the graph, without changing any of the
reference signs $Z$. In fact the field is small
through $R_-$ and large on the outer circle. We
can continue the planar path for (9) even if the
actual exit occurs earlier.

Thus with failure probability at most
$
                    p_*=C(1/(log n)+frac(n log n,D)),
$
the terminal point has, for every weak site,
$
               abs(v_j/(Z_j W)-1)<1/10, quad W=c_h t/R_1 .    quad (10)
$
Here $R_1$ is evaluated at the actual exit. The
comparison also uses (6). This gives a coupling
of the planar bits with the full exit distribution
even though only the latter has an actual field
boundary.

#pagebreak()
= Reading the reference signs

On the successful event of page twelve, for any
fixed list of unit numbers $beta_j$, the words
$
                   (s(beta_j v_j) Z_j)_(j>=5)
$
belong to a list of size at most $n^C$. In
particular one packet of arbitrary directions
can capture only this many distinct $Z$ on that
event.

To prove it, divide the direction of $W$ into
$64$ equal sectors. By (10) the direction of
$beta_j v_j/Z_j$ is within $pi/8$ of $beta_j$
times the sector midpoint. If this window cannot
touch the imaginary axis then the indicated sign
is fixed. Otherwise the imaginary part has fixed
nonzero sign. The side of the axis is then read
from the sign of
$
                    Im(beta_j^2 G_j),
$
using the convention on the axis if this vanishes.
Here $s(-w)=-s(w)$ for $w!=0$.

These last signs have only polynomially many
joint patterns. Indeed $G_j$ is a real linear
combination of the complex coordinates
$
                   (X dot X,X,1)/R_1^2
$
with coefficients depending on $P_j$. After
multiplication by $beta_j^2$ the imaginary parts
are still real linear forms of a point of fixed
real dimension ten. An arrangement of $m$ real
hyperplanes in fixed dimension has polynomially
many faces, including all sign patterns with
equalities.

For $beta_j=1$ the word is determined by $Z$
and the weak entries of $S$. Hence the conditional
entropy of $Z$ given $S$ is bounded by
$
                 ent(Z | S)<=1+C log n+p_* m .               quad (11)
$
First reveal whether the coupling succeeded,
then the correction word or all $m$ bits.

#pagebreak()
= Recording close visits

Return to the planar experiment of page eleven.
For each weak site designate one center $t_j^+$.
Take concentric disks there with radii
$
                 u=sigma/n^4, quad U=sigma/n^2 .
$
All outer disks are pairwise disjoint and each
contains exactly one zero of the entire list
by the separation on page six. None contains
the starting point. Count a label as visited if
its inner circle is reached before $R_-$. Write
$J$ for the number of visited labels.

Each label has probability at least
$
                        A/(A+4)-O(1/(log n))                   quad (12)
$
of being visited. Indeed take the smaller outer
circle of radius $R_-/2$ about its center in the
calculation of page twelve, using $u$ in place
of $d$. The distance from zero to the center is
between $c sigma$ and $C sigma$. In particular
$
                 bb(E) J>= m (A/(A+4)-O(1/(log n))).
$

For a visited label cut out the piece of path from
its first hit of the inner circle until its next
hit of the outer circle of radius $U$. The latter
occurs before the stop at $R_-$. Call the data left
over the exterior record, including both endpoints
of each removed piece and the order and identity of
the cuts. We keep the exterior pieces separately
without times spent on the removed pieces. There
are at most $m$ cuts and the record determines $J$.

On each cut, the root $w_j$ at its particular label
can acquire either of two signs. We next give the
conditional law responsible for the entropy
estimate.

#pagebreak()
= Randomization on the annuli

Given the exterior record, the two sign options
on each cut have conditional probabilities at most
$
                             (1+C/n)/2 ,
$
independently over the cuts. No other root can
have a sign ambiguity from that cut.

Indeed, in the outer disk at a label $j$, all
other roots are single valued and the root $w_j$
is a nonvanishing analytic factor times a square
root of $t-t_j^+$. Lift the planar motion on the
cut to this last root, starting with a fixed
choice at its initial point. The exit law on the
circle of radius $sqrt(U)$ is the Poisson kernel
for the disk from a point at radius $sqrt(u)$.
This follows by conformal invariance off zero,
which is missed almost surely. Its density relative
to uniform measure is between
$
         frac(1-1/n,1+1/n) quad "and" quad frac(1+1/n,1-1/n)
$
because $sqrt(u/U)=1/n$. Given the projected
exit point, the two antipodal options have weights
proportional to these densities at them. This
gives the asserted bound.

More explicitly, detect the next cut by running
to the first still unvisited inner circle or the
stopping circle. In the former case the strong
Markov property gives the just computed joint law
of outer exit point and binary choice. From that
outer point the planar continuation is independent
of the choice. No other visit can start inside the
removed piece. Iterating at most $m$ times gives
conditional independence by multiplying these
kernels. For each cut fix a starting root using
only its starting location. Any incoming sign
relative to this convention is simply propagated
multiplicatively.

#pagebreak()
= Entropy and a small-list estimate

For a fixed exterior record the binary choices
alter distinct entries of $Z$. In fact lifting
each remaining piece transports all signs by fixed
bijections, commuting with each separate sign
change. The conditional law therefore satisfies
$
       max_z pr(Z=z | "record") <= 2^(-J) (1+C/n)^J .
$
Consequently
$
             ent(Z)>=bb(E) J - C,                            quad (13) \
             pr(Z in cal(A)) <= pr(J<=k)+C sharp cal(A) 2^(-k)    quad (14)
$
for any deterministic list $cal(A)$ and integer
$k>=0$. For (13), entropy cannot increase on
average by conditioning, and each conditional
entropy is at least the negative base-two
logarithm of its largest atom.

Use (11) and the entropy chain rule. Then
$
 ent(S) &>=ent(Z)-ent(Z | S) \
        &>=m (A/(A+4)-O(1/(log n))-p_*)-C log n .
$
Choose $A$ large enough that $4/(A+4)<epsilon/4$.
With $D=n(log n)^2$ this proves (1) for large $n$.

For the stronger assertion about all short lists,
it is important to handle the lower tail of $J$.
A path can miss many labels at once by leaving
the cluster unusually quickly. The next two pages
show that for $0<=k<=m/2$,
$
              pr(J<=k)<=C (1/(log n)+k/n).                    quad (15)
$
We will only use Brownian motion in the plane for
this estimate.

#pagebreak()
= Excursions around the cluster

Scale the plane by $1/sigma$. The designated
centers then have bounded modulus, and distances
between them at least $c abs(j-l)/n$. The inner
radii are $n^(-4)$. Choose $B$ on page eleven
large enough that the centers all have modulus
less than $B/10$.

Start a trial on the circle of radius $B$ and
run until first reaching radius $2B$. Pay attention
only to centers not yet counted in earlier trials,
ignoring *all* visits between trials or before the
first trial. For each fresh center the probability
of hitting its inner disk during this trial lies
between $c/(log n)$ and $C/(log n)$ uniformly over the
starting location. Apply the logarithmic radius
calculation about the center using outer radii
$3B/2$ and $3B$, inside and outside the trial
disk respectively.

Starting from the inner circle at $j$, the
probability of also visiting $l!=j$ before the
end of the trial is at most
$
                C frac(log(C' n/abs(j-l)),log n)
$
by the same upper estimate, taking $C'$ large.
If $M$ is the number of fresh centers visited
in this trial, the second moment is bounded by
$
                    bb(E) M^2<=C n^2/(log n)^2 .
$
Indeed for each pair split into the two possible
first hits and apply the strong Markov property,
using $sum_(i=1)^n log(C'n/i)<=C n$. The diagonal
terms cost at most $C n/(log n)$.

While at least $m/2$ centers are fresh, the mean
is at least $c n/(log n)$. By Cauchy–Schwarz applied
above half that lower bound, a gain of at least
$c' n/(log n)$ then has probability at least $p_0>0$
uniformly over the history at trial start.

#pagebreak()
= The number of trials

After a trial, return to the circle of radius $B$
to start the next. In the actual experiment reaching
$R_-/sigma$ first stops the procedure. Its conditional
probability on each return attempt is
$
                           frac(log 2,log(R_- /(B sigma)))
                                   <=C/(log n) .
$
For comparison continue an unrestricted planar
motion even after such a stop. Returns to $B$ occur
almost surely, by sending the outer radius to
infinity in this formula.

In the continued process let $N_k$ be the number
of trials until *more* than $k$ different centers
are counted in the trials. Before this happens
at least $m/2$ are still fresh. Hence
$
                 bb(E) N_k <= C (1+frac(k log n,n)) .
$
Indeed at most $1+floor(frac(k log n,c' n))$ gains
of the size on page seventeen suffice, and the
conditional waiting time for each, or for earlier
completion, has a geometric tail with parameter
$p_0$. The actual motion first reaches $B$ before
its stop. If $J<=k$ there was a return attempt
ending at $R_-/sigma$ before trial $N_k$. Taking
conditional probabilities at each trial end and
summing gives (15).

== Applying the list estimate

For $N$ packets, page thirteen supplies a list
of at most $N n^C$ possible $Z$ on success in
the coupling. Take
$
                 k=ceil(log_2 (N n^(C+2)))
$
in (14). If $k<=m/2$, use (15), (8) and (9) to
obtain (2) at the main depth. If $k>m/2$ then
the right side of (2) already dominates one for
large $n$ after a constant change.

#pagebreak()
= A packet of relatively large mass

We verify the lower bound directly. Work in the
scaled plane of page seventeen until radius $2B$.
There is probability at least $c>0$ of following
one prescribed corridor from zero to that radius,
missing all holes, with the same reference signs
at arrival.

Here are details of the uniformity. The two center
lists after scaling lie in two narrow angular
windows about the rays $c_+,c_-$. By page six
they have modulus bounded below by a fixed
positive constant. Choose a ray separated from
both directions by at least $pi/3$. A tube of
fixed small radius about its segment up to $3B$
misses all centers by a fixed margin and can be
taken convex. The roots there are single valued.
Following the segment within this tube has positive
probability independent of its direction. For
example, divide a parametrized straight path into
finitely many equal increments, require Brownian
positions at the subdivision times to fall in small
disks about them, and require each Brownian bridge
to stay close to its chord. The Gaussian densities
are positive and the bridge events have positive
probability by taking the time steps short, using
the Brownian maximal inequality after subtracting
the linear endpoint term. At the first hit of $2B$, the possible endpoints
lie on a connected arc in (7) within the tube.
Thus the reference signs there are fixed.

Revert to the original scale. From radius
$2B sigma$ the probability to reach $R_-$ before
$B sigma$ is
$
                  frac(log 2,log(R_- /(B sigma)))>= c/(log n) .
$
On this event the field stays below one and the reference
signs remain unchanged until $R_-$.
No subtraction of the error probability in (8)
is needed.

#pagebreak()
= An open packet and the depth cost

From any point of the circle $R_-$ there is also
a uniformly positive probability to arrange the
following final motion. Stay first between
$R_-/2$ and $2 R_-$ and move near the ray on
which $c_h t$ is positive real. Then follow that
ray out to $R_+$ within angular error $pi/8$,
allowing a slight overrun to ensure the hit.
Use the tube argument of page nineteen on a
polygonal approximation to an arc followed by a
radial segment. The radii are fixed, with bounded
length and a uniform tube size, so a bounded
number of subdivisions suffices.

On the initial turning part the field is still
less than one by (4), (6) and the choice of $R_-$.
On the outgoing part the exit must occur by
$R_+$. The four original distances stay close to
positive real numbers throughout, shrinking the
fixed $alpha$ if necessary. In particular $R_1$
has argument less than $pi/8$ in absolute value.
By (10) each weak ratio at exit lies strictly
in the right or left half-plane according to its
fixed reference sign. This proves the claimed
open packet probability. For the upper bound on
any one half-open sign word use (2) with $N=1$.

== Other depths

For every $D>=n log n$ the same argument gives
(2) with an added term $C frac(n log n,D)$. The constant
does not depend on $D$. In (1) one may take
$D=C_epsilon n log n$ for a sufficiently large
constant by page sixteen. The open packet lower
bound still applies. The upper bound with the extra
term does not give vanishing mass in this last
regime.

#pagebreak()
= What this tests

For a concrete measure of close visits, use the
quantity
$
                 lambda_j=sup_(0!=w in V) frac(abs(w_j)^2,norm(w)^2)
$
where $V$ consists of all vectors
$
              ((a_0+a' dot p_l+a_4 norm(p_l)^2)/G_l)_(l=1)^n
$
with five arbitrary complex coefficients. It is
the squared length of the projection of coordinate
vector $j$ onto $V$. Thus at any one point
$sum_j lambda_j<=5$. This does not bound the
number of labels that become large along the path.

In fact on our graph at the inner circle at $j$
on page fourteen, $abs(G_j)<=C sigma^2/n^4$.
For any other weak label $l$,
$
                      abs(G_l)>=c sigma^2/n
$
by (5), (6) and the two list separations. The
original four ratios have moduli bounded below.
The test $w_l=1/G_l$ gives $lambda_j>=1-C n^(-5)$.
If a planar visit occurs and the event in (8)
does not, the actual path reaches that inner
circle before exiting. Thus (8) and (12) give at
least $(1-epsilon)n$ different labels attaining
this bound in expectation, for large $n$ at the
main depth.

The example rules out a sublinear expectation of
this kind from packet area and the given geometric
margins alone. It also rules out uniformly capturing
a constant share of harmonic measure by a list of
subexponential size under those hypotheses. It
leaves open selecting an exceptional pair of rows,
using the population of starts together, or
extracting a much smaller share with subexponential
cost. The last possibility is realized here by
the single packet on page twenty.
