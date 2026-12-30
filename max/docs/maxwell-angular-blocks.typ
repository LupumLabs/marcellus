#set document(title: "Independent angular turns in a small Coulomb field")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar curve]
#let rq = link("maxwell-radial-quantiles.typ")[radial comparisons]
#let po = link("maxwell-pair-omission.typ")[pair omission argument]
#let pw = link("maxwell-pair-windings.typ")[pair winding estimate]
#let km = link("https://arxiv.org/pdf/math/9810036#page=14")[Kleinbock and Margulis, Theorem 5.2]
#let bpr = link("https://arxiv.org/abs/math/0603256")[Basu, Pollack and Roy]
#let wedge = $∧$
#let card = math.op("card")
#let pr = math.op("Pr")
#let EE = math.bb("E")
#let ii = math.upright("i")
#let re = math.op("Re")
#let im = math.op("Im")
#let grad = math.nabla
#let dist = math.op("dist")
#let spanop = math.op("span")

= Angular turns close to the null cone

The #rq for signed Coulomb equilibria lead
to a motion in three complex dimensions where
a vector can be large while its bilinear square
is small. There is then a projective angular
coordinate. Many squared distances can be close
to linear or quadratic functions of this one
coordinate, up to a common factor.

Here we study one such region, with polynomial
accuracy and separated angular zeros. We allow
real charges of either sign at arbitrary
polynomial logarithmic depths. We give a
condition on the distribution of the sites.

*Result.* At any stop in this region,
including a first hit on any part of its
boundary, the signs lie in a list of
$exp(o(n))$ packets with high probability.
The error can be any prescribed inverse
power, with a corresponding choice of the
distribution test.

The small error in an angular model can be
much larger than the quantity whose square
root we are following. Near each zero we
change to a holomorphic coordinate recording
the actual root. An annulus gives a way back
to the angular coordinate with a small loss
in comparing the laws of the signs.

To test the field against many independent
turns we use two arguments. One uses small
critical values. The other uses quantitative
nondivergence for lattices. These are paper
results. We do not address continuation
outside the region or prove an unrestricted
equilibrium count.

#pagebreak()
= Sites and coordinates

Put $ell=log(n+2)$, $epsilon=n^(-5)$,
$r=n^(-2)$ and $p=(0,0,1)$. Fix $A,M>=1$.
In the real unit ball use the following
sites, given in terms of inverse sites $c_i$,
with $2<=i<=n$ unless otherwise indicated.
$
 b_1=0, quad c_i=p+epsilon a_i, quad b_i=frac(c_i,norm(c_i)^2).
$
Take distinct $a_i$ in a fixed small closed
ball about $(-8,0,15)$. We specify how small
below. In particular $norm(c_i)>1$. Use real
charges with
$
         q_1=1, quad e^(-n^A)<=abs(q_i)<=1.
$
On the #pa or any complex curve carrying this
graph put
$
 s=z dot z, quad G_l=1-2b_l dot z+norm(b_l)^2 s, \
 v_l^2=G_l!=0, quad v_1=1, quad
 H=sum_(l=1)^n frac(q_l,v_l^3)(z-s b_l,z times b_l).
$
As usual use complex bilinear products and
Hermitian norms.

Use the chart
$
 phi(t)=(1-t^2,ii(1+t^2),2t), quad e=(1,-ii,0), \
 Z=z-p=R(phi(t)+h e), quad
 u=frac(2 R h,epsilon), quad v=frac(epsilon,2R).
$
Here $v$ without subscript is a coordinate.
We have $e dot phi=2$, $phi dot phi=e dot e=0$,
$R=e dot Z/2$, $t=Z_3/(2R)$ and $h=u v$.
These are holomorphic coordinates where $R!=0$,
using $(t,R,h)$ as independent.

#pagebreak()
= Angular zeros

Use
$
 P_(a)(t)=-phi(t) dot a, quad P_i=P_(a_i), \
 D_i=P_(i)(t)+u+v norm(a_i)^2-u v e dot a_i.
$
Then
$
                       G_i=frac(2 R epsilon,norm(c_i)^2)D_i.  quad (1)
$
Indeed $Z dot Z=4 R^2 h$ and
$norm(c_i)^2 G_i=(Z-epsilon a_i) dot (Z-epsilon a_i)$.
Work in
$
  abs(t)<=1, quad 1/2<=abs(R)<=2, quad abs(u)<=n^(-5).
                                                                quad (2)
$
Thus $abs(D_i-P_(i)(t))<=C n^(-5)$, with no
*relative* lower bound required at a zero.

At the center of the site ball the roots
of $P_a$ are $1/4,-4$. Shrink the fixed ball
so that for every $a$ in it one simple zero
$alpha(a)$ has distance less than $1/100$
from $1/4$, and the other simple zero lies
within $1/2$ of $-4$. The second is
$-1/overline(alpha(a))$ by the formula for
$P_a$ with real $a$. We also use the nonzero
real rank two of $a mapsto alpha(a)$ there.
This follows by implicit differentiation,
since the real and imaginary parts of
$phi(1/4)$ are independent. Shrink once
more for this rank assertion if necessary.

Put $alpha_i=alpha(a_i)$. We assume
$
       abs(alpha_i-alpha_j)>=20r quad (2<=i<j<=n).            quad (3)
$
There is also a distribution test on the
$a_i$, given next.

#pagebreak()
= The distribution test

Choose the fixed integers
$
 J=ceil(100(A+M+100)), quad L=J, \
 d=2 binom(2L+5,3), quad m=ceil(100(J+5)d).
$
Large constants here simplify the estimates.
For $P_(a)(t)!=0$ form the real row $f(a,t)$ of
length $d$ consisting of real and imaginary
parts of
$
              a^beta P_(a)(t)^(-L-3/2), quad abs(beta)<=2 L+2.
                                                               quad (4)
$
The multi-index has three entries. Either
choice of root works, with one common sign
per row. We use the following condition for
a fixed constant $B>=1$. Each list below has
size at most $n/ell^9$.
$
 &{i:abs(alpha_i-w)<=ell^(-B)}
                       &&(w in CC), \
 &{i:abs(f(a_i,1) dot x)<=ell^(-B)}
                       &&(x in RR^d, norm(x)=1).              quad (5)
$
This test involves neither the charges nor a
root on the curve. We verify later that it
holds for appropriate $B$ on ordinary samples
from the site ball with probability tending to
one. No equidistribution at the scale $r$ is
required in (5).

For the estimates all constants can depend on
$A,B,M$ and the choice of site ball. They are
uniform in $n$ and in the data satisfying
the hypotheses. We use sufficiently large
$n$. Bounds written $ell^C$ and $n^C$ allow a
fixed constant factor and changing exponents.

#pagebreak()
= Stops in the angular chart

Use Brownian motion in a smooth conformal metric
on a Riemann surface with holomorphic $z,v_l$
as above. Start at a fixed point in (2) with
$
           abs(t)<=1/2, quad min_i abs(t-alpha_i)>=4r .
$
Stop at an almost surely finite stopping time
at or before the first hit of the circle
$abs(t)=1$. Require (2) and
$
                  norm(H)<=exp(-n^(A+2))                    quad (6)
$
throughout the motion including the stop.
A packet requires
each $v_l$ to be in a prescribed open
half-plane through zero at the endpoint.

*Theorem.* Under (3), (5) there is a list of
at most
$
                          exp(C n/ell^2)
$
packets such that the probability of stopping
outside the list is at most $n^(-M)$.
The list may use the launch point. It works
for all such rules, with the probability
bound for each rule.

Moreover put $k=ceil(n/ell^4)$. The probability
of approaching at least $k$ distinct $alpha_i$
to distance $r$ up to the stop is at most
$n^(-M)$. These assertions are uniform for
sufficiently large $n$.

The region has several boundaries. In
particular the rule may stop when $abs(R)$
reaches an edge of its range, or $abs(u)$
reaches its upper bound. No estimate on
the mass of these boundary parts is needed.

#pagebreak()
= Comparing signs and testing the field

Use planar Brownian motion in $t$ up to exit
from the unit disk as a comparison process.
Compare certain records of the actual motion, including
its winding signs, with those of this process
using a bounded density ratio up to negligible
errors.

On a completed planar path, condition on
everything outside trials around the individual
zeros. Keep the entrance and exit points,
omitting durations. At each distinct zero tried
we have an independent random sign with both
probabilities bounded below. There is no
conditioning here on the field remaining small.

After trying many labels, enough new visits
force a substantial angular displacement
by (5). Test on intermediate circles during
that displacement. We have two possible cases.

+ Many tried labels have charges of comparable
  size. At a test hit the transverse position
  and one extra scalar give six real parameters.
  The field gives eight real conditions. We
  estimate the probability on a mesh by Fourier
  inversion. The columns in (4) and an estimate
  for short lattice vectors handle all the
  mesh points simultaneously.
+ Some tried charges have widely separated
  magnitudes. Use the potential as well as the
  field. The comparison in this case uses the
  nested count of the #pw, with a modification
  to its sampling of a projection.

A separate recording of the motion suffices
when few labels are tried. We give all three
arguments since the probabilities of the
different cases are unrestricted.

#pagebreak()
= Comparison with exact turns

Continue a root $rho=sqrt(2 R)$ along the path
from one initial choice. Set
$
                 y_i=frac(norm(c_i) v_i,rho sqrt(epsilon)),
                      quad y_i^2=D_i.
$
On $abs(t)<=1$, factor
$
            P_(i)(t)=(t-alpha_i) F_(i)(t)
$
with both $F_i$ and $1/F_i$ bounded holomorphic
on a fixed enlargement. There is a holomorphic
root of $F_i$ there, which we fix. The actual
holomorphic function
$
             xi_i=D_i/F_(i)(t)
$
satisfies
$
               abs(xi_i-(t-alpha_i))<=C n^(-5)=:eta           quad (7)
$
by (1), (2). Its continuous square root is
$y_i/sqrt(F_(i)(t))$. Off the disk of radius $r$
we can identify this choice with a unique
root of $t-alpha_i$ by the root near one of
$xi_i/(t-alpha_i)$. The identification persists
along any path outside the disk.

Start the comparison planar path at the launch
$t$ with the identified roots of $P_i$.
Stop at the first disk of radius $r$ entered
or at the unit circle. At a disk use a trial
from radius $r$ to radius $2r$ around its center,
followed by motion in the annulus from $r$
to $4r$, starting at radius $2r$ and ending
on first reaching either edge. On a return to
$r$ use another trial. On reaching $4r$ resume
the search for a disk. All the radius $4r$
disks are disjoint.

#pagebreak()
= Changing the Brownian coordinate

On the surface use the same rule with these
changes inside a trial at $alpha_i$.

+ Start at the first entry in the $t$ coordinate
  as before. Use $xi_i$ up to modulus $2r$.
+ Return to the $t$ coordinate, now at distance
  $2r+O(eta)$ from the center. Use the same
  annulus rule from that point.

These changes are made only up to the actual
stop. In each coordinate the motion runs on
a planar Brownian path up to change of clock
and stopping. This follows by the continuous
martingale time change applied to the equal
variations and zero cross variation of the
two real coordinates. A constant coordinate
uses zero planar time. The stopped planar path
can be extended by independent Brownian motion
to the prescribed planar stopping set.

During the trial the actual $t$ stays within
$2r+eta$ of $alpha_i$, so no other disk is
entered. Root identification for the trial
label is used at the start and end only.

First keep a *virtual* lifted trial endpoint,
taking $xi_i$ and its root on reaching $2r$,
instead of $t-alpha_i$ and its model root.
Then keep the ordinary endpoint at the exit
of the annulus in $t$, including its lifted
model root identified by (7). For the
comparison motion retain these same data
using the model throughout.

The law of this record on survival to the
annulus exit is dominated, conditionally
on the past at entry, by the free comparison
law times
$
                           exp(C eta/r).                     quad (8)
$
Here survival means reaching the indicated
place by the stop. We use an unnormalized
law on that event.

#pagebreak()
= Returning through the annulus

First compare the lifted trial endpoints.
In normalized square root coordinates the
two starting points differ by $O(eta/r)$
at radius $1/sqrt(2)+O(eta/r)$ in the unit
disk. The planar exit laws on the root disk
are Poisson laws. A planar Brownian path
avoids the center almost surely and its lift
runs on the root disk up to change of clock.
By Harnack on a compact subdisk the actual
projected law extended to this exit is at
most $exp(C eta/r)$ times the comparison law.

Given the full history to the actual trial
end, the starting position in the annulus
in $t$ differs by at most $eta$ from that
given by the virtual endpoint. The lifts
correspond by (7). In the square root of
the translated coordinate the annulus has
radii one and two after scaling. The two
starting lifts are within $C eta/r$ of one
another on a fixed compact subset. Again
the boundary laws have ratio bounded by
$exp(C eta/r)$ by interior Harnack, here
applied to the harmonic measures of arbitrary
boundary sets. One may use a fixed disk about
one starting point inside the annulus and
the usual disk Poisson bounds.

Restricting to survival in these two steps
only decreases the laws. Integrating the
second bound over the first gives (8).
Other labels have trivial model continuation
around this disk, since their zeros lie
outside. Thus the ordinary endpoint data
recover all identified signs on return to
the entry or search rule.

#pagebreak()
= Laws of the records

Keep each search path in $t$ from launch or
annulus exit to the next trial, without its
surface clock. A search may also end at a
test circle disjoint from the radius $4r$
disks, chosen from past records. Search laws
on survival are dominated by ordinary planar
laws by the time change.

Iterate (8) and these comparisons up to
$n^2$ trials. Any event in the records that
requires survival to its test has probability
at most its free probability times
$
                    exp(C n^2 eta/r)<=2 .                    quad (9)
$
Indeed at each completed piece, even given
the full surface past, the comparison kernel
depends only on the retained data. Apply
the kernel bounds successively, also with
absorption at a test or at the trial limit.

In the free law the probability of $n^2$
trials is at most $n exp(-c n/ell)$. Some
label would have at least $n$ trials. After
reaching $2r$ the chance of leaving the unit
disk before returning to $r$ about that label
is at least $frac(log 2,log(2/r))$, by continuing
to distance two. Use the strong Markov
property and the union bound. By (9) this
also controls paths completing that many
trials and annuli on the surface up to a
factor two.

We explain the independence used with (9)
when selecting the test, on page fifteen.

#pagebreak()
= Few trials

On the surface $t$ itself follows a stopped
planar path. For fewer than $k$ distinct
disks visited, use the recording on pages twenty-eight
and twenty-nine of the #pw with the following sizes.
Subdivide a fixed square covering the disk into
quarters, down to a side between $r/10$ and
$r/5$. Assign each $alpha_i$ to one child at each
division. Call a square occupied if it has an
assigned point. Call it visited if the planar
path meets its concentric enlargement by a
factor ten.

Outside probability $o(n^(-M))$ we can
bound the number of visited occupied
squares, when there are fewer than $k$ distinct
disks visited, by
$
                            C k ell^2 .                       quad (10)
$
For clarity fix a side length $a$. At a new
visit to such a square start an attempt,
ending at distance $100a$ from its center.
Only boundedly many squares of the same size
can be visited during an attempt. Count an
initial visit too. Only start the next attempt
at a previously unvisited square. The chance
of reaching distance $r$ from one selected
assigned point in an attempt is at least
$c/ell$, using the circle of radius $50a$
about that point and the annulus formula.
If already within distance $r$ count success
immediately. The selected points are distinct.

In the continued plane, out of $ceil(C k ell)$
attempts the chance of fewer than $k+1$
successes is at most $exp(-c' k)$ for large
$C$. Use conditional exponential moments,
filling a missing attempt by a fresh Bernoulli
trial of probability $c/ell$. At most one
attempt is unfinished at the stop. Taking the
union over the $O(ell)$ scales proves (10).

#pagebreak()
= Recording the signs

Subdivide only visited occupied squares. The
resulting ordered tree and the child slots
requiring further division cost
$exp(O(k ell^2))$ choices by (10). A final
visited square at smallest size contains at
most one assigned point by (3). Allow arbitrary
root sectors of width $pi/8$ there.

For each unvisited occupied leaf with center
$w$, the path remains at least five side
lengths away. For every assigned $alpha_i$,
$
              t-alpha_i=(t-w)lr((1+frac(w-alpha_i,t-w))).
$
The last factor has a distinguished root
near one. One parity bit for $t-w$ determines
all these lifted roots at the end from the
launch and final angular points. The $F_i$
have fixed analytic roots. Use the grid of
mesh $r^2$ for the endpoint $t$. For each
unvisited leaf the distances to its points
and to $w$ are at least $c r$, so this
determines the endpoint directions within
$1/50$ radians given the choice of parity.
One can take a fixed reference root at
each relevant grid point for $t-w$ and
continue it over the small cell.

By (7) on these leaves the final actual $y_i$
agree to small relative error with the planar
choices. Include a constant-size grid for
the phase of the common $rho$. These choices
give one open half-plane per root, with
$v_1=1$. This list works for every stop.

It remains to estimate the event of $k$
distinct visits. We now use only the records
of pages eight to ten and necessary tests
for survival.

#pagebreak()
= Test circles

Make a selection at the end of the trial and
annulus of the $floor(k/2)$th *distinct* label,
if reached. Write $w$ for its center. Put
$
                       delta=ell^(-B)/10.
$
Choose a fixed number $b$ of concentric test
circles about $w$, with increasing radii
in $[delta,2delta]$, mutual gaps at least
$delta/(3b)$ and distances at least $8r$
from every $alpha_i$. This can be done
deterministically given $w$, since the total
excluded length is at most $16n r=o(delta)$.
We will take $b$ sufficiently large but fixed.

A path reaching $k$ distinct disks must
complete the selection and cross all the
test circles afterwards. No trial or annulus
at a center can meet another center's disk,
and by (5) there are fewer than $k/3$ labels
within $4delta$ of $w$. At selection the path
has distance at most $4r$ from $w$. Use first
hits after selection. They occur on searches,
and are seen in the records on page ten.

In the free law each of these hits occurs
before leaving the unit disk. Given the
selection history, and then successively
given the path to the preceding hit, the
conditional density against normalized
length on each circle is at most $C(b)$.
Indeed apply the disk Poisson kernel with
starting radius ratio at most $1-1/(6b)$.

Discard from the selection any labels with
$abs(alpha_i-w)<=4delta$. There remain at
least $k/3$ distinct tried labels.

#pagebreak()
= Necessary conditions on a test circle

Write $y_i=sigma_i sqrt(D_i)$ with the root
determined by a fixed choice at $P_(i)(t)$
and the small relative correction (7). By
the records these are precisely the signs
$sigma_i in {1,-1}$ of the planar model.
We have $abs(D_i)>=c r$ for every label by
page thirteen, and $abs(D_i)>=c delta$ for
each label retained in the selection.

Put
$
     a_0=sum_(l=1)^n q_l/v_l^3, quad
     Y=sum_(l=1)^n q_l b_l/v_l^3, quad
     U=sum_(l=1)^n q_l/v_l .
$
Then $H=(a_0 z-s Y,z times Y)$. As $e dot z=2R$,
a largest coordinate of $z$ has modulus at
least $c$. Matching $Y$ there and using (6)
gives a complex scalar $lambda$ with
$
        abs(a_0-lambda s)+norm(Y-lambda z)
                   <= C exp(-n^(A+2)), quad abs(lambda)<=n^14 .
                                                               quad (11)
$
For the size use $abs(v_i)>=c sqrt(epsilon r)$.

There is also a common potential
$cal(B)=s U^2$. By (11) of the #po,
$
     dif cal(B)=2U (H_1-2z times H_2) dot dif z,
                     quad H=(H_1,H_2).                     quad (12)
$
Throughout the motion $abs(U)<=n^C$. Indeed
the $D_i$ have inverse polynomial lower bounds
except possibly at one label, by (3), (7).
There $norm(z-s b_i)>=c$ by $e dot b_i=O(epsilon)$,
so (6) controls $abs(q_i/v_i^3)$ as well.
Thus by the martingale square identity on
the bounded coordinates of $z$, the expected
quadratic variation of $cal(B)$ is at most
$n^C exp(-2n^(A+2))$. By the maximal inequality
except with probability $o(n^(-M))$,
$
     sup abs(cal(B)-cal(B)_0)<=exp(-n^(A+2)/2) .             quad (13)
$
Subscript zero indicates launch.

#pagebreak()
= Independent choices

For the remaining selection on page thirteen
take large constants $D_0,D_1$ fixed in the
separated case below. Either

+ at least $ceil(D_0 ell)$ labels have charge
  magnitudes decreasing by a factor at least
  $n^(D_1)$ at each step in some order, or
+ some dyadic interval $[q,2q]$ with $q>0$
  contains at least $n/ell^7$ magnitudes.

Indeed if greedily taking the largest remaining
magnitude gives too few drops, all are in
$O(ell)$ intervals of ratio $n^(D_1)$.
These meet $O(ell^2)$ dyadic intervals in
total. Make choices based only on the labels.

Work in the free comparison law. We will choose
one of the test hits using only its angular
point, those of preceding hits and the
selection. To see the conditional sign law
reveal the path outside the trials, including
all their planar entrance and exit points but
omitting durations. This decides the circle.
Use the disintegration on page twenty-five
of the #pw. The strong Markov property factors
the trial transitions and the decisions on
which labels to try require only these exterior
data. The trial parities are independent
conditional on the revealed data. Both
probabilities are at least $c>0$ by the
disk Poisson kernel in square root coordinates
at relative radius $1/sqrt(2)$.

Here parity uses any reference paths in the
trial disk between the given points avoiding
its center. Other labels have no parity
ambiguity from that trial. Combining repeated
trials before the test still gives independent
signs with both probabilities at least $c$
at the selected labels. The exterior data
in this free law may include the whole planar
annulus paths even though (9) only requires
their lifted endpoints.

#pagebreak()
= Blocks in one dyadic interval

In the dyadic case extract
$ceil(n^(1/2))$ disjoint blocks of $m$ rows
from that interval such that within each block

+ all $alpha_i$ have mutual distance at least
  $ell^(-B)$,
+ all $d$ by $d$ minors of the rows (4) at
  $t=1$ have absolute value at least
  $ell^(-C)$.

To choose the next row in a block, avoid
the forbidden disks about earlier points,
and for each subset of at most $d-1$
earlier rows in it, take a real unit normal
to those rows. Avoid the slab in (5) for
that normal. The number of tests at any
stage is fixed, so (5) allows the choice,
also excluding all used rows. Distances
to earlier spans give the determinant bound
by Gram-Schmidt.

We allow row factors
$
                 gamma_i in RR, quad 1/2<=abs(gamma_i)<=4
$
throughout a block. They can depend on the
data and the selection, but are fixed before
seeing the test hits. Write $W(t)$ for the
$m$ by $d$ real matrix of rows $gamma_i f(a_i,t)$
and $p_I$ for its maximal minors, $I$ indexing
$d$ rows. When a root changes sign the
coordinate in $RR^m$ in that row is reflected.
All lattice estimates will be invariant
under these coordinate reflections.

We prove a simultaneous frequency estimate
for one such block. Its constants can be
very poor in the fixed number of rows.

#pagebreak()
= Independence of the minors

On a test circle write $t=w+r_0 z'$ with
$abs(z')=1$ and $delta<=r_0<=2delta$.
For each fixed short open arc in $z'$ with
analytic root choices we have
$
             sup_t abs(sum_I b_I p_(I)(t))>=ell^(-C)
                 quad "if" quad sum_I b_I^2=1 .             quad (14)
$
The bound can depend on the arc. Continue
the real and imaginary parts of (4) as
analytic germs of $t$. An invertible complex
column operation gives two sets of columns
of equal size. In each row the first set has
the monomials times $P_i^(-L-3/2)$. The second
uses the same monomials with the power of
$
             overline(P_(i)(w+r_0^2/overline(t-w))) .
$
Use the conjugate choice on the circle. The
original roots are all exterior to the test
circle, distinct by page sixteen. The reflected
ones are distinct and interior.

In the Laplace expansion of a minor along
the two sets, some split into equal halves
has both monomial determinants nonzero.
Otherwise the same minor at $t=1$ would be
zero, by the corresponding column operation
on the numerical real and imaginary parts.
This split gives a nonzero term.

Looping around one original root of a row
changes the sign of only its first power.
Looping around a reflected root does the
same for the second. These are based loops
avoiding all other singularities. Each term
in the expansion across *all* maximal minors
therefore has its own sign character, indexed
by the two row sets of the split. Averaging
against these characters shows the minors
are linearly independent on the arc.

#pagebreak()
= Uniform sublevel estimates

Replace the lower bounds on gaps, determinants
and $delta$ by $tau>0$, keeping $delta<=1/100$,
$abs(w-1/4)<=1/100$,
$abs(alpha_i-w)>=4delta$, and all other
fixed bounds. Take a fixed closed subarc
of positive length. The minimum of the
supremum in (14) over these data and unit
$b_I$ vectors is positive by compactness
and independence. It is semialgebraic in
$tau$ by quantifier elimination. Indeed on
short arcs choose roots by proximity to the
midpoint roots, allowing either sign. This
works uniformly since the original and
reflected zeros in $z'$ have moduli at least
two and at most $1/2$, respectively. Empty
families may use one. The one-variable
semialgebraic growth bound gives a lower
bound $c tau^C$, proving (14).

We need one more uniform estimate. Parametrize
a short arc in $z'$ rationally by a real
interval. On a fixed enlarged interval free
of the poles and branch points in the complex
parameter plane use the analytic choices just
made. For any polynomial of fixed bounded
degree in the $p_I$, with arbitrary constant
coefficients, let $f$ denote the resulting
function. On each smaller interval $I'$ in
the enlarged interval we have
$
      abs({x in I': abs(f(x))<s sup_(I') abs(f)})
                              <=C s^theta abs(I')           quad (15)
$
for $0<s<1$, with fixed $theta>0$. Here the
enlarged interval is taken so short that its
complex disk with ten times its radius is
free of all singularities. Absolute value of a
real set denotes length.

Indeed a nonconstant $f$ has bounded valence
there. The elements of its formula have bounded
algebraic degree and only a fixed number of
arithmetic operations and roots are used.
One can multiply a level equation over all
conjugates in the function field and clear
denominators. For a nonzero element this gives
a nonzero polynomial of bounded degree.

#pagebreak()
= Details for (15)

For the degree bound one may take the field
generated by the roots of the original and
reflected rational functions. There are at
most $2m$ roots to adjoin. Alternatively the
irreducible curve for the chosen branch lies
in their graph equations of bounded total
degree, and Bézout gives the level count on
it. This bounds the valence with multiplicity.

Here is a short derivation of (15) from
that bound, say $D$. Rescale $I'$ to
$[-1,1]$. The function extends to the disk
of radius five. Normalize its maximum on
the unit disk to be one. Jensen's formula
for $f-a$ on radii one and four, averaged
over $abs(a)=1$, gives
$
           "mean"_(abs(z)=4) log^+ abs(f(z))<= D log 4 .
$
Indeed the difference of the two circle
averages for $log abs(f-a)$ is the integral
of its zero count against $dif r/r$.
Poisson comparison now bounds $abs(f)$
on the disk of radius three by $exp(C D)$.

On radius $5/2$ remove the at most $D$
interior zeros by Blaschke factors. The
remaining log modulus is harmonic, bounded
above by $C D$ after increasing $C$, and
nonnegative somewhere on the unit disk.
Harnack gives a lower bound $-C' D$ throughout
the unit disk. Each removed factor has modulus
at least a constant times distance to its zero
on this smaller disk. Thus the sublevel in
(15) is covered by at most $D$ intervals of
length $C(D) s^(1/D)$ there. Constants and
the identically zero function satisfy (15)
directly. This proves the assertion.

#pagebreak()
= The lattice estimate

On one block let $P$ be the column space
of $W$ when its rank is $d$. For all but
$O(n^(-c))$ of the test circle in normalized
length we have simultaneously
$
   &"least singular value of " W >= n^(-1), \
   &dist(l,P)>=n^(-1/8)
           quad (l in ZZ^m, 0<norm(l)<= n^(J+1)).           quad (16)
$
Constants may use all fixed parameters.
The first bound follows from (14), (15) on
any one maximal minor and the $ell^C$ upper
bounds on entries. Cover the circle by finitely many
fixed short arcs. The bounds are invariant
under changing the root choices.

For the second bound use the quantitative
nondivergence theorem of #km. We specify
the form used here. Take an interval $I$ and
enlarge about its center by factor $3^m$.
For a continuous matrix map $T$ into the
invertible real matrices of size $m$ on this
enlargement, require for each nonzero primitive
subgroup of $ZZ^m$, with basis wedge $g$ of
order $j$, that the function
$
                   norm((wedge^j T)g)_infinity
$
satisfy (15) on the enlargement and have
supremum at least $1/m$ on $I$. The norm
here takes the maximum absolute wedge
coordinate. A primitive subgroup is the
intersection of its real span with $ZZ^m$.
Then except on length at most
$C' s^theta abs(I)$ in $I$, every nonzero
integer vector has image of norm at least
$s$, for $0<s<1/m$. One can take Euclidean
length in this conclusion.

#pagebreak()
= The expanding directions

Use arcs so short that the proof of (15)
works also after the required enlargement
in their rational parameter. The number
of these arcs may depend on $m$. Write
$w$ for the column wedge of $W$ with
coordinates $p_I$ and $N=norm(w)^2$.
At full rank let $Pi$ be orthogonal projection
onto $P$ and set
$
 T=n^(1/16) (N I_m-N Pi)
      +n^(-J-2) N Pi+n^(-J-3) I_m ,                         quad (17)
$
where $I_m$ is the identity. The entries of
$N Pi$ are quadratic in the $p_I$. Indeed its
bilinear form on $x,y$ is the inner product
of their contractions into $w$, as seen by
using an orthonormal basis adapted to $P$.
Use this formula even at rank loss where
it vanishes. Thus $T$ is continuous positive
definite and all wedge coordinates in the
estimate on page twenty satisfy (15).
The maximum of their absolute values has
the same property by taking one attaining
the largest supremum.

Take such a $g$ and first normalize to a
unit simple wedge $g_0$. Write $E$ for
its $j$-plane. If $j<=m-d$, the function
$
                         norm(g_0 wedge w)
$
has supremum at least $ell^(-C)$ on $I$.
Indeed choose a largest coordinate of $g_0$,
of modulus at least $c(m)$, then $d$ disjoint
indices for a minor of $W$. In the resulting
coordinate of the wedge, that minor has
the large coefficient up to sign. Use (14)
after normalizing the coefficient vector.

#pagebreak()
= All the exterior powers

At a point attaining this lower bound,
$N>=ell^(-C)$ and the volume of the projection
of the unit wedge onto $P^perp$ is at least
$ell^(-C)$. Indeed its product with $norm(w)$
is $norm(g_0 wedge w)$. Thus the image of the
unit wedge under $T$ has norm at least
$n^(j/16) ell^(-C)$, since $T$ expands by at
least $n^(1/16) N$ on $P^perp$.

For $j>m-d$ use instead a unit wedge $g'$ of
$E^perp$, of order $m-j<d$, with scalar one for
order zero. Contract $g'$ into $w$. A largest
coordinate of $g'$ now uses indices *inside*
a set of $d$ indices. In the contraction on
the remaining indices the corresponding
minor of $W$ has that coefficient up to sign.
Thus again by (14) at some point $N>=ell^(-C)$
and the volume of projection of $g'$ onto
$P$ is at least $ell^(-C)$. This volume
equals the norm of the component of $g_0$
using all $m-d$ orthogonal directions and
$j-(m-d)$ directions from $P$, by complements
in an adapted orthonormal basis.

Hence the norm of the transformed wedge is
at least
$
           n^((m-d)/16-(J+2)d) ell^(-C).
$
This tends to infinity by the choice of $m$.
As the original integer wedge has norm at
least one, both calculations verify the
required lower bound even with the maximum
coordinate norm for large $n$.

#pagebreak()
= Consequence for a block

Apply page twenty with $s=n^(-1/32)$.
If $l$ violated the distance estimate of
(16) at full rank, (17) and $N<=ell^C$ would give
$
           norm(T l)<=ell^C (n^(-1/16)+n^(-1))<n^(-1/32)
$
for large $n$. This proves (16), since on
the fixed short arcs the rational parameter
and arc length have comparable measures.

In the comparable magnitude case on page
fifteen, select the blocks on page sixteen.
Set
$
                 gamma_i=frac(q_i norm(c_i),q).
$
For large $n$ these factors satisfy the
requirements there. By (16) and the bounded
conditional densities on page thirteen the
expected fraction of bad blocks at each test
is at most $C(b) n^(-c)$, even given the
motion to the preceding hit. The exponent
$c>0$ can be fixed independently of $b$,
since the lattice estimate allows any radius
in the specified interval.

Use the first circle with at least half
the blocks good. By Markov's inequality the
chance of never finding such a circle after
selection is at most $(2 C(b)n^(-c))^b$.
Fix $b$ large enough to make this $o(n^(-M))$.

Freeze this hit and the exterior trial data.
Condition further on all signs there except
in the good blocks. We retain independent
signs in those blocks by page fifteen. We
will compare at fixed $rho,h,lambda$ and
use one mesh for all three. We make no
independence assumption on their actual
values.

#pagebreak()
= The normalized columns

Transform (11) on $CC times CC^3$ by
$
      L_(0)(x,Y)=(x,(Y-x p)/epsilon),
   quad "then multiply by" quad frac(rho^3 epsilon^(3/2),q).
$
Write
$
       A_i=lr((norm(c_i)^2,frac(c_i-norm(c_i)^2 p,epsilon))),
       quad M_i=gamma_i D_i^(-3/2) A_i
$
using the local root of $D_i$ on page
fourteen, and the formula for $gamma_i$
on every label if needed. These are columns
of four complex or eight real entries.
The transformed equation is
$
 norm(sum_(i in I) sigma_i M_i+Psi)<=C n^(-J),                quad (18)
$
where $I$ consists of the good blocks and
$
 Psi=sum_(i>=2, i in.not I) sigma_i M_i
 +frac(rho^3 epsilon^(3/2),q)
               L_(0)((1,0)-lambda(s,z)).
$
This follows from (1) and $v_i=rho sqrt(epsilon)
y_i/norm(c_i)$. The error is allowed in (18)
since $1/q<=2exp(n^A)$. With the chosen
arc conventions the signs in (18) are the
planar choices from the lifted records.
We will enlarge the set of parameter values
by dropping any further continuation tests.

On each good block $norm(M_i)<=ell^C$ by
page fourteen. Indeed
$
 A_i=(norm(c_i)^2,
         a_i-2(p dot a_i)p-epsilon norm(a_i)^2 p).
$
The remaining columns can be exponentially
large. We do not quantize them separately.

#pagebreak()
= Frequencies for the free signs

In one good block take any real vector
$xi in RR^8$. Regard $M_i$ as real columns.
The vector of $m$ numbers $xi dot M_i$ has
the form
$
        W b+O(n^(-4(L+1)) norm(xi)),
                   quad c norm(xi)<=norm(b)<=C norm(xi).    quad (19)
$
Indeed expand $D_i^(-3/2)$ in powers of
$(D_i-P_i)/P_i$ through order $L$. This
ratio is $O(n^(-5) ell^C)$, with
$abs(P_i)^(-3/2)<=ell^C$. On the common power
$P_i^(-L-3/2)$ the remaining polynomial in
$a_i$ has degree at most $2L+2$ after including
$A_i$, since $D_i-P_i$ has degree at most
two. The real pairing is a real part of a
complex linear combination. Thus the real
coefficients of this polynomial in the basis
(4) supply $b$.

For the lower bound let $epsilon,u,v$ go
to zero. At the limit, up to realification,
the map takes four complex coefficients to
the polynomial
$
       P_(a)(t)^L lr((zeta_0+zeta dot (a-2(p dot a)p))) .
$
It is injective since the reflection is
invertible. Compactness of $abs(t)<=1$ gives
a uniform positive lower bound before the
small perturbation. This proves (19).

For $n^2<=norm(xi)<=n^J$, (16) and (19)
imply
$
     dist((xi dot M_i)_(i " in block"), ZZ^m)
                                      >= n^(-1/8)/2 .       quad (20)
$
Indeed a closer lattice point would have
norm at most $n^(J+1)$ and be nonzero by
the first inequality of (16).

#pagebreak()
= Small balls

Write $S=sum_(i in I) sigma_i M_i$ in eight
real coordinates and keep the parameters
fixed for now. For each fixed constant $C_2$
we have
$
    sup_y pr[norm(S-y)<=C_2 n^(-J)]
                                  <= C n^(-8(J-2)).         quad (21)
$
For the characteristic function with phase
$pi xi dot S$, the modulus of each factor
is at most
$
            exp(-c dist(xi dot M_i,ZZ)^2),
$
by the two lower bounds on the sign
probabilities. Thus on the frequency range
of (20) the product is at most
$exp(-c n^(1/4))$, since there are at least
$n^(1/2)/2$ good blocks.

For the small ball bound take a smooth
nonnegative integrable function dominating
one on the ball of radius $C_2$ and with
bounded Fourier transform supported in the
unit ball in this frequency convention.
One can square the modulus of a function
with smooth compactly supported Fourier
transform and nonzero value at zero, then
rescale. Apply the function to $n^(J)(S-y)$
and take expectations by Fourier inversion.
The bound is $C n^(-8J)$ times the integral
of the modulus of the characteristic function
over the ball of radius $n^J$. The lower
frequencies up to radius $n^2$ contribute
at most $C n^16$ to that integral. This
proves (21).

All these bounds hold uniformly in the
values of the three parameters on page
fourteen. We must still account for choosing
them after observing the signs.

#pagebreak()
= The mesh with a large fixed part

Fix $t$ as above. The variables $rho,h,lambda$
are six real parameters, bounded in norm by
$C n^14$. Use the ranges specified earlier,
so $R=rho^2/2$ and $abs(h)<=C n^(-10)$.
The columns in $I$ are Lipschitz with
constant at most $n^7$ in each of a bounded
number of small parameter boxes in $rho,h$.
This follows from (1), (2) on the circle.
For this estimate one may enlarge each box
in $h$ to radius $n^(-8)$ about zero
and take fixed small boxes
in $rho$ away from zero. There
$abs(D_i)>=c r$ on all rows and at least
$c delta$ on the good blocks, as the change
from $P_i$ is $O(n^(-3))$.

On each such box $Psi$ has a polynomial
approximation with error at most $n^(-J)$
and degree at most $n^(A+1)$ in the six real
parameters. Indeed the enlarged holomorphic
boxes in $rho,h$ give a bound $exp(C n^A)$.
Use Taylor approximation on concentric
smaller boxes to degree $ceil(C' n^A)$
and keep the affine dependence on $lambda$.
A fixed number of boxes suffices since the
allowable $h$ are much smaller than $n^(-8)$.

For (18) it suffices to take approximated
values of $Psi$ in the cube of radius $n^2$,
since the columns in $I$ cost $ell^C$. Quantize
these eight approximated entries and the six
parameters to mesh $n^(-J-12)$. The number
of joint cell records is at most
$
                         n^(6(J+A+30))                      quad (22)
$
for large $n$. Indeed use the sign-condition
bound of #bpr in six variables on the
coordinate threshold polynomials.

#pagebreak()
= Using six variables

We spell out the coarse uniform bound in
(22) to track the simultaneous growth of
both degree and number of tests. There are
at most $n^(J+28)$ tests of degree at most
$n^(A+1)$. In six variables $s_0$ tests of
degree $D$ cost $O((1+s_0 D)^6)$ sign patterns.

For a direct verification choose one witness
per pattern and perturb each polynomial up
and down by a tiny constant so the two strict
signs at each witness encode the original
sign. Form the product of all perturbed
polynomials and a sphere factor bounding a
ball containing all witnesses. Different
records lie in different components of the
nonzero set in the ball. Each such component
with a witness has an interior extremum in
absolute value, also after adding a sufficiently
small generic linear function to the product.
Indeed the original product vanishes on that
component's boundary. Choose the perturbation
so that the real critical points are regular,
using Sard's theorem for the gradient. These
points are isolated also over the complex
numbers. Bézout gives the stated bound.

Choose one allowed parameter point per occupied
joint cell, before sampling the free signs.
At any point of that cell the left side of
(18) changes by $O(n^(-J))$ from the sample
value, by page twenty-seven including the
Lipschitz estimate for at most $n$ columns.
Thus the probability of (18) anywhere is at
most
$
                C n^(6(J+A+30)-8(J-2))=o(n^(-M))
$
by (21). This finishes the dyadic case up
to the stated errors.

#pagebreak()
= A modification of the nested count

We next prepare for the separated case. We
give the details of one change to the #pw,
since the number of trial bits in the exponent
of its scale condition would be expensive here.

Use the open complex unit bidisk $B_1$ with
concentric $B_a$ and maximum norms. In the
nested count on page ten there take polynomial
pairs $P$ of degree at most $D>=2$, without
poles. Require regular finite zero sets in
the closed bidisk, with nonconstant entries.
For $a>0$ take components of
$
                 U(P,a)={x in B_1:norm(P(x))<a}.
$
Give a forest of depth at most $k_0+1$ and
at most $2^(k_0+1)$ vertices such components
meeting $B_(1/8)$. The roots are distinct
components for common data. Each sibling
group uses common new data, with distinct
components inside the parent. Require at
each descent
$
      a'+norm(P'-P)<a/H_0^6 quad "throughout" B_1 .        quad (23)
$
Then the total number of vertices is bounded
by $(k_0+D)^C$ with an absolute exponent,
provided
$
                       H_0>=(k_0+D)^(C_3)                   quad (24)
$
for an absolute $C_3$ sufficiently large.

The argument uses an average over projections.
A bad projection at a vertex causes a restart
of a count there. We estimate the total cost
of the restarts and absorb it, instead of
asking that one projection work everywhere.

#pagebreak()
= Sampling lines

Here are the inputs from pages five to ten
of the #pw. The degree bounds, component
length bounds, zero counts and projection
estimates there apply without the axes
removed. Indeed the axes in those proofs were
removed because of poles, and approaching
them was excluded on all bounded sublevels.
Here relative compactness inside $B_1$ only
uses the outer boundary. The arcs obtained
by holding one coordinate of $P$ constant
use nonconstant entries, and finite regular
zeros give the same Bézout and degree arguments.
On coordinate lines we may have constants,
handled by avoiding their levels and taking
a generic scalar projection.

As there, use the *cores* in a vertex of
threshold $a$, namely the components of
$U(P,a/H_0^4)$ in it meeting $B_(1/8)$.
There are at most $D^C$ per vertex and each
child is in one such core. Sample a common
list of at most $(k_0+D)^C$ coordinate lines.
For every noncompact core, meaning not
relatively compact, some line meets
$
                 B_(1/2) inter {norm(P)<5a/H_0^4}          quad (25)
$
inside the vertex. This uses the projection
lower bound $c D^(-C)$ on area from page
seven there, with independent random samples
and the union bound over at most
$2^(k_0+1) D^C$ cores. Choose the lines also
to avoid being contained in the zero set of
any pair.

Fix these lines. At each vertex choose
$s_0$ between $a/H_0^2$ and $2a/H_0^2$
with the level sets $norm(P)=s_0$ of real
dimension at most one on each line, allowing
the empty set.

#pagebreak()
= Restarting a projection

Let $N_0$ be the number of vertices. Choose
a random complex unit linear form $b$ on
$CC^2$ with invariant distribution. Call a
vertex bad if on one of the sampled lines
$
        abs(b P)<=s_0/H_0 quad "at some" norm(P)=s_0 .
$
By the projective length and piece counts
on pages five and six of the #pw the chance
of this at one vertex is at most
$(k_0+D)^C/H_0$, including the union over
the lines. Choose a common $b$ with at most
$
                   N_1<=N_0 (k_0+D)^C/H_0                  quad (26)
$
bad vertices, enlarging the constant if
needed. Also take $b P$ not identically
zero on any sampled line for any vertex.

On each line retain, at each vertex,
the components of its line sublevel at
$s_0$ in the vertex containing some point
of (25). A retained component at a child
lies in a retained component at the parent,
since it is inside the parent's core and its
witness is in $B_(1/2)$. Retained components
on the line approaching its boundary number
at most $(k_0+D)^C$ over all vertices. As on
page twelve there each gives line area
$c D^(-C)$ inside the vertex at the enlarged
level $5s_0<a$. At a fixed depth vertices
are disjoint, with polynomially many pieces
per vertex.

Bad vertices account for at most $D^C N_1$
retained components on the line. Every
vertex has at most $D^C$ children by the
component bound and common data.

#pagebreak()
= Charging compact pieces

The remaining retained line components are
relatively compact at good vertices. A compact
piece of this kind contains at least one zero
of $b P$, since (25) supplies a smaller value
than any boundary value. Its total number of
zeros with multiplicities is at most $D$.
It passes at most that total to the retained
pieces in its good children by (23), the
good projection bound and Rouché. All
children use the same $P'$. For this counting
use maximal strings of good compact pieces,
starting anew under any bad or boundary piece.

There are at most $(k_0+D)^C (1+N_1)$ such
starting pieces including those at the roots,
by the preceding counts. The descendants
within a string, including all forks, cost
at most $D$ pieces per generation per starting
piece. Summing over the lines, at most
$(k_0+D)^(C)(1+N_1)$ vertices have even one
noncompact core, by the sampling property.

For a vertex with only relatively compact
cores and with children, each core passes at
most its zero count for $P$ to all child
components in it. Use (23) and invariance
of degree on the core. These children are
themselves relatively compact components
and carry at least one zero each. From there
the same argument on the outer components
bounds all subsequent generations by the
original count, at most $D^2$. Starting from
the roots or children of vertices with
noncompact cores gives
$
                N_0<=(k_0+D)^C (1+N_1).
$
Combining with (26) and enlarging $C_3$ in
(24) proves the assertion.

#pagebreak()
= Returning to the potential

In the separated case on page fifteen use the
*first* test circle. Freeze the hit, exterior
trial data and all signs there except for
the $k_0=ceil(D_0 ell)$ selected labels. Now
$s=1+2rho^2 t+rho^4 h$ can be arbitrarily
small. Use $(rho,s)$ as coordinates,
$
 h=(s-1-2rho^2 t)/rho^4, quad
 U=1+sum_(i>=2)
            frac(sigma_i q_i norm(c_i),rho sqrt(epsilon D_i)).
                                                               quad (27)
$
All actual hits have $1<=abs(rho)<=2$
and bounded $s$. Put $tau_0=exp(-n^(A+1))$.
Use the following bands with $s=tau mu$,
where $tau$ is positive.

+ For $abs(s)>=tau_0$ use dyadic bands
  $1<=abs(mu)<=2$, starting at $tau=tau_0$.
  There are $O(n^(A+1))$ bands. Use
  $V=sqrt(mu) U$ with either local root and
  either $v_0$ satisfying $v_0^2=cal(B)_0/tau$.
+ For $abs(s)<tau_0$ take $tau=tau_0$ and
  $V=U$, $v_0=0$.

The necessary test from (11), (13), for
one allowed choice, is
$
   abs(V-v_0)+norm(grad_(rho,mu) V)
                           <=exp(-n^(A+1)/2).                 quad (28)
$
In the first case the value test follows
by $V^2=cal(B)/tau$, using the product of
the two differences and (13). The derivative
tests and remaining value test follow next.

#pagebreak()
= Derivatives through small squares

Write $X_0=sum_l q_l norm(b_l)^2/v_l^3$.
At a test hit $abs(X_0)<=n^C$ by page fourteen.
We have
$
 U=a_0-2z dot Y+s X_0=s(X_0-lambda)+O(norm(H)), \
 dif U=(Y-X_0 z) dot dif z
     =(lambda-X_0) dif s/2 + O(norm(H)) dot dif z ,
$
by the proof of (11). Thus $U$ has the
required small value on the innermost band.
At fixed $s$ its derivative in $rho$ is
$O(norm(H))$ since the derivatives of $z$ in
$(rho,s)$ are bounded. On the innermost band
its derivative in $mu$ is at most $n^C tau_0$.
In the other bands
$
       partial_mu V=frac(U+2s partial_s U,2 sqrt(mu))
                                      =O(norm(H)).
$
This proves (28).

For each band cover the allowed points in
$(rho,mu)$ by small bidisks of radius
$n^(-10)$ about allowed points. Use concentric
halves for coverage, so polynomially many
suffice. The allowed set uses (2) and the
band restrictions only. By the bounded
derivatives in (27), $h$ changes by $O(n^(-10))$,
so on the whole bidisk the lower bounds on
page fourteen on the $D_i$ persist up to a
fixed factor. Take roots by proximity to
the roots of $P_(i)(t)$. A summand from a
selected label in $V$ has modulus between
$c omega_i$ and $ell^C omega_i$ for
$
                  omega_i=abs(q_i) epsilon^(-1/2).
$
Its first derivatives are at most $n^12 omega_i$
on the half bidisk by Cauchy.

#pagebreak()
= Scales for the forest

Use the following order of constants.
A polynomial degree $D=ceil(n^(A+2))$
will suffice. Choose a fixed $P_0$ so large
that $H_0=n^(P_0)$ satisfies (24) for this
$D$ and any $k_0<=n$, and
$
                 H_0>= (n+D)^(C_4)
$
where $C_4$ also dominates the exponent in
the length bound of page five of the #pw.
Use
$
  C_5=100(P_0+10), quad D_1=100(P_0+10).
$
The constant $D_0$ in the number of labels
is chosen last.

Cover the ranges of $rho,mu$ by at most
$n^(4 C_5+C)$ bidisks of radius $n^(-C_5)$,
using their concentric eighths for witnesses.
Use coordinates $X$ rescaling each to
the unit bidisk. Use allowed centers so the
analytic ranges
of page thirty-four are available.
For each list take the Taylor polynomial of
$V$ at the center through degree $D$ in
$X$, denoted by $U_sigma$. The value and
gradient errors on the unit bidisk are at
most $exp(-2 n^(A+1))$ by Cauchy, since
on the double bidisk the bound is $n^C$.

We can make a common additional polynomial
perturbation of degree two with these same
error bounds up to a factor two. Choose it
so each pair $P_sigma=grad_X U_sigma$ has
nonconstant entries and regular finite zeros
in the closed bidisk. First include a generic
quadratic part, then use Sard's theorem for a
common linear perturbation of the potentials,
for the finite list of maps.

#pagebreak()
= Splitting the lists

In a fixed chart and for fixed $v_0$ choose
one witness satisfying (28) in the inner
eighth for each successful list. Put
$
                    omega_i=abs(q_i) epsilon^(-1/2).
$
For lists differing only at labels with
$omega_i<=b$ the gradients of the approximating
potentials differ by at most $b/H_0^10$
throughout the bidisk. Their difference in
value varies by at most $C b/H_0^10$ there.
Indeed the derivative bounds of page
thirty-four acquire the scale $n^(-C_5)$,
there are at most $n$ terms, and all
$omega_i$ are at least $exp(-n^A)$. When the
largest difference is at size $b$, the
difference in values at the center has
modulus at least $c b$ by (27) and the ratio
$n^(D_1)$.

In any group of at least two successful lists
take $b$ to be the largest size where bits
differ, and take one list as representative.
Use the gradient of its polynomial as the
common $P$ with level $a=b/H_0$. All witnesses
are in this sublevel by (28) and the gradient
comparison. At witnesses for opposite bits
of this size, the representative polynomial
has values separated by at least $c' b$.
Indeed subtract the two translations from
the representative at the center, using the
small variation and (28).

The oscillation of the representative on one
component is at most $C D^C a$ by the path
length estimate on page five of the #pw.
This is below $c' b$ by choice of $P_0$.
Each occupied component therefore retains
only one choice of the splitting bit.

#pagebreak()
= Counting the separated choices

Use the occupied components for the whole group
as roots of the forest. At each vertex having
at least two lists repeat with those lists.
The next size $b'$ is at most $b n^(-D_1)$.
The new gradient is within $b/H_0^10$ of
the old one. These bounds give (23), so each
new component lies inside its parent by the
shared witness. Sibling components use the
same new polynomial and threshold.

The depth is at most $k_0$, since at each
division at least one more bit is determined.
An internal vertex has at least two children,
so there are fewer than $2^(k_0+1)$ vertices.
The count on pages twenty-nine to thirty-two
bounds the number of successful lists by
$(k_0+D)^C$, including the immediate case of
at most one list.

With the band and chart counts and both $v_0$ choices
this is at most $n^(C_6)$ lists with $C_6$
fixed before $D_0$. Each has conditional
probability at most $(1-c)^(k_0)$ by page
fifteen. Choose $D_0$ so their total is
$o(n^(-M))$. This finishes the separated case,
up to the negligible probability of violation
of (13). That probability was estimated in
the original law before any conditioning.

In both cases the necessary tests use only
the recorded signs, the test point and the
fixed launch data, allowing all the unknown
parameters. Thus (9), the trial tail there
and (13) bound the original probability of
$k$ distinct visits by $o(n^(-M))$. Pages
eleven and twelve now prove the theorem.

#pagebreak()
= Arrays obeying the tests

We verify that the assumptions on the sites
hold with probability tending to one when
the $a_i$ are independent uniform samples
from the fixed small ball on page two.
Use a sufficiently large fixed $B$ depending
on $A,M$ and the ball, chosen after $L$ and
the uniform sublevel exponent on page 39.
We also check the four-column margins.

The distribution of $alpha_i$ has bounded
planar density, bounded below by a positive
constant near $1/4$. This follows by using
the two real coordinates of the root and
one other coordinate as local coordinates,
on a slight enlargement of the site ball.
Thus (3) fails with probability $O(n^2 r^2)$.
The chance of a root within $4r$ of $1/4$
is also negligible, even for the whole sample.

To verify the second test in (5), the real
functions in (4) at $t=1$ are linearly
independent on every open part of the ball.
Indeed otherwise for some nonzero complex
polynomial $Q$ we would have
$
                 re(Q(a) P_(a)(1)^(-L-3/2))=0 .
$
Squaring the relation with its conjugate
gives a rational square equal to an odd
power of the ratio of two independent linear
forms $P_(a)(1)$ and its conjugate. The orders
along one of the two planes make this
impossible. Here $phi(1)=(0,2ii,2)$.

For unit real $x$ the chance that
$abs(f(a,1) dot x)<=h$ is therefore
$O(h^c)$, uniformly for small $h$. We give
details of the uniformity because the number
of features in the test can be large.

#pagebreak()
= Small values and margins

For a compact family of real analytic functions
on a compact ball, with joint continuous
derivatives of every order there and no
function vanishing identically on an open
subset, use the following argument. At every
parameter and point a directional derivative
of finite order, allowing order zero, is
nonzero. By compactness cover by finitely many
products of parameter neighborhoods and small
balls with a fixed positive lower bound on the
absolute derivative of one order in one
direction. On parallel intervals the sublevel
of width $h$ has length $O(h^(1/j))$ for
order $j>0$, by divided differences on $j+1$
separated points. Order zero requires no
estimate for small $h$. Integrate on the
transverse coordinates and sum. This applies
to the unit vectors $x$ above with any fixed
analytic choice of roots.

Take grids at sufficiently small constant
times $ell^(-B)$ for the unit vectors and
the angular centers in (5), restricting the
latter to a bounded disk. Test at twice the
width. For large enough $B$ the probabilities
for an individual sample are below $ell^(-11)$.
A binomial upper tail bound and the union
over polynomially many grid points in $ell$
prove (5). The bounds on the rows allow
passage from the grids to the stated tests.

For four-column margins use
$
         (1,b_l,norm(b_l)^2), quad (0,0,1)
$
with the last column allowed once. Four
finite sites are affinely independent almost
surely, including when one is zero. Three
finite sites are noncollinear almost surely,
which suffices with the last column.

#pagebreak()
= A launch with zero field

For a quantitative check of these margins,
clear the factors $norm(c_i)^2$ in the
affine determinants and in the cross products
testing collinearity. In each case there is
a nonzero polynomial in the sampled vectors
and $epsilon$, since their images contain
open sets at every sufficiently small fixed
$epsilon>0$. Factor the lowest power of
$epsilon$ from such a polynomial and include
$epsilon=0$ in the remaining family. Apply
the uniform small-value estimate of page
thirty-nine to this nonzero family for
small $epsilon$. There are just finitely
many types and $O(n^4)$ choices. The union
bound at a sufficiently small inverse power
of $n$ gives inverse polynomial lower bounds
with probability tending to one. Since all
entries are bounded, a nonvanishing minor
at this scale suffices for the singular
value estimate.

We can also arrange the actual launch equations
for suitable real signs and amplitudes. Use
$t_0=1/4$, $R=1$, $h=0$. Choose eight labels
with $a_i$ in eight fixed open sets away from
$P_(a)(t_0)=0$, as follows. Regard
$
      (1,a-2(p dot a)p) P_(a)(t_0)^(-3/2)
$
as an eight-real-coordinate column.
Such columns span $RR^8$ on any open set of
regular arguments, by the polynomial argument
on page thirty-eight. The real and imaginary
parts of $phi(t_0)$ are independent vectors. Choose the eight
open sets so that the columns form a basis
and the vector $(0,p)$ in real four-space,
viewed in the complex four-space, has no
zero coefficient in this basis.

#pagebreak()
= Choosing the charges

For the last choice, each required determinant,
including those with one column replaced
by $(0,p)$, is nonzero for some tuple in a
small open product by the spanning property.
Use analyticity to get all at once and shrink
the sets to keep fixed margins. With probability
tending to one there is a sample point in
each. Choose the initial roots accordingly,
using positive $rho=sqrt(2)$.

At every unselected label $i>=2$ use
$abs(q_i)=exp(-n^A/2)$, with either sign. The condition $min_i abs(t_0-alpha_i)>=4r$
bounds their total contribution to the four
complex equations $(a_0,Y)=0$ by
$n^C exp(-n^A/2)$. Use the transformation
$rho^3 epsilon^(3/2) L_0$ of page twenty-four.
The eight selected charge columns in the
transformed system converge uniformly to
the corresponding formula on page forty
as $epsilon$ tends to zero. The right side
from label one is
$
              -rho^3 epsilon^(3/2)(1,-p/epsilon).
$
Hence the real linear solution gives all eight
charge magnitudes comparable to $sqrt(epsilon)$.
In particular all the required charge bounds
hold. The field $H$ is zero.

This gives a complex launch in the region.
One can take a local curve cut by two rows of
the field through it. Indeed the ambient
distance graph here is a complex threefold,
so the local common zero set of two rows
has dimension at least one. Take a curve
germ and its normalization, using a small
neighborhood for (6) by continuity. No
physical start, transversality, or continuation
to the angular circle is asserted by this
example.

#pagebreak()
= A test of many visits

For the same random sites consider the free
planar Brownian motion from $t_0=1/4$ to the
unit circle. With joint probability tending
to one, it visits the radius $r$ disks of
at least $k$ distinct labels. This contrasts
with the probability of reaching $abs(t)=1$ after
such visits in the small-field region.

Here is a direct check. Use ordinary planar
Brownian time and take $T=ell^(-1/2)$. With
probability tending to one the initial path
through time $T$ stays in a fixed smaller
disk about $t_0$ in the region of positive
density on page thirty-eight. For the full
Brownian path $W$, with no stop, smooth the
occupation measure through time $T$ by the
uniform probability on a radius $r$ disk.
Call the density $f$. Then
$
            EE integral f^2<=C T ell.
$
Indeed integrate the overlap kernel of the
two disks at $W(s)$ and $W(u)$ over the
two times in $[0,T]$. Its expectation is at
most $C min(r^(-2),abs(s-u)^(-1))$ by the
Gaussian increment density and unit total
integral of the kernel. This gives the
display since $r=n^(-2)$.

With probability tending to one the integral
is at most $C T ell^2$. By Cauchy-Schwarz and
$integral f=T$, the area within distance $r$
of the initial path is then at least
$c T/ell^2$. On the containment event that
neighborhood has sampling probability at
least $c ell^(-5/2)$, so the claim follows
by the binomial law conditional on the
planar path.

#pagebreak()
= Scope of the estimate

In particular there are deterministic sequences
with the site conditions, inverse polynomial
four-column margins and the launch on page
forty-one, for which the free planar probability
of fewer than $k$ distinct visits tends to
zero. Use the preceding calculation and
Markov's inequality over the sites.
By the planar time change of $t$ and the
theorem, the probability of reaching $abs(t)=1$
for such a sequence tends to
zero for any of the allowed motions from
that launch.

This last conclusion allows a high probability
of leaving through one of the walls in $R$
or $u$. Even a motion on which
the field remains extremely small may leave
the chart there. The estimates also depend
on the spatial distribution of the real
directions through (5). They do not cover
arbitrary configurations at the four-column
margin alone.

The mechanism for the angular turns uses
holomorphic coordinates on an actual motion
and the small field at its original charges.
The independent bits are obtained on a free
comparison path, before testing survival.
No approximation of the probability law
conditioned on survival was used.
