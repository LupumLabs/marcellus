#set document(title: "A robust count from one random charge")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let cj = link("maxwell-conic-probe.typ")[angular jet theorem]
#let rp = link("maxwell-robust-pair.typ")[two-charge estimate]
#let sl = link("maxwell-strength-lines.typ")[projection bounds]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair theorem]
#let lp = link("maxwell-linear-precision.typ")[linear precision estimate]
#let pr = math.op("Pr")
#let dist = math.op("dist")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let vol = math.op("vol")

= One charge and a neighborhood of arrays

Take $n>=1$ fixed charges and a probe at $p_0=0$.
Use sites $p_i$ in the ball of radius two in $RR^3$,
with gaps at least $e^(-L)$ including the probe. Put
$N=n+2$ and take $L>=log N$. Allow arbitrary fixed
real strengths $abs(q_i)<=1$ for $1<=i<=n$, including zeros.

First suppose the probe and all sites with nonzero
fixed charge are on a nondegenerate plane conic.
For these sites in orthonormal plane coordinates
put $ell_i=(-2p_i,1)$. Require a real symmetric
matrix $S$ satisfying
$
  ell_i^top S ell_i=0, quad norm(S)<=1, quad
                        sigma_min (S)>=e^(-L).
$
Thus a circle is allowed. There are no quartet tests.

*Theorem.* Take $H,s>=0$ and $B=L+H+s$. Sample $t$
uniformly in any interval of length $e^(-H)$ in $[-1,1]$.
Except with probability at most $e^(-s)$, the following
holds simultaneously for all real changes
$
  abs(t'-t)&<=e^(-C B), \
  max_(0<=i<=n) norm(p'_i-p_i)+max_(1<=i<=n) abs(q'_i-q_i)
                              &<=e^(-N^C B).                 quad (1)
$
With $q'_0=t'$ there are at most $N^C B$ real zeros of
$
              F'(x)=sum_(i=0)^n q'_i frac(x-p'_i,norm(x-p'_i)^3)
$
off all the new sites. The count includes finiteness and
allows singular zeros. The new sites need not be coplanar.

All constants $C$ can be taken absolute. These are
paper estimates. We will give a test for general sites
as well.

#pagebreak()
= A finite exception list

The result follows from a deterministic assertion.
For each $J>=L$ there is a list $E_J$ of at most
$(N J)^C$ real numbers such that for every $t' in [-2,2]$
$
 dist(t',E_J)>e^(-J) quad ==> quad
          sharp {x:F'(x)=0}<=N^C J .                         quad (2)
$
Use infinite distance to the empty list. Allow the
second line of (1) with $J$ replacing $B$. We always
exclude the sites. Neither the list nor the constant
depends on the changes. The list may depend on $J$.

Indeed take $J=C_0 B$ with $C_0$ sufficiently large.
The probability of coming within $2e^(-J)$ of the list
is at most $4(N J)^C e^(H-J)<=e^(-s)$. Increase the
constants in (1) and the count. In particular, at
inverse polynomial margins a single probe can be
rounded to inverse polynomial precision with a
polynomial count. Also, before any changes the
expected number of all zeros is at most $N^C (L+H)$
by integrating the tail.

== Argument

The angular equations omit the probe charge. They
give a finite map in two directions around the
centers we need. A third coordinate remains free.

We exclude values of $t'$ for which very small
field could persist on an interval in this last
coordinate. Even on a real slice we allow *complex*
points in the other two coordinates. This gives a
lower bound for a product on the finite map. Jensen's
formula counts its zeros, and the #lp counts the
neighborhoods needed.

The two steps use different scales. Very high
precision may enter the product. Only the polynomial
complexity of the bad set enters the number of
intervals to avoid when rounding the probe.

#pagebreak()
= Angular and radial equations

For the original fixed data write
$
 r_i=norm(x-p_i), quad F^*(x)=sum_(i=1)^n q_i frac(x-p_i,r_i^3), \
              h=x times F^*, quad k=-r_0 (x dot F^*) .
$
These maps are independent of $t$. For the new data
define $h',k'$ similarly, replacing the bare $x$ in
the cross and dot products by $x-p'_0$. Off the sites
we have
$
 F'=0 quad <==> quad h'=0, quad k'=t'.                         quad (3)
$
Also $h'=(x-p'_0) times F'$ and
$k'-t'=-r'_0 ((x-p'_0) dot F')$. We use positive
distances on the real set and local holomorphic
continuations with bilinear products.

First discard a few parameters. In the original array
with probe charge $t'$, denote by $F^i$ the field omitting
label $i$. Off intervals of radius $e^(-J)$ about at most
$N$ points,
$
 abs(t')>=e^(-J), quad abs(t'+sum_(i=1)^n q_i)>=e^(-J), \
               norm(F^i (p_i))>=e^(-J)/4 quad (1<=i<=n).
$
Use zero, the negative sum and the zeros of the
projections of $F^i (p_i)$ onto the probe direction.
The slope in each projection has modulus at least
$1/4$. Include the centers in $E_J$. Every lower
bound persists with a factor two after the changes,
by the site gaps. In particular the new strengths
are not all zero.

Use the following regions in the original coordinates
$
 cal(D)_j={norm(x)<=2^j R, min_i r_i>=2^(-j)/R}, quad
            R=e^(C_1 J), quad j=0,1 .
$
Here $C_1$ is sufficiently large and absolute.

#pagebreak()
= The poles and the exterior

All zeros have $norm(x)<R$. Indeed beyond radius
six the new field differs from
$(sum_i q'_i) x/norm(x)^3$ by at most $C N/norm(x)^3$
by differentiation in the site coordinates.

Near the probe, $r_0<=1/R$, its contribution
dominates. Its modulus is at least $e^(-J) R^2/4$
and all the others together cost at most $e^(C L)$.
For $r_i<=1/R$ near any fixed site the other terms
have total absolute inverse cube sum and derivative
norm bounded by $e^(C L)$. By page three and the
derivative bound their field has norm at least
$e^(-J)/16$. At a zero this implies
$
            abs(q'_i)/(r'_i)^3 >= R e^(-J)/32 .
$
The derivative of this single term has singular
values $2,1,1$ times the left side. Thus at such
zeros
$
  sigma_min (D F') >= frac(1,4) sum_(i=0)^n
                              frac(abs(q'_i),(r'_i)^3) .
$
There are at most $N^C$ of them by the #lp, as
in the pole argument of the #rp.

In $cal(D)_0$, if $max_(i>=1) abs(q_i)<e^(-C_2 J)$ for
$C_2$ sufficiently large after $C_1$, the new probe
term dominates by $r'_0<=2 R$ and $min_i r'_i>=1/(2 R)$.
This completes (2) in this case. Assume henceforth
$
                   max_(i>=1) abs(q_i)>=e^(-C_2 J).           quad (4)
$

We will restrict the angular jet test to real points
in $cal(D)_0$. Tiny movements of the sites are allowed
throughout the argument. In particular a zero fixed
strength can become nonzero.

#pagebreak()
= A test for arbitrary sites

Drop the conic hypothesis. Fix an integer $a>=2$.
For each pair of integers
$
                1<=K, quad K(K+6)<=Q<=N^a
$
take the following test at a real $x in cal(D)_0$.
In some orthonormal real two-frame $U$, form the
matrix with columns the coefficients in $w in CC^2$
through total order $Q$ of
$
        w^beta h_j (x+U w), quad abs(beta)<=Q, quad j=1,2,3.
$
Use the original fixed data. Write $M=binom(Q+2,2)$.
Require a minor of size $M-K$ of modulus at least
$
                           e^(-N^a J) .                       quad (5)
$
The frame and the minor can depend on $x$.

*General assertion.* With constants now depending
only on $a$, (2) holds for the following count.

+ Include every zero outside $cal(D)_0$.
+ Inside $cal(D)_0$ count all zeros of the changed
  array that pass (5) for at least one allowed pair.

In the conic case, under (4) the #cj supplies (5)
throughout $cal(D)_0$ for an absolute $a$. Use only
the nonzero fixed charges in that theorem. The
norm and gap parameter there can be taken to be
$C_3 J$ by pages three and four and the condition
on $S$. Thus the general assertion proves (2).

In the rest of the proof $P$ denotes changing
upper bounds $N^c J$ for exponents $c$ depending
only on $a$. The bounds arise in a fixed number
of steps. A later such exponent may be chosen
arbitrarily large compared with all earlier ones.
The powers of $N$ used in dimension bounds are
independent of $J$.

#pagebreak()
= Finitely many frames

Fix $K,Q$. The entries of a chosen minor are
polynomials of degree at most $Q$ in the frame.
The determinant has degree at most $Q M$.
Take the first two columns of rotations on a
product grid of $2Q M+1$ equally spaced Euler
angles in each of the three variables. Any
frame can be completed to a rotation. The
determinant in these angles has frequencies at
most $Q M$ in each variable. Fourier inversion
bounds its supremum by the grid size times the
largest sampled modulus.

For each grid frame define
$
          R_U (z)=sum_I abs(D_I (z))^2 ,
$
where $D_I$ runs over all minors of size $M-K$
of the same matrix at $z$. A tested $x$ has
$
                  R_U (x)>=10 e^(-P_0)
$
for some grid frame and $P_0=N^(c_0) J$ chosen
sufficiently large. There are at most $N^C$ frames.
The number of minors, though possibly exponential,
is at most $exp(N^C)$ by counting subsets.

Use the complex region
$
 cal(V)={z=x+ upright(i) v: x in cal(D)_1, norm(v)<=R^(-4)} .
$
All $r_i$ here use the analytic roots of
$(z-p_i) dot (z-p_i)$ with positive real part.
On balls of radius $R^(-5)$ about points of
$cal(V)$, $h,k$ are holomorphic of size at most
$e^(C J)$, by comparison with real squared
distances. This also holds for the changed data.
Their differences from the original functions
are at most $e^(C J)$ times the second error in
(1), by differentiation in the data. We use this
with $J$ replacing $B$.

#pagebreak()
= Cylinders and inverse estimates

By Cauchy, all jet entries and their first derivatives
have size at most $exp(P)$ in $cal(V)$, also on balls
of half the preceding radius. Determinant expansion
gives the same bound for $R_U$ and its first real
derivatives. Call a center in $cal(V)$ good in frame
$U$ if $R_U>=e^(-P_0)$. Complete the frame by a unit
normal $d$. Use complex coordinates $(w,y)$ in
directions $U,d$, so $y=d dot z$.

At every good center some minor has modulus at least
$exp(-P)$. Apply the #tp at that center to $h$, with
order parameter at most $N^C$ and log precision at
most $P$. Translate coordinates to the center.
There are two combinations $g$ of the entries of
$h$ with holomorphic coefficients of size at most
$exp(P)$ and a closed polydisk in $(w,y)$ with the
following properties.

+ All three radii are at least $e^(-P_1)$ for a
  fixed $P_1=N^(c_1) J$. The combinations have
  maximum norm at least $10 e^(-P_1)$ on the
  $w$ boundary for every $y$ in its disk.
+ In each $y$ slice the zeros of $g$ in $w$ form
  a finite fiber of constant size at most $N^C$,
  counted with multiplicities. With $Z_y$ that
  zero set one has throughout the polydisk
  $
        norm(g)_infinity >=e^(-P_1)
                   min(1,dist(w,Z_y))^(N^C) .                quad (6)
  $
  Use one for the last factor on an empty fiber.
+ By the same theorem the finite map conclusions
  and (6) persist for perturbations of $g$ of size
  at most $e^(-P_1)$ on the cylinder.

We can take the polydisk inside the chart above.
For a tested real center with $R_U>=10e^(-P_0)$
we also take it inside $cal(V)$ with $R_U>=4e^(-P_0)$
throughout, using the derivative bounds and increasing
the input log precision before choosing $P_1$.

#pagebreak()
= A projection of very small values

Choose a positive integer $T=ceil(N^(c_2) J)$
with $c_2$ sufficiently large after $c_1$. Use
$epsilon=e^(-T)$. For fixed real $y$, consider
values of $b in [-2,2]$ for which at some good
$z in cal(V)$ in this slice we have
$
            norm(h(z))<=2 epsilon, quad
                   abs(k(z)-b)<=2 epsilon .                  quad (7)
$
Their total length is at most
$
                             e^(-20 P_1) .                    quad (8)
$

Indeed cover the good centers of this slice by
at most $exp(C(P_1+J))$ of the polydisks on the
preceding page. Take a maximal set separated by
$e^(-P_1)/2$ in the slice and use packing in
four real dimensions. Each polydisk contributes
at most $N^C$ candidate points $v$ with $g(v,y)=0$.
The combinations and their coefficients are
fixed on that polydisk.

By (6), a witness to (7) in it lies within
$
                         exp(P-T/N^C)
$
of one such point. Here $P$ and $N^C$ are fixed
before choosing $c_2$. The distance bound
follows by taking $T$ large enough that the
minimum in (6) is less than one. Since $k$ has
first derivatives bounded by $e^(C J)$, the
possible $b$ lie within this same kind of radius
of the real parts of the candidate $k$ values.
The interval sum proves (8).

We need polynomially many intervals in the probe
line. The packing here would give exponentially
many. We use (8) only for length and turn to a
different argument for the number of intervals.

#pagebreak()
= A set of polynomial complexity

On $cal(V)$ take piecewise polynomial approximations
$h_0,k_0,A_U$ to $h,k,R_U$ respectively with errors
at most $epsilon/10$. The number of pieces and all
polynomial degrees are at most $(N J)^C$. Neither the
jet size nor the sum over minors forces more pieces.

Use the real and imaginary parts of the squared
distances $Q_i=(z-p_i) dot (z-p_i)$. The real
parts lie between $e^(-C J)$ and $e^(C J)$, and
$abs(Im Q_i)<=Re Q_i /10$ by the width of $cal(V)$.
Place each real part in a dyadic interval of ratio
two with a fixed tie rule. There are $O(J)$ intervals
per site. The sign bound on page three of the #sl
in six real variables allows only $(N J)^C$ simultaneous
lists of intervals.

On each piece use the binomial expansion about each
interval midpoint. The relative argument has modulus
less than $1/2$. For the jets first expand in the two
displacements at zero. Each entry uses polynomials
and powers of $Q_i$ with half-integral exponents of
modulus $O(Q+1)$. This follows by substituting the
linear and quadratic increments of $Q_i$. There
are at most $exp(P)$ summands of size $exp(P)$.
Approximating each scalar power to error $exp(-P')$
for any chosen $P'=N^(c') J$ costs degree $(N J)^C$.
Indeed use Cauchy on relative radius $3/4$, where
the powers are bounded by $exp(P)$.

Real and imaginary parts, products, determinants
and the sum defining $R_U$ retain polynomial degrees.
The entry errors are amplified by at most $exp(P)$
in these operations by expansion, using page six.
Take $P'$ sufficiently large to give the asserted
errors. The number of arithmetic operations is
irrelevant to this degree estimate.

#pagebreak()
= Intervals on the remaining axis

For one frame let $E$ consist of the real pairs
$(b,y)$, $abs(b)<=2$, admitting $z in cal(V)$ with
$
 d dot z=y, quad A_U (z)>=2 e^(-P_0), \
          norm(h_0 (z))<=epsilon, quad
                         abs(k_0 (z)-b)<=epsilon .
$
Here $d dot z=y$ is a complex equation with real
right side. Every witness satisfies (7) and is
good. Thus by (8) and $abs(y)<=2R$,
$
                         vol_2 E <=4 R e^(-20 P_1).
$

Let $D=e^(-3 P_1)$. Put $b$ in $Z$ if its section
in $E$ contains a whole closed interval of length
$D$. Its total length is at most
$
              4 R e^(-20 P_1)/D < e^(-2J)
$
by Fubini. This use of $P_1$ only requires its
initial lower bound to be sufficiently large.
The #sl on pages four and five give at most
$(N J)^C$ components of $Z$, since the variables
for an endpoint, an interval point and a complex
witness have bounded total real dimension. Indeed
the formulas for $E$ and $Z$ are semialgebraic and
the preceding page supplies the input degree and
number of sign tests. The inequalities defining
$cal(V)$ use $O(N)$ further bounded-degree tests.

Include in $E_J$ one point per nonempty component
of $Z$. Every point of that component is within
$e^(-J)$ of its representative. Repeat for every
grid frame and pair $K,Q$. The list still has
size at most $(N J)^C$.

Thus for every permitted $t'$ in (2), every
closed real interval of length $D$ has some
$y$ with $(t',y) in.not E$. This holds for all
our choices of frames and orders, with $E,D$ as
chosen for each.

#pagebreak()
= Two separating slices

Fix an allowed change and any tested zero
$x_* in cal(D)_0$ of $F'$. Take an order pair
and frame with $R_U (x_*)>=10 e^(-P_0)$.
In the cylinder of page seven centered there
use $y_*=d dot x_*$, so the axial disk has radius
at least $e^(-P_1)$ about $y_*$. On the whole
cylinder we have $R_U>=4 e^(-P_0)$ and
$
          norm(h'-h)+abs(k'-k)<=epsilon/10 .                 quad (9)
$
Here and below choose the change exponent in
(2) sufficiently large after $T$. The pair $g'$
using $h'$ with the same coefficients as $g$
is then within $e^(-P_1)$ of $g$. In particular
the conclusions of page seven apply to it.

Choose $y_+$ in $[y_*+D,y_*+2D]$ and $y_-$ in
$[y_*-2D,y_*-D]$ by the last conclusion of page
ten. For all complex $w$ in the transverse
rectangle on either slice,
$
        norm(h'(z))+abs(k'(z)-t')>epsilon/2 .                quad (10)
$
Otherwise (9) and the approximation bounds give
a witness in $E$ for that slice.

On the transverse boundary the same estimate
holds for *every* $y$ in the disk. Indeed there
$norm(g')_infinity>=9e^(-P_1)$ and its coefficients
in $h'$ have modulus at most $exp(P)$ for $P$
chosen before $T$. We use the open real rectangle
inside the transverse sides with $y_-<y<y_+$.
It contains $x_*$ and (10) holds on its entire
boundary.

The use of complex $w$ on the two separating
slices will enable a count in this rectangle.
There is no lower bound assumed on the smallest
singular value of the spatial derivative there.

#pagebreak()
= A product on a finite map

For complex $y$ in the open axial disk write
$Z'_y$ for the multiset of transverse zeros of
$g'$ in the cylinder. Its size $m$ is positive
by $x_*$ and constant, with $m<=N^C$.
Put $V=(h',k'-t')$. Choose one complex unit
linear form $l$ on $CC^4$ with
$
  abs(l V(w,y_+))>=c epsilon/(m+1) quad (w in Z'_(y_+)).
$
Indeed each vector has norm at least $epsilon/4$
by (10). For a uniform unit row the probability
that the absolute projection of a fixed unit
vector is below $s$ is at most $3s^2$, by the
first coordinate distribution on the complex
unit sphere. Use a union bound.

Consider the function
$
                     A(y)=product_(w in Z'_y) l V(w,y).
$
It is holomorphic even for a pair with repeated
zeros on every slice. To see this, first allow
a small complex right side $lambda$ in $g'=lambda$.
The map $(w,y) mapsto (g',y)$ is proper finite over
$norm(lambda)_infinity<e^(-P_1)$ and the open
axial disk, by the boundary bound, compactness
over compact subsets and the #tp. Its degree
is $m$ by that theorem, since both perturbations
together fit its allowance. At regular values
the product over the local inverses is holomorphic.

As in the proof of (4) there, the critical values
lie in a proper analytic set by proper mapping
and Sard. The bounded product extends across that
set by removable singularities. By conservation
of local degree on disjoint small neighborhoods
of the fiber points, its values are exactly the
products with multiplicities. Take $lambda=0$.
This argument uses no global choice of roots.

#pagebreak()
= The local and global counts

From page twelve, $abs(A(y_+))>=exp(-P)$, now
allowing $P$ to absorb $m T$ and $m log(m+1)$.
On the entire disk $abs(A)<=exp(P)$ by the
bounds of page six. The disk of radius
$e^(-P_1)/2$ about $y_+$ stays inside. Jensen's
formula gives at most
$
                  frac(2P,log(e^(-P_1)/(8D)))<=N^C
$
zeros of $A$ in $abs(y-y_+)<=4D$, since the
denominator is at least $P_1>=J$.
One may take a limit of smaller outer radii.

By (3), each real equilibrium in the rectangle
on page eleven gives a zero of $A$ there. Even
when several equilibria give the same value
of $y$, at most $m$ can do so since all satisfy
$g'=0$. This proves the local bound $N^C$ on
the number of distinct equilibria. It counts
every equilibrium in the rectangle whether or
not it passes (5).

Finally, off the new sites set
$
  f'=frac(norm(F'),(min_i r'_i) sum_i abs(q'_i)/(r'_i)^3).
$
The denominator is positive. On each real
rectangle and its boundary it is at most
$e^(C J)$, and by page three the left side of
(10) is at most $e^(C J) norm(F')$. Thus on each
boundary $f'>=exp(-P)$, with one common $P=N^c J$.
Each component of the global open set
${f' < exp(-P)}$ containing a tested zero stays
inside its rectangle, by connectedness. The #lp
bounds the number of these components by
$N^C J$. Multiplying by the local bound and
adding page four proves (2) and the assertion
for arbitrary sites.

No disjointness of the rectangles was used.

== Why some restriction is necessary

On the two axes in the sphere example on page
twenty of the #cj, $h=0$ on $norm(x)=1/2$ and
$
          k=-3/8 sum_(j=1)^2 (5/4-2 x_j)^(-3/2) .
$
Use charges $1/2,-1$ at radii $1/4,1$ on each
axis. At the north pole $k$ lies in $(-1,0)$
and has nonzero tangential derivative. Thus every
probe strength in an open interval leaves a whole
arc of equilibria.
