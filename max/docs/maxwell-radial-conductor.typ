#set document(title: "A radial conductor at two Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let pt = link("maxwell-polynomial-radii.typ")[polynomial depth estimate]
#let dc = link("maxwell-deep-cone.typ")[deep cone estimates]
#let dw = link("maxwell-dormant-witnesses.typ")[second contact theorem]
#let cc = link("maxwell-cone-clearance.typ")[winding theorem]
#let pc = link("maxwell-packet-curves.typ")[packet count on a curve]
#let pa = link("maxwell-polar-area.typ")[polar area estimates]
#let ii = math.upright("i")
#let grad = math.nabla
#let Lap = math.op("Δ")
#let wedge = $∧$
#let dist = math.op("dist")
#let diam = math.op("diam")

= A radial conductor at two contacts

Consider a small Coulomb field and one
very small squared distance. How small
can we keep a second distance while varying
its radius? We use two logarithmic depths.
For the first we use a quasipolynomial in
the number of sites times one plus a bound
on logarithmic strength depths. For the
second we need only a power of a logarithm.
There is no restriction on the strength of
the first contact. We assume inverse
polynomial margins on the site data.

First solve just one equation on the cone
of the first contact. This gives a complex
curve finite over the disk of second radii.
Its degree can be very large. A holomorphic
function there, very small at the points of
interest, takes a known nonzero value over
zero. We use a conductor on this curve to
estimate the size of the set of radii.

Weighting flux by the logarithmic radius
allows arbitrarily small radii at fixed cost.
To make this work we bound oscillation at
great depth, and localize a weighted energy
estimate to angular packets for the distance
roots. The argument and estimates here are
on paper.

#pagebreak()
= Data

Let $n>=4$, $ell=log(n+2)$ and fix $A>=1$.
Use real sites $p_l$ of norm at most two in
three dimensions. Assume each four distinct
columns among
$
                     (1,p_l,norm(p_l)^2), quad (0,0,1)
$
have least singular value at least $n^(-A)$,
with a zero middle block for the last one.
Take complex strengths normalized by
$
          0<abs(q_l)<=abs(q_1)=1, quad D_l=-log abs(q_l) .
$
Use bilinear dot and cross products and
Hermitian norms. Put
$
 b_l=p_l-p_1, quad c_l=norm(b_l)^2, quad u=z dot z, \
 G_l=1-2 b_l dot z+c_l u, quad s_l=-log abs(G_l), \
 C_l=(z-u b_l,z times b_l), quad z in CC^3
$
with $s_l=+infinity$ at zero. Fix distinct
labels $j,i$ other than $1$. They are the
first and second contacts in that order.

Use a list $S$ containing $1,i$ and excluding
$j$. On it take arbitrary roots
$
        v_l^2=G_l!=0, quad v_1=1, quad
                       H_S=sum_(l in S) frac(q_l C_l,v_l^3) .
$
Our conditions are
$
           s_j>=P, quad norm(H_S wedge C_j)<=e^(-P).          quad (1)
$
These allow $G_j=0$. If we do have a term
at $j$, adding it to the field leaves the
exterior product unchanged.

#pagebreak()
= Missing radii

Constants $C,c$ may change, with $C$ large
and $c>0$ small, depending only on $A$.
Polynomial means $n^C$. Use sufficiently
large $n$ in terms of $A$. Take $D>=0$.
We allow all lists $S$ as on page two
with $D_l<=D$ for $l in S$.

*Theorem.* Suppose
$
              P>=(1+D) exp(C ell^3), quad T>=C ell^9 .       quad (2)
$
Then the set of logarithmic radii
$
                     s_i>=T quad "in (1)"
$
has length at most
$
                             exp(-exp(ell^3)) .              quad (3)
$
Use all such lists, all choices of signs
and all complex positions together, and
allow outer length. One may also take the
union over all pairs with the stated bounds.
For instance the hypotheses hold with any
$D>=max_(l!=j) D_l$ for a fixed $j$.
Even for $D$ polynomial the coefficient
of $1+D$ in (2) is quasipolynomial.

The #pt allows a polynomial coefficient
of $1+D_i$ with a higher second threshold
in general. The #dw does without bounds on
the exterior strengths, at a higher cost
in the first coefficient and using a second
threshold of order $sqrt(n) ell$. Here we
will use just one level at which to protect
the exterior signs. The largest retained
strength depth enters that step directly.

#pagebreak()
= The two comparisons

Work on $G_j=0$. Use $w=v_i$, and for
the moment allow $w=0$. An angular equation
eliminating both contact coefficients gives
a curve $Y$ finite over a disk in $w$. A
second equation uses a function $B$ on it
with $B=q_i$ above zero.

+ We move every solution of (1) to $Y$ at
  fixed $w$ with $B$ still very small. This
  needs a one-variable estimate at *each*
  fixed $w$. We never need one angular
  circle serving a whole disk of $w$ values.
+ If there are too many radii, put a
  conductor on $Y$ around a set of moved
  points. Its potential $U$ is one on that
  conductor and zero over the outer circle.
  On a suitable positive superlevel of $U$,
  the smallness of $B$ at the conductor gives
  sufficiently small field to apply the #cc.

Write $x$ for the log of the disk radius
divided by $abs(w)$. On this superlevel
$x$ is harmonic since we have avoided the
fiber over zero. Use $x$ to weight the
outgoing flux from the conductor. The
weight compensates for the small capacity
that can result from a large $x$.

To keep this gain we need bounds for a
weighted angular energy and for the weighted
cost of failure of the sign test. A local
estimate on $Y$ at large $x$ will do both.

#pagebreak()
= Coordinates

We recall pages five through seven of the
#pt. At points of (1),
$
       norm(z)+abs(u)+max_l abs(G_l)<=n^C, \
 abs(q_l/v_l^3)<=n^C quad (l in S).
                                                               quad (4)
$
Use (6) of the #dc, scaling the sites by
one half and doubling $z$ as needed. At
most three of the $G_l$ are smaller than
$n^(-C)$ in modulus. The corresponding two
or three columns $C_l$ have a polynomially
bounded left inverse at two or three small
squares, by pages five and six of the #pa.

Write $h_l=b_l/c_l$ for $l!=1$. In a real
orthonormal frame take
$
 h=(h_i+h_j)/2, quad h_i=h+a e_3, quad a>0, \
 z=h+sum_d x'_d e_d, quad t=x'_1+ii x'_2, quad t'=x'_1-ii x'_2 .
$
Set $xi=G_i$, $eta=G_j$. Then
$
 x'_3=frac(eta/c_j-xi/c_i,4a), quad
           t t'=frac(xi/c_i+eta/c_j,2)-a^2-(x'_3)^2 .        quad (5)
$
Here $a,1/a$ have polynomial bounds. Thus
$t,1/t$ have polynomial bounds at points
of (1) with $s_i>=T$. Away from (1) work
also with arbitrary $t!=0$ in (5).

Call $l in S$ other than $i$ exterior,
including the anchor $1$. For the angular
curve use $eta=0$, $xi=w^2$ with $abs(w)$
at most a sufficiently small inverse power,
and all nonzero exterior roots.

#pagebreak()
= Uniformity at small radial parameter

At $xi=eta=0$, $t G_l$ for any label
$l!=1,i,j$ is a quadratic with simple
zeros of polynomial size and inverse size.
They have polynomial inverse gaps, including
across labels. The leading and constant coefficients have
polynomial inverse bounds.
These are (11) and the accompanying estimates
on page six of the #pt.

These facts hold uniformly when $xi,eta$
are sufficiently small in inverse polynomial
units. Indeed by (5), $t G_l$ is still a
quadratic, with coefficient changes bounded
by $n^C (abs(xi)+abs(eta))$. Compare on small
inverse polynomial circles around the simple
zeros. On any fixed polynomial range for
$t,1/t$, a sufficiently small $G_k$, for
$k!=1,i,j$, gives a local coordinate in place
of $t$. One can use a disk of inverse
polynomial radius about its zero and
polynomial bounds on the first few derivatives
in both coordinate systems. For detail,
$abs(partial_t G_k)>=n^(-C)$ at the zero
and a contraction after the linear term
works by polynomial second derivative bounds.

Thus a third contact on this range can be
treated by coordinates
$
                       v_k^2, quad xi, quad eta .
$
The other exterior roots can be continued
by ratios near one. In particular taking a
square root at $k$ introduces no new condition
on the size of its strength.

#pagebreak()
= The angular equation

Use the linear map in four coordinates
$
          L_z (r,Z)=(r z-u Z,z times Z), quad Z in CC^3 .
$
It sends $(1,b_l)$ to $C_l$. At $z!=0$ its
kernel is generated by $(u,z)$. At $G_j=0$
we have $z!=0$, and the same holds for small
$G_j$. Put
$
 D'_l=det(z-u b_l,b_j-b_l,b_i-b_l), \
 R=sum_(l in S without {i}) frac(q_l D'_l,v_l^3) .
                                                               quad (6)
$
Thus $R=0$ says the exterior field belongs
to the span of $C_i,C_j$ wherever these two
columns are independent. Indeed this is
the four-column determinant modulo the
kernel of $L_z$, up to sign. No division
by $u$ is involved.

On bounded polynomial coordinate ranges at
two small squares we also have, for any
$(r,Z)$,
$
 abs(det(Z-r b_i,b_j-b_i,z-u b_i))
                    <= n^C norm(L_z (r,Z) wedge C_j) .       quad (7)
$
This determinant on $(1,b_l)$ is $D'_l$,
by column subtraction. To prove the estimate,
the map $L_z$ has a right inverse on its
image of polynomial norm. Indeed subtract a
kernel multiple to make one coordinate of
$Z$ zero, choosing where $z$ has modulus
at least $n^(-C)$. Recover the other two
from $z times Z$, then $r$ from the first
block. Subtract a multiple of $(1,b_j)$
first so the image has minimum norm, and
use $norm(C_j)>=n^(-C)$. The determinant
kills both subtractions.

#pagebreak()
= No angular escape

For $eta=0$ and the small $w$ above, the
equation $R=0$ forces
$
                          abs(t)+1/abs(t)<=n^C .             quad (8)
$
In fact at large $abs(t)$ write
$e=(e_1-ii e_2)/2$. Then
$
          z=t e+O(n^C), quad u=O(n^C abs(t)) .
$
The second bound uses (5) and the isotropy
of $e$. The anchor term has modulus at least
$n^(-C) abs(t)$ for $abs(t)$ sufficiently
large in polynomial units. Indeed
$abs(det(e,b_j,b_i))>=n^(-C)$ as on page
ten of the #pt. The real normal to
$h_i,h_j$ lies in the first two coordinates,
and their area has inverse polynomial lower
bound by the three-site margins after
inversion. The corresponding $b_j,b_i$
differ by real scalings with polynomial
inverse bounds.

Each other term has modulus at most
$n^C abs(t)^(-1/2)$ from the leading
coefficient bounds for $t G_l$ and (6).
Thus we can require $abs(R)>=1$. For
small $abs(t)$ interchange $t,t'$ in
this argument, conjugating $e$ and using
that $t t'$ is bounded above and below
in polynomial units. This gives (8).
The choice of signs has no effect on either
comparison.

In particular on any fixed $w$ slice
$R$ is nonzero as a germ on every sheet.
Continue along any path in the punctured
plane avoiding the finitely many square
zeros to sufficiently large modulus.

#pagebreak()
= Properness over the radial disk

Use (8) to bound $z,u$ and hence all $G_l$
by a polynomial on $R=0$. If an exterior
$G_k$ is smaller than a sufficiently small
inverse power, then $D'_k$ has inverse
polynomial lower bound there. In fact
the columns $C_i,C_j,C_k$ have a polynomial
left inverse. The four vectors
$
             (1,b_i), quad (1,b_j), quad (1,b_k), quad (u,z)
$
therefore have one too. Apply $L_z$ first
to recover the first three coefficients,
then use $norm(z)>=n^(-C)$. Their determinant
is $D'_k$ up to sign.

Consequently $R=0$ gives
$
              abs(q_l/v_l^3)<=n^C quad(l in S without {i})    quad (9)
$
since at most one such square is small.
For fixed strengths none of the exterior
roots can approach zero on this set.

Take the reduced curve $R=0$ in the surface
with coordinates $t,w$ and the nonvanishing
exterior radicals, and normalize it. This
surface is smooth before imposing $R=0$.
Over the small $w$ disk the map from the
normalized curve to $w$ is proper, by (8),
(9) and finiteness of normalization. Fibers
are discrete by the last paragraph of page
eight, hence finite. Every component maps
onto the disk by openness and properness.
An empty curve is allowed. The equations
are algebraic, or one can just use finite
holomorphic maps over smaller disks below.

#pagebreak()
= The function over zero

On this curve write
$
     H_(S without {i})=E C_i+E' C_j, quad B=q_i+w^3 E .
$
Uniqueness of the two coefficients makes
them holomorphic, using any local choice
of an invertible minor. By (9) and the
left inverse at two contacts,
$
       abs(E)+abs(E')<=n^C, quad abs(B)<=2,
                           quad B= q_i " above " w=0 .       quad (10)
$
Take the radial disk small enough for
this upper bound on $B$. It follows that
$
                     lambda=log frac(2,abs(B))
$
is nonnegative superharmonic. It has
logarithmic poles at the zeros of $B$.
On the curve at $w!=0$ we have
$
                H_S=frac(B,w^3) C_i+E' C_j .                 quad (11)
$
In particular at $lambda>=D+3$ we have
$abs(w)^3 abs(E)>=abs(q_i)/2$ and
$
       -log abs(w)<=C ell+D_i/3, \
 dist(H_S,CC C_j)<=exp(-lambda+D_i+C ell) .          quad (12)
$
These estimates will let us apply the #cc
with no comparison of the strength of the
first contact to the radial depth.

We next give details of moving points to
the angular curve and controlling how much
it can move at small $abs(w)$. Polynomial
powers in these estimates will be chosen
before any large failure exponent in the
probabilistic step.

#pagebreak()
= Angular disks

Take a fixed polynomial range of $t,1/t$
slightly larger than the bounds from (4),
(5) and (8). Use inverse polynomial disks as
on pages seven and eight of the #pt, making
a third contact chart only at an exterior
zero other than the anchor. On such charts
put $s=v_k$ with $s^2=G_k$, near either
angular zero of $G_k$. Elsewhere put $s=t$.
There are polynomially many charts, with
centers chosen using $xi=eta=0$. Use
enlargements to twice the given radii.
Each point with both parameters sufficiently
small has a matching chart on whose inner
eighth it lies.

In detail, take the third contact disks
first, centered at $s=0$. The other exterior
squares stay within relative distance $1/100$
of nonzero center values of inverse polynomial
lower bounds, by page six. The three columns
still have a fixed minor with polynomially
bounded inverse. Off the inner sixteenths of
these disks at zero parameters the same
square clearances in inverse polynomial
units hold for *all* exterior squares.
Use a grid of sufficiently small ordinary
disks covering this remainder by their
inner sixteenths. Give the ordinary disks
the same relative variation bound and
choose a minor for the two columns there.
Now take $xi,eta$ small enough in inverse
polynomial units. The cover by inner eighths
persists by (5), using continuity also for
$abs(s)=sqrt(abs(G_k))$ in the third chart.
All these choices can be fixed by $A$ and
the geometry alone.

#pagebreak()
= Removing the possible pole

In a matching chart take the exterior roots
other than a possible $s$ by continuing
the chosen signs, with ratios near one.
Set
$
 b(s)=cases(s^3 & "third chart", 1 & "ordinary chart"), \
 R_0=b(s) R .
$
By (6) this extends holomorphically in
$s,xi,eta$. On a third chart at $s=0$,
$R_0=q_k D'_k!=0$ by page nine, using the
same left inverse proof also at small $eta$.
Thus no new zeros were inserted.

Use the chosen minor to take a holomorphic
row $L$ in the six coordinates with
$
          L C_i=1, quad L C_j=0, quad L C_k=0
$
where the last requirement is only on a
third chart. Set $E_0=L H_(S without {i})$,
omitting $k$ in that chart, since the
corresponding summand vanishes.
On $R=0$ at $eta=0$ we have $E_0=E$.
On the enlarged charts $E_0,R_0$ have
polynomial bounds, also for fixed order
derivatives on the original disks.

We claim the uniform estimate
$
   sup_("inner eighth in "s) abs(R_0 (s,w^2,0))>=exp(-n^C) .   quad (13)
$
Here and below use $abs(w)$ sufficiently
small in inverse polynomial units. In
particular we do not require a threshold
of order $n^C$ on $-log abs(w)$.

#pagebreak()
= A lower bound at each parameter

For (13) use the triangular system on pages
eleven through fifteen of the #pt, with
$w$ fixed throughout. We detail why its
bound is uniform. In $t$ the summands of
$R$ have rational squares of bounded degree
by (5), (6). Take independent summands
$f_1,...,f_p$ spanning their germs over
the constants. Use $W_r$ for their successive
Wronskians, $W_0=1$. These are nonzero as
germs and $W_r^2$ is rational of degree
$O(r^2)$ by dividing each column by its
first entry as on page twelve there.

Starting with $Y_1=R$, the system there is
$
 Y'_r=Y_(r+1)+h_r Y_r, quad Y_(p+1)=0, \
 h_r=W'_r/W_r-W'_(r-1)/W_(r-1) .
$
Each $h_r$ is bounded by sums of inverse
distances to polynomially many points with
polynomial weights. Choose a point inside
the desired inverse polynomial disk in $t$
and another in the region of anchor dominance
of page eight. Both can stay a polynomial
distance apart in inverse units from all
these points and the individual singularities.
Join them by a path of polynomial length
with such clearances. For example two
segments via a uniform point in a larger
disk miss all sufficiently small inverse
polynomial disks with positive probability,
by the angular bounds from the endpoints.

#pagebreak()
= Consequences on a disk

Cauchy's estimate on successively smaller
disks at the initial point bounds all
$Y_r$ there by $n^(C n)$ times the initial
supremum of $abs(R)$. Along the path all
matrix entries have polynomial bounds,
so the linear system costs a factor
$exp(n^C)$ by Grönwall. We have
$abs(R)>=1$ at the other end. For ordinary
charts start with a disk inside the inner
eighth. In a third chart use a $t$ disk
corresponding to part of that eighth with
$abs(s)$ bounded below by an inverse power.
Use page six at a point where $abs(s)$ is
one sixteenth the chart radius. Restoring
$b(s)$ proves (13).

At fixed $w$ in a chart, with its chosen
signs, (13) and (20) of the #pt give a list
of at most $n^C$ angular zeros with
$
 abs(R_0 (s,w^2,0))>=
              exp(-n^C) product_l frac(abs(s-s_l),2)         quad (14)
$
in the inner half. Here we may use the
original distances in disks of radius at
most one. Indeed take the zeros in the
inner three quarters, divide by Blaschke
factors on the disk and apply Harnack to
the log modulus after subtraction from an
upper bound. Jensen bounds the number of
factors using the test on the inner eighth.

Thus at a point in the inner eighth with
modulus at most $e^(-a)$, $a>=n^C$ for a
sufficiently large power, there is a zero
at distance at most $exp(-a/n^C)$. In
particular the nearby zero lies inside
the original chart.

#pagebreak()
= Moving the initial points

Consider a point of (1) with $s_i>=T$.
Take $w=v_i$ and use its matching chart.
By (7) applied to the full sum for $H_S$,
the $i$ term disappearing, we have
$abs(R_0)<=n^C e^(-P)$. Applying the row
$L$ of page twelve after subtracting a
multiple of $C_j$ also gives
$
                 abs(q_i+w^3 E_0)<=n^C e^(-P) .
$
We used the lower bound on $norm(C_j)$
and the upper bounds on the row.

Set $eta$ to zero at fixed $s,w$, at a cost
of at most $n^C e^(-P)$ by the derivative
bounds after clearing. At fixed $w$ use
(14) to go to a nearby angular zero on this
chart. As in page twelve the zero is genuine,
and all exterior radicals are nonzero there.
We can choose any corresponding point on
the normalization. In all we have moved to
the curve of page nine, with *exactly the
same* $w$ and
$
                          lambda>=P/n^C .                    quad (15)
$
This follows from (10) and the polynomial
derivative bounds for $E_0$, using (2).

We also record the reverse use of (14).
On the curve at small nonzero $w$ in an
inner eighth, we have
$
                   abs(R_0 (s,0,0))<=n^C abs(w)^2 .
$
Thus the fixed zeros at $w=0$ confine the
angular variable when $abs(w)$ is very small.

#pagebreak()
= The radial domain

Take $K>=C ell^9$, and fix a regular
outer circle of radius
$
                      e^(-K/2)/2<r<e^(-K/2)
$
for the finite map to $w$. Write $Y$ for
the normalized curve over $abs(w)<=r$,
a compact, possibly disconnected bordered
Riemann surface, and put
$
                           x=log(r/abs(w)).
$
At $w=0$ put $x=+infinity$. We will use
$x$ also as a harmonic function off this
fiber. The estimates through page fifteen
use only the upper bound on $r$ and have
no dependence on the constant in $K$.

For use with (15) we will take $T>=4K$,
so that $s_i>=T$ implies $x>=1$ on transfer.
A packet on $Y$ will refer only to the
exterior roots. An open packet prescribes
an open half-plane through zero for each.
We also use windows with smaller angular
widths. A distance between two arguments
is taken modulo $2 pi$, using the shortest
distance.

There is a fixed power $H=n^C$ with the
following properties for $a>=H$.
+ In a packet with each angular tolerance
  at most $pi/3$, allowing one exterior
  root free, the $t$ values on $x>=a$ are
  covered by $n^C$ disks of radius
  $exp(-a/n^C)$.
+ Each connected component of $x>H$ on
  $Y$ has $t$ diameter at most $exp(-n)$.
  No packet is needed in this assertion.

#pagebreak()
= Two angular bounds

For the first assertion apply the last
paragraph of page fifteen and (14) at
$w=0$. On each angular disk the ordinary
exterior roots with prescribed windows
have at most one choice. Indeed the two
signs differ by almost $pi$ in angle even
at different points in that chart, by the
relative variation bound. The free sign
costs a factor two. In the third chart
leave the sign of $s$ free. Its whole disk
has been used, with $t$ holomorphic in
$s^2,w^2$. Thus each zero contributes an
exponentially small disk in $t$ by the
polynomial derivative bounds. This proves
the first assertion including $w=0$.

For the second, one can now simply use all
the signs. With no packet restriction there
are at most $n^C 2^(C n)$ disks, so their
total radii are below $exp(-2n)$ if $H$
was chosen with sufficiently large power.
Any connected set in the union has diameter
bounded by twice the sum of radii, by
projection onto a real axis. This proves
the assertion.

In particular on every component of $x>H$
the $z$ diameter is at most $exp(-n/2)$
by (5) for large $n$. The assertions on
diameters extend to the closure of each
such component. Only the size of $n$
required by these geometric estimates
will matter, with no regularity needed at
the level $x=H$.

#pagebreak()
= Area in a packet

Use any smooth conformal metric on $Y$
and write $dif A$ for its area. For every
packet $Pi$ as in the first assertion on
page sixteen,
$
 integral_Pi (1+x)^2 norm(grad t)^2 dif A <=n^C, \
 integral_Pi frac(norm(grad x)^2,(1+x)^2) dif A <=n^C .      quad (16)
$
Use the sum of the real coordinate energies
for a complex coordinate and omit $w=0$ in
the integrals.

For this, both $w$ and $t$ have at most
$n^C$ preimages in the packet at almost
every fixed value. Use page two of the #pc.
On a fixed $w$ slice the equation $R=0$ is
a scalar sum using exterior radicals on a
projective line with coordinate $t$. On
a fixed $t$ slice it has the same description
in $w$, by (5), (6). Each squared radical
and each coefficient after absorbing even
powers has bounded rational degree. Thus
the number of isolated zeros is polynomial
in each packet, and a free sign changes this
by at most a factor two using half-open
packets for that sign.

For $w$ all the zeros are isolated. For
$t$ exclude the constant values on any
constant components, since an identically
vanishing germ on a $t$ slice would give
such a component. The possible singular
points of the reduced curve cause no issue
for generic slices. They form a finite set
on the compact portion in use. This proves
the preimage bounds on the normalization.

#pagebreak()
= Weights at the inner end

Use the holomorphic area formula on the
nonconstant components. For the second
integral in (16) the integral on the
punctured $w$ disk is
$
                    2pi integral_0^infinity frac(dif x,(1+x)^2) .
$
For the first use (8) and the $t$ preimage
bound through $x=H$. On $a<=x<a+1$ for
integers $a>=H$, page sixteen gives an
area bound
$
                 n^C (a+2)^2 exp(-a/n^C)
$
for the weighted integral, by the same
preimage estimate. The sum is polynomial.
This proves (16), also after rounding $H$
up to an integer.

We need cutoffs for packets with a
uniform margin. For each list of central
angles $alpha=(alpha_l)$ on the exterior
roots choose a smooth $chi_alpha$ on
$Y$, valued in $[0,1]$, with these properties.

+ It equals one when every angle is within
  $pi/6$ of its indicated center.
+ Its support lies in the union of $n$
  packets with tolerances $pi/3$ allowing
  one free root as before.
+ It and its derivatives in $t,w$ through
  order two have polynomial bounds, read
  by composing local smooth functions of
  $t,w$ with the maps from $Y$.

The last point allows ambient derivatives
without any bound on the inverse of a
projection of the curve.

#pagebreak()
= Angular cutoffs

Choose $b=n^(-C)$ sufficiently small that
at most one exterior root has modulus below
$4b$ on $Y$, by page nine. For each label
take a smooth factor equal to one for
$abs(v_l)<=b$ or within the angular window
of tolerance $pi/6$. Make it zero when
$abs(v_l)>=2b$ and the angle differs from
the center by at least $pi/4$. For example
subtract from one a smooth radial cutoff
times a smooth angular cutoff, each between
zero and one. Take the product of these
factors. Each varying factor has
$abs(v_l)>=b$, so square root derivatives
cost only a polynomial by (5), (8). This
proves the required properties.

On each component of $x>H$,
$
                   "oscillation of " chi_alpha <=1/20        quad (17)
$
including its closure. Indeed the $G_l$
have exponentially small variation by page
seventeen. If the minimum modulus of a
root is below $b/2$, the corresponding factor
is one throughout. Otherwise the choice of
sign is consistent via near-one ratios by
connectedness and the variation is again
exponentially small. Polynomial derivative
costs and addition over the labels give (17).

In particular we may use (16) on the
supports of the cutoffs. For the Laplacian
and first derivatives we have there
$
 abs(Lap chi_alpha)+norm(grad chi_alpha)^2
           <=n^C (norm(grad t)^2+norm(grad w)^2)              quad (18)
$
since $t,w$ are holomorphic. We use the
Laplacian positive on subharmonic functions.

#pagebreak()
= Weighted boundary cost

Suppose $U$ on $Y$ is continuous with
$0<=U<=1$, vanishing at the boundary,
harmonic where $U<1$. For a regular level
$0<delta<1$ with $U<delta$ over $w=0$
we have
$
  integral_(U=delta) (x-1/50)_+ chi_alpha norm(grad U) dif s
                                                <=delta n^C . quad (19)
$
Here $dif s$ denotes arc length. We give
details so that neither the degree of the
whole cover nor a bound on the largest
value of $x$ on the level is needed.

Choose $J>2$ larger than this largest value.
Use a smooth function $p$ of $x$ equal to
$x$ on $1/50<=x<=J$, zero below $1/100$,
constant past $2J$, with
$
    0<=p<=2x, quad abs(p')<=C, \
    abs(p'')<=C quad (x<=1), quad
    abs(p'')<=C/J quad (x>=1).
$
Use fixed smooth cutoffs with rescaling at
the upper end. Put $phi=p(x) chi_alpha$,
smooth through $w=0$ and zero near the
outer boundary. Green's identity gives
$
 integral_(U=delta) phi norm(grad U) dif s
     = integral_Y (delta-U)_+ Lap phi dif A .
$
Indeed on $U<delta$ the inner boundary
normal points toward larger $U$, and
$delta-U$ vanishes there. On the level,
$phi$ dominates $(x-1/50)_+ chi_alpha$.
It suffices to check that $abs(Lap phi)$
has integral at most a polynomial.

#pagebreak()
= Estimating the Laplacian

In (18) we may integrate also
$(1+x)^2 norm(grad w)^2$ on the support
at polynomial cost. Use page eighteen
and the finite integral of this weight
in the $w$ plane. Thus the term from
$p Lap chi_alpha$ costs at most $n^C$ in
the integral of $abs(Lap phi)$. So does
the mixed term, using Cauchy–Schwarz with
weights $(1+x)^2$ and $(1+x)^(-2)$ in
(16), (18).

The remaining term at $J<=x<=2J$ costs
at most
$
       frac(C,J) integral_(J<=x<=2J, " supp " chi_alpha)
                                norm(grad x)^2 dif A<= n^C .
$
Use the polynomial preimage count for $w$
and integrate in logarithmic coordinates.
The same proof with a bounded second
derivative works on $1/100<=x<=1/50$.
These estimates absorb the union of $n$
packets in the cutoff support. They prove
(19), with a power independent of $U,delta$
and $J$.

The use of the support is essential here.
The level $U=delta$ can meet a large number
of components. Even a single $w$ fiber can
have many choices of exterior signs. We
will select a list of cutoffs by using a
small field estimate only on $U>=delta$.

#pagebreak()
= A radial set on the curve

We construct $U$ next. Choose the power $H$
in page sixteen once and for all. Fix
a large constant $B_0$ with
$
                          H n^(-B_0)<=1/100 .
$
For the #cc use failure exponent $B_0$,
size parameter $n+2$, and $K$ as in (2)
there, so $K<=C ell^9$ and $K$ can exceed
any needed fixed multiple of $ell$. Set
$T>=4K$ as on page sixteen. Fix
$
                       A_0=exp(ell^3) .
$
For now suppose with fixed $i,j,S$ and a
fixed closed input window of angular
tolerance $pi/8$ on the exterior roots
there are points on $Y$ with
$
       X<=x<=2X, quad lambda>=P/n^C, quad X>=1,               quad (20)
$
in this window, whose $x$ values have
length at least $exp(-A_0 X)$. Use the
power of (15) here. The coordinate $X$ is
a fixed real parameter, with no upper bound.
The set of these points is compact.

Choose a compact region $E$ with smooth
boundary on $Y$, containing them in its
interior, on which
$
             X/2<x<3X, quad lambda>=P/n^(C+1)
$
and all exterior roots lie in one common
open input packet. Use small neighborhoods
and a regular level of a smooth cutoff.
Thus $E$ is away from the outer boundary
and from $w=0$.

#pagebreak()
= The conductor potential

Let $U=1$ on $E$ and $U=0$ at the boundary
of $Y$, with $U$ harmonic in the complement
of $E$ in the interior. Use the ordinary
Dirichlet solution, including constant
solutions on components. This gives a
continuous function, smooth up to the
boundaries from the complement. Write
$
            mu=-Lap U, quad M=mu(Y)=integral_Y norm(grad U)^2 dif A
$
with the Laplacian interpreted as an interior
measure. It is positive and supported on
$partial E$ by the normal derivative, and
the mass identity follows by integration by
parts. We claim
$
                           M>=frac(c,(1+A_0)X) .             quad (21)
$
Project the potential to the $w$ disk using
the maximum over each fiber. The resulting
function $U_*$ is continuous up to the
boundary, zero there, with Dirichlet energy
at most $M$. Off the finite branch set this
follows from local inverse branches,
conformal invariance and the gradient formula
for a finite maximum. Across each exceptional
point the bounded function with square
integrable gradient has the same weak
derivatives, by integration around a
shrinking disk, whose boundary length tends
to zero. Near the outer boundary there are
no branch points.

On a compact subset of the $w$ disk where
$x$ covers a set of length $exp(-A_0 X)$ or
larger in $[X,2X]$, the maximum is one.
It is even one on a neighborhood of the
projection of the set in (20), by openness
of the map and the interior condition on $E$.

#pagebreak()
= Capacity from one coordinate

To prove (21) take a probability on this
compact projection with radial log marginal
equal to normalized length on its $x$ set
from (20). For instance lift finite atomic
approximations of normalized length, then
take a weakly converging subsequence.
In the unit coordinate $a=w/r$ the Green
kernel at $a,b$ is at most
$
            log frac(2,abs(a-b))
               <= C+2X+log^+ frac(1,abs(x_a-x_b)) ,
$
by the mean value bound on the exponential,
where $x_a=-log abs(a)$. The last logarithm
integrates to at most $C+A_0 X$ at fixed
$x_a$ by the bound $exp(A_0 X)$ on the
marginal density. Use the distribution
function of the positive logarithm.
Thus the Green energy of the probability
is at most $C (1+A_0)X$.

For detail smooth this probability on a
sufficiently small disk by a radial
nonnegative kernel of integral one. It is
still supported where $U_*=1$. Its Green
energy does not increase by the supermean
inequality in each variable. Write $V$
for the Green potential of the smooth
probability using log singularities of
unit weight. Then
$
  integral norm(grad V)^2 dif A<=2pi C(1+A_0)X, \
          integral grad U_* dot grad V dif A=2 pi
$
by integration by parts with zero boundary
values. Cauchy–Schwarz and the energy bound
of page twenty-four prove (21).

#pagebreak()
= A level for the winding theorem

Choose
$
             delta_*=exp(-C_1 ell^3), quad
                       delta_*<delta<2delta_*               quad (22)
$
with a regular level $delta$ of $U$. We
will take $C_1$ large after all the winding
and polynomial costs. By (15) and the choice
of $E$, comparison on $Y$ gives
$
                            lambda>=frac(P,n^(C+1)) U .
$
Indeed use superharmonicity, the inequality
on $E$ and nonnegativity on the outer
boundary. Thus if the constant in (2)
is sufficiently large after $C_1$, then
on $U>=delta$ we have
$
            lambda>=10(1+D)+100K+C ell .
$
This also holds with a smaller strict
margin in a neighborhood. In particular
$U<delta$ above $w=0$ by (10).

Put $Omega={U>delta}$. On its closure we
have $s_i>=K$, $G_j=0$, $norm(z)<=n^C$
and by (12)
$
                   dist(H_S,CC C_j)<exp(-D-20K) .
$
The closed surface here maps holomorphically
to the graph with the term of $j$ omitted,
with $w!=0$ and nonzero exterior radicals.
Thus (33) and the disk envelope of the #cc
are available in this region. Position
bounds can be enlarged once to apply that
result on a neighborhood. The threshold $K$
was chosen for these bounds. No term at
$j$ enters this test.

#pagebreak()
= Selecting angular windows

Specifically there is a subharmonic function
$0<=h<=1$ on a neighborhood of $overline(Omega)$
in the curve, with
$
                          h>=1-n^(-B_0) quad "on " E ,
$
vanishing off a common list of at most
$
                              exp(C_2 ell^3)                 quad (23)
$
windows of tolerance $pi/6$ on the exterior
roots. Use the plurisubharmonic function
on the graph supplied by pages four,
forty-one and forty-five of the #cc and
pull it back along the holomorphic map.
The constant $C_2$ can depend on $B_0$.

Here we use that result with all exterior
labels tested. It also applies with the
omissions in $S$, using $n$ as the upper
bound on list size in that proof. Indeed
on the exact cone the conic geometry and
angular separations are inherited, the
scalar packet count on page forty-two
there uses at most $n$ terms, and the
single moving pole has nonzero residue
at every trial. The subsequent scalar
count, parity trials and angular tree
use only these upper bounds and the
number of available labels. If there are
fewer labels than the trial count $k$
of that proof one can simply record all
their angles to fixed precision, using
$exp(O(k))$ windows and $h=1$. Thus no
size condition relative to the smaller
number of retained terms is required.

Let $chi$ be the maximum of the cutoffs on
page twenty, one per window in (23). We
have $chi=1$ wherever $h>0$ and (17) for
$chi$ as well.

#pagebreak()
= Protecting the weight

Let $b_0$ be harmonic on $Omega$ with
continuous boundary values
$
                   x(1-min(1,2chi)) .
$
By compactness away from $w=0$ we have
$0<=b_0<=x$ there and on its closure.
We claim
$
                            b_0<=1/100 quad "on " E .         quad (24)
$
The upper bound on $x$ in (12) could be
very large. It will only matter that $x$
is harmonic in this comparison.

Remove the relatively closed set
$
                 {x<=H, quad chi<=3/4}
$
from $Omega$. On any component of the
remainder meeting $E$, each point in its
closure with $x>H$ has $chi>=1/2$. To
see this take first an interior point
and connect it to $E$ inside the component.
If the path stays in $x>H$, apply (17)
from the endpoint in $E$. Otherwise apply
(17) from the first point at $x=H$, where
$chi>3/4$. The assertion extends to the
closure by continuity.

On the removed set $h=0$, so
$b_0<=H(1-h)$ there. On the outer boundary
of this component in $partial Omega$ we
have $b_0=0$ at $x>H$. At $x<=H$, if the
boundary value of $b_0$ is positive then
$chi<1/2$, so again $h=0$ there. Comparison
with the superharmonic function $H(1-h)$
therefore gives $b_0<=H(1-h)$ throughout
the component, using upper semicontinuity
of $h$. This proves (24) by the choice of
$B_0$, even for a start at very large $x$.

#pagebreak()
= Comparing the fluxes

For harmonic $b$ continuous on
$overline(Omega)$ we have
$
   integral_(partial Omega) b norm(grad U) dif s
                                    = integral_E b dif mu . quad (25)
$
Use Green's identity on $U-delta$ with
source $mu$, or integrate separately inside
and outside $E$. The formula extends from
smooth boundary data by uniform approximation
on the regular level. A component of $Omega$
cannot be closed without boundary, since
every component of $Y$ meets the outer
circle where $U=0$.

Take $b=x-b_0-1/50$. By (24) and the lower
bound $x>X/2$ on $E$ we get
$
  integral_(partial Omega) b norm(grad U) dif s
                       >= X M/3>=frac(c,1+A_0) .
$
On the boundary of $Omega$ we have
$
       b<= (x-1/50)_+ min(1,2chi)
                     <= 2 sum_alpha (x-1/50)_+ chi_alpha .
$
Apply (19) to each of these cutoffs. The
resulting upper bound is
$
                        2 delta n^C exp(C_2 ell^3) .
$
Since $A_0=exp(ell^3)$, this contradicts
the lower bound for all large $n$ on taking
$C_1>C_2+3$ in (22). In particular neither
$X$ nor $D$ enters the choice of $C_1$.

Thus the supposition on page twenty-three
about the log radii in one input window
is false.

#pagebreak()
= Summing the lengths

Cover each root circle by a bounded number
of closed windows of tolerance $pi/8$.
For any fixed choices of $i,j,S$ and these
windows, sum the resulting bounds
$
                             exp(-A_0 X)
$
over $X=1,2,4,...$ for (20). The total
is at most $2 exp(-A_0)$. In fact by
$T>=4K$ the transfer in (15) uses only
$x>=K$ for large $n$, since
$
                    s_i=2x-2log r .
$
We may therefore start at the last dyadic
number below $K$, at least $K/2$. This
gives total length in $s_i$ at most
$4 exp(-A_0 K/2)$ by the same summation.

There are at most $exp(C n)$ choices of
pairs, lists and input windows together.
The assignment to windows is made *after*
moving to the curve, so every point is
included by (15). The sum proves (3).

In order of choices we used the geometric
powers, $H$, the failure exponent $B_0$,
then $K$ and the winding cost in (23).
The choices of $C_1$ and the two constants
in (2) can now be made uniformly. In
particular the conclusion is independent
of any strength at $j$.

#pagebreak()
= Use for a first contact

For example on the full Coulomb graph
with all radicals nonzero take $D$ bounding
every $D_l$ except $D_j$. On a continuous
motion with
$
                   s_j>=P, quad norm(H)<=e^(-2P)
$
and (2), each $i!=1,j$ has a missing
intermediate value in $[T,T+1]$. Indeed
use (1) with $S$ all labels except $j$,
by the polynomial position bound of the
#pa, after scaling as on page five if
necessary. Thus any $s_i$ starting below
$T$ stays below $T+1$. This statement
applies without an active contribution at
the first contact.

One can use exactly the same conclusion in
the sign and Green applications on pages
twenty-five through twenty-nine of the #pt.
Replace the missing-level hypotheses there
by (2) here for each tested label, retaining
the other conditions on the start, motion
and size of the first depth. For instance
with every other depth initially below $T$
and with $s_j-P$ on the component bounded
by twice its positive value at launch,
there is an exit in a list of $exp(o(n))$
packets with probability at least $1/4$
when $T=C ell^9$ as above. Indeed one step
in the #pt suffices. By the maximum
principle the harmonic depth excess cannot
reach twice its launch value in the interior.

The comparison at the single level (22)
protected all the exterior signs at once.
This does not give a first threshold using
only $1+D_i$ in place of $1+D$, nor a
polynomial coefficient at the logarithmic
second threshold. We have not proved a
count for arbitrary charges from the
radial estimate alone.
