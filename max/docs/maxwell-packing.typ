#set document(title: "Packing positive Coulomb equilibria")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let lean(file, names) = link("../proofs/Max/Hypotheses/PolyMax/" + file + ".lean", raw(names))
#let area = math.cal("H")

= Packing positive Coulomb equilibria

Take $N>=2$ distinct sites $p_i$ in $RR^3$, with fixed positive
strengths $q_i$. Away from the sites put
$
 d_i=norm(x-p_i), quad d=min_i d_i, quad V=sum_i frac(q_i,d_i),
    quad F=-nabla V, \
 S=sum_i frac(q_i,d_i^3), quad D=sqrt(V/S).
$
Thus $D^2$ is the mean of $d_i^2$ with weights $q_i/d_i^3$, so
$d<=D$. Let $Z$ be any finite set of zeros of $F$. Choose arbitrary
pairwise disjoint open balls $B(x,r_x)$ with centers $x in Z$ and
$0<r_x<=d(x)/2$.

*Theorem (paper proof).* With an absolute constant,
$
  sum_(x in Z) frac(r_x^2,D(x)^2)
   <= C N^2 frac((log log(3+N))^4,(log(3+N))^3). quad (1)
$
The estimate is $o(N^2)$. There is no hypothesis on the derivatives
at the equilibria, on isolation, or on ratios of charges or distances.
For instance the number of selected balls with $r_x>=epsilon D(x)$
is bounded by the right side divided by $epsilon^2$.

== Organization

Pages two through four prove a simpler $O(N^2)$ estimate. A nodal
area bound gives a local packing law. A distance gap among the
sites controls its weight, and a nested sequence of finite nets
sums those weights across all scales. This removes the derivative
variation condition of #raw("maxwell-rays.typ").

The improvement in (1) uses harmonic continuation along short
paths avoiding clusters of sites. It uses the fixed strengths
between the root neighborhoods. We also give a weaker polynomial
bound using only ball means, doubling and line counts, avoiding the
deep nodal area lower bound. Small values of $r_x/D(x)$ remain an
obstruction to an unweighted count. The last page treats mixed signs.

#pagebreak()
= Local packing from a harmonic component

If the selected balls in a subfamily are contained in a ball of
radius $R$, then
$
   sum r_x^2 <= C N R^2 . quad (2)
$
For this local assertion arbitrary nonzero signed strengths also
work, with $d$ and the disjointness condition unchanged.

Take $u=b dot F$ with $b=(1,1,1)$. This is harmonic off the sites.
It is nonzero as an analytic function on the connected punctured
space by dominance near a pole. Its nodal set $E$ off the sites
has area at least $c r_x^2$ in each selected ball by
#link("https://sites.math.washington.edu/~blwilson/Nodal/LogunovYauconjecture.pdf#page=3")[Logunov,
Theorem 1.2], applied on the rescaled Euclidean unit ball. Here and
below area means $area^2$.

There is also an upper bound for $E$ in the enclosing ball.
For almost every line parallel to a coordinate axis the function
on the line is nonzero as a function. Indeed the ambient analytic
zero set has volume zero. In a line coordinate $t$ the scalar is a
linear combination of
$
   R_i^(-3/2), quad (t-a_i) R_i^(-3/2), quad
   R_i=(t-a_i)^2+b_i^2,
$
where $a_i$ is the axial projection and $b_i$ the perpendicular
distance of the site. Combine identical profiles. By
#link("https://arxiv.org/pdf/2609.00336#page=2")[Oliveira, Theorem 2]
with exponent one, any nonzero such combination has at most
$2N-1$ distinct zeros off the sites.

The set $E$ is countably covered by smooth surface charts. At a
point of order $j$ some derivative of order $j-1$ vanishes with
nonzero differential. Use its regular zero surface, taking a
countable atlas for each derivative. In particular $E$ has volume
zero. Partition into disjoint measurable chart pieces. At a unit
normal $n$ the three orthogonal projections onto coordinate planes
have area factors $abs(n_i)$ summing to at least one. By the
#link("https://lwmath.github.io/files/Simon_GMT.pdf#page=71")[area formula],
area in the enclosing ball is at most $3 pi R^(2)(2N-1)$. Summing
the lower bounds proves (2).

#pagebreak()
= A finite metric estimate

Let $P$ be the site set. In fact the next lemma applies to any
nonempty finite metric set. Use decreasing subsets $P_k subset.eq P$
for integer $k$, with pairwise distances strictly greater than
$2^k$ within $P_k$ and with every site at distance strictly less
than $2 dot 2^k$ from $P_k$. Start with all sites below the minimum
separation, then at each step take a maximal separated subset of
the preceding one. The strict covering bound follows by summing the
finite geometric series of displacements.

For $p in P_k$ let $L(k,p)$ be the least distance from $p$ to any
site strictly farther than $2^k$. Skip pairs for which none exists.
For each fixed $j>=0$ there are at most $10(N-1)$ pairs satisfying
$
   2^(k+j) <= L(k,p) < 2^(k+j+1) . quad (3)
$
In particular $sum_(k,p) 2^k/L(k,p)<=20(N-1)$.

*Proof.* Write $l=k+j$ and $T=2^l$. Project $p$ and a minimizing
site $q$ to representatives $p',q'$ in $P_(l-2)$ within $T/2$.
These are distinct with mutual distance less than $3T$. For fixed
$k,l$ the map $p mapsto p'$ on the indicated pairs is injective.
Coincident images would give distance less than $T$, hence at most
$2^k$ by the defining gap, contrary to separation.

Every such $p'$ either disappears by level $l+3$ or has a neighbor
within $3T$ which disappears. Survivors have pairwise distances
greater than $8T$, so each disappearing point can serve at most one
survivor. Thus the count at these $k,l$ is at most
$
   2 abs(P_(l-2) without P_(l+3)).
$
Summing over $l$ counts each disappearing site five times and one
site survives forever. This proves (3). Multiplication by $2^(-j)$
and summation gives the stated weighted estimate.

The net construction, weighted estimate and fixed-gap count are in
#lean("Packing/Net/Basic", "Packing.exists_net"),
#lean("Packing/Net/Weighted", "Packing.Net.weighted") and
#lean("Packing/Net/Bins", "Packing.Net.bin_card").

#pagebreak()
= Positivity and a distance gap

Suppose a root $x$ and a site $p$ satisfy $d(x)>=2s$ and
$norm(x-p)<6s$. Let $L$ be the first site distance from $p$
strictly larger than $s$. Then such a distance exists and
$
   frac(s^2,D(x)^2) <= 2 s/L . quad (4)
$
Use probabilities $lambda_i=q_i/(S d_i^3)$. At a root we have
$sum_i lambda_i p_i=x$. Write $a=norm(x-p)$ and $t_i=norm(p_i-p)$.
The triangle inequality and the variance identity give
$
   sum_i lambda_i t_i >= a, quad
   sum_i lambda_i t_i^2 = D^2+a^2 .
$
Since $a>=2s$, some $t_i>s$. For each site $t_i^2>=L(t_i-s)$,
hence $L(a-s)<=D^2+a^2$. Now $2s<=a<=6s$ implies
$a^2+4s^2<=8s(a-s)$ by expanding $(a-2s)(a-6s)<=0$.
Thus
$
    frac(D^2+a^2,D^2) <= 1+frac(a^2,4s^2) <= frac(2(a-s),s)
$
using $D>=2s$. This proves (4).

== Summing the local law

Assign each root to scale $s=2^k$ with $2s<=d(x)<4s$, and to
$p in P_k$ within $2s$ of a nearest site. The balls for this pair
lie in $B(p,8s)$. By (2) and (4) their total weight $sum r_x^2/D(x)^2$
is at most $C N s/L(k,p)$. This proves the $O(N^2)$ estimate.

We also have, for $T>=2$,
$
    sum_(x in Z : d(x)<D(x)/sqrt(T)) frac(r_x^2,D(x)^2)
      <= C N^2 frac(log T,T). quad (5)
$
Indeed $s^2/D(x)^2<=1/T$ here. Apply (2) and (3), summing
$min(1/T,2 dot 2^(-j))$ over $j>=0$. There are $O(log T)$ terms
before the geometric tail, which costs $O(1/T)$.

In Lean #lean("Packing/Coulomb/Gap", "Packing.distance_gap") gives
(4), and #lean("Packing/Coulomb/Reduction", "Packing.Selection.quadratic")
gives the quadratic reduction conditional on the local bound.


#pagebreak()
= Regrouping by the effective distance

Fix $T$ larger than an absolute constant. We will prove
$
 sum_(x in Z) frac(r_x^2,D(x)^2)
   <= C N^2 frac(log T,T) + N exp(C T^(1/3) log T). quad (6)
$
The parameter $T$ may depend on $N$. In particular we need
uniformity in all other features of the configuration.

Set aside (5). Regroup the remaining roots by a new scale $s=2^k$
with
$
     s<=D(x)<2s, quad d(x)>=D(x)/sqrt(T).
$
Choose $p in P_k$ within $2s$ of a nearest site. Thus
$norm(x-p)<4s$, $r_x<s$ and the balls lie in $B(p,5s)$.
By (2) a group contributes at most $C N$ to (6).

Take $J=ceil(6 log_2 T)$ and consider the finer representatives
$
   A(k,p)=P_(k-J) ∩ B(p,16s).
$
Call a group large if $abs(A(k,p))>T$. There are at most
$C N (log T)/T$ large groups. Indeed at most one of these
representatives survives to $P_(k+6)$ by separation. At a given
scale a representative is counted for only a bounded number of
centers $p$, since their disjoint balls of radius $s/2$ all lie
in a ball of radius $17s$ about it. Summing the sizes of
$P_(k-J) without P_(k+6)$ over $k$ counts each disappearance
$J+6$ times. This proves the bound for large groups and pays for
their contribution in the first term of (6).

A small group can still have arbitrarily many sites in its vicinity.
Each is close to one of at most $T$ representatives. Positivity
will force a substantial change in potential near one such cluster.
A path from $x$ to this change will give quantitative control at $x$.

#pagebreak()
= Counting groups and finding a change in potential

The total number of nonempty groups is at most
$C T^(3/2) N log T$. We give the argument also for groups having
just one local representative. For any root in the group use
(4) at a nearest site $a$ with radius parameter $d(x)/2$.
There exists another site $b$ satisfying
$
   s/(2 sqrt(T)) <= d(x)/2 < norm(a-b)
      <= frac(4 D(x)^2,d(x)) <= 8 sqrt(T) s .
$
Project both sites to $P_(k-J)$. The two representatives are
distinct since each displacement is less than $2T^(-6)s$.
At least one disappears by level $k+H$ with
$H=ceil(log_(2)(16 sqrt(T)))$. Both lie within $16 sqrt(T)s$ of $p$.
The same disjoint-ball argument now costs $O(T^(3/2))$ centers
per disappearance at a given scale, and the sum over $k$ costs
$J+H=O(log T)$. This proves the count.

== Normalizing at a root in a small group

Translate $x$ to zero and scale $s$ to one. Divide the potential
by its initial value at $x$ and denote the rescaled quantities by
the same letters. Equivalently divide the original strengths by
$s V(x)$ in the scaled coordinates. We have
$
  V(0)=1, quad S(0)>1/4, quad d(0)>=T^(-1/2), quad norm(p)<4.
$
The sites at distance at most four from zero contribute more
than $3/16$ to $S(0)$ since the others contribute at most $1/16$.
Their total charge exceeds $(3/16)T^(-3/2)$.
Assign them to representatives within $2T^(-6)$ in $A=A(k,p)$.
Some representative $a$ therefore has assigned charge at least
$(3/16) T^(-5/2)$.

Take $r_0=T^(-5/2)/100$. Everywhere in $B(a,r_0)$ off the sites
we have $V>=2$, by the contribution of this cluster alone for
large $T$. We have $norm(a)<=4+2T^(-6)$, so the target ball lies
in $B(0,5)$.

#pagebreak()
= A short path avoiding many small balls

Use the capped distance
$
   h(w)=min(1,"dist"(w,A)).
$
On $B(0,5)$ we have $d(w)>=h(w)-2T^(-6)$.
Indeed any site within distance one of this ball has a fine
representative in $B(p,16)$.

There exists a path made of two straight segments from zero to
some $y in B(a,r_0)$ with
$
   integral frac(dif l,h) <= C T^(1/3) log T, quad
   integral frac(dif l,h^2) <= C T^(19/6), quad (7)
$
where $l$ is arclength. Take $y$ uniform in that ball, independently
of an intermediate point $z$ uniform in $B(0,5)$.

For a random point $w$ with density bounded by $C R^(-3)$ we have
$
  "Prob"(h(w)<u)<=min(1,C' T u^3/R^3) quad (0<u<1).
$
Integrating the tail gives
$
   "E"[h(w)^(-j)]<= 1+C'' T^(j/3) R^(-j) quad (j=1,2),
$
by splitting at $u=R/(C' T)^(1/3)$ when this is below one.
The power three from the volume of the small balls is essential.

Parametrize each segment on $[0,1]$, at speed bounded by ten.
At $w=t z$ one can use $R=5t$. For $t<=1/(20 sqrt(T))$ instead
use $h(w)>=1/(4 sqrt(T))$ by the initial clearance. At
$w=(1-t)z+t y$, conditioning on one variable at a time permits
$
   R=max(5(1-t),r_0 t).
$
The integrals of $1/R$ and $1/R^2$ here are respectively
$O(log(1/r_0))$ and $O(1/r_0)$, by splitting at $1/2$ and then
at $1-r_0$. Thus the expectations of the two path integrals
are bounded as in (7), since $T^(2/3)/r_0=100 T^(19/6)$.
Markov's inequality with factor three gives one path satisfying
both inequalities, with enlarged constants.

#pagebreak()
= Propagation along the path

Since $h$ is 1-Lipschitz, (7) bounds $1/h$ everywhere along this
path by
$
     1/h(0) + integral frac(dif l,h^2) <= C T^(19/6) .
$
Apply the inequality first before a possible hit of $A$ to rule out
such a hit. In particular $d>=h/2$ on the path for large $T$. This
use of the second moment allows a polynomial resolution $T^(-6)$
in the preceding net count.

At a path point $w$ use radius $r=h(w)/100$. The enlarged ball of
radius $16r$ stays at distance at least $h(w)/4$ from all sites.
On this ball positivity and the triangle inequality give
$
   V(v) <= sum_i frac(q_i,d_(i)(0)) (1+frac(norm(v),d(v)))
        <= C T^4 .
$
Here $norm(v)<=6$ and $V(0)=1$.

== A three-ball estimate

For real harmonic $u$ on a neighborhood of a closed ball of radius
$16r$, write $M(r)$ for its maximum absolute value on the concentric
closed ball of radius $r$. Then
$
   M(2r)<=3 sqrt(M(r) M(16r)). quad (8)
$
Indeed let $A(t)$ be the root mean square on the concentric ball
of radius $t$. The
#link("https://www.axler.net/HFT.pdf#page=106")[homogeneous harmonic expansion]
gives $A(t)^2=sum_j c_j t^(2j)$ with nonnegative coefficients.
Different homogeneous degrees are orthogonal on spheres by Green's
identity, since the normal derivatives on the unit sphere are the
degrees times the values. Integration in radius preserves the
orthogonality. Cauchy–Schwarz gives
$A(4r)^2<=A(r)A(16r)$. Ball means of $u$ on radius $2r$ around
points in the radius $2r$ ball give $M(2r)<=sqrt(8) A(4r)$.
This proves (8).


#pagebreak()
= From the distant change to four nearby values

Put $lambda=1/(1000 sqrt(T))$ and $B_T=T^(1/3) log T$.
Starting with radius $lambda$ at zero, double the radius, shortening
the last step if needed, until reaching $h(0)/100$. This costs
$O(log T)$ steps. Then proceed along the path in steps of arclength
$r/2$ with current radius $r=h(w)/100$, shortening the final step.
The next ball of its prescribed radius lies inside the current
doubled ball since $h$ is 1-Lipschitz. Every full step costs at
least a fixed positive amount of $integral frac(dif l,h)$. Thus there are
$O(B_T)$ steps in all. The positive minimum of $h$ guarantees
termination.

Apply (8) to $u=V-1$. If $M_i$ denotes the maximum on the $i$-th
ball and $W>=1$ bounds $abs(u)$ on every enlarged ball, then
$
      M_(i+1)/(9W)<=sqrt(M_i/(9W)).
$
Here $W=C T^4$ suffices. At the last ball $M_i>=1$, since
$V(y)>=2$. Iterating backward gives
$
   log(frac(9W,M_0)) <= 2^(C B_T) log(9W) <= exp(C' B_T).
$
Integration along a radius in the first ball, using $V(0)=1$,
now gives a Cartesian component $f$ of $F$ with
$
   abs(f(v))>=exp(-exp(C B_T)) quad "at some " norm(v)<=lambda .
$

== Anchors for radial projection

Let $e_1,e_2,e_3$ denote the coordinate unit vectors. In each
ball of radius $lambda/100$ centered at one of
$0,3 lambda e_1,3 lambda e_2,3 lambda e_3$, choose an anchor $a_j$
with the same lower bound on $abs(f(a_j))$, enlarging $C$.
Indeed repeat (8) for $f$ on a chain of balls of this small radius
starting at the specified center and ending at $v$, with steps of
at most half the radius. The number of steps is absolutely bounded.
On $B(0,10 lambda)$ we have $norm(F)<=4 sqrt(T)$ by the initial
clearance and $V(0)=1$. This proves the bound at all four anchors.

#pagebreak()
= Area near a root of a small group

Along any real unit direction $e$ from any anchor $a_j$, the
function $z mapsto f(a_j+z e)$ has a holomorphic extension to
$abs(z)<=12 lambda$ with modulus at most $C sqrt(T)$. Indeed the
squared distance polynomial is
$
  d_(i)(a_j)^2 + 2 z (a_j-p_i) dot e + z^2 .
$
The last two terms have combined modulus less than half the first
by $d_(i)(0)>=1000 lambda$ and $norm(a_j)<=4 lambda$. Use the
branch positive on the real interval. Each field summand is then
bounded by $C frac(q_i,d_(i)(0)^2)$ and the sum by $C sqrt(T) V(0)$.

Since the center value has the lower bound on page nine, the number
of zeros at $abs(z)<=6 lambda$ is at most $exp(C B_T)$.
Indeed, rescale to the unit disk and divide out one factor
$(z-alpha)/(1-overline(alpha) z)$ for each zero $alpha$ in the
half disk, counted with multiplicity. Boundary values keep the
same modulus, and every factor has modulus at most half at zero.
The maximum modulus principle gives the claim.

Apply radial projection to the nodal set of $f$ in $B(0,2 lambda)$
from each of the four anchors. At a point $w$ with chart normal $n$
the area factor to the unit sphere is
$
    frac(abs(n dot (w-a_j)),norm(w-a_j)^3).
$
Indeed orthogonal projection to the plane perpendicular to the
viewing direction costs its absolute inner product with $n$, and
the remaining scale is inverse distance in each tangent direction.
No anchor is a zero. Each fiber has at most $exp(C B_T)$ points by
the line calculation.

For some coordinate $i$ we have $abs(n_i)>=1/sqrt(3)$, so the
anchor pair near zero and $3 lambda e_i$ has projected separation
along $n$ exceeding $lambda$. All distances in the denominator
are less than $6 lambda$. Thus the sum of the four factors is at
least $c/lambda^2$. By the area formula the nodal area is bounded
by $lambda^2 exp(C B_T)$.

#pagebreak()
= Completing the logarithmic improvement

Stay in the normalization of pages six through ten for one small
group. All its root centers lie within distance four of the group
center $p$ in these units. Choose a maximal $lambda$-separated
subset of its root centers, of cardinality $O(lambda^(-3))$ by
disjoint balls of half the separation radius. Assign each root to
a chosen center at distance at most $lambda$.

At each chosen center repeat the preceding argument. It is valid
there with the same spatial unit, translating the origin again
and dividing all strengths by the same positive constant to set
the potential there to one. The representative set is merely
translated. The chosen component $f$ can depend on the center.

Clip the radii assigned to it at $lambda$. These disjoint smaller
balls lie in its radius $2 lambda$ ball, and $f$ vanishes at their
centers. By Logunov's lower bound and the last area estimate,
$
    sum min(r_x,lambda)^2 <= C lambda^2 exp(C B_T)
$
in the scaled units for these assigned roots. Since $r_x<=1$
and $D(x)>=1$, the contribution of the assigned roots to (6)
is at most $C exp(C B_T)$. Summing over the chosen centers costs
$O(T^(3/2))$, absorbed into the exponential. By the group count
on page six the total from all small groups is at most
$N exp(C' B_T)$. Combining this with (5) and the estimate for
large groups proves (6).

== Choice of parameter

For large $N$ put
$
    T=c_0 (frac(log N,log log N))^3 .
$
Choose $c_0>0$ sufficiently small in terms of the absolute constant
in (6). Then $C B_T<=(log N)/2$, so the second term costs at most
$N^(3/2)$. The factor $(log T)/T$ in the first term is
$O((log log N)^4/(log N)^3)$. This proves (1) for large $N$.
Increasing the constant using the simpler quadratic estimate covers
the remaining $N$.


#pagebreak()
= A weaker argument using only ball means

We give a separate route to $O(N^3)$ for the weighted sum.
It uses the same finite metric argument, replacing (2) by
$
   sum r_x^2 <= C N^2 R^2 . quad (9)
$
This avoids the nodal area theorem, surface charts and the area
formula. Take positive strengths and the component $u=(1,1,1) dot F$.
On every coordinate-parallel line the expansion at positive infinity
has nonzero leading term $(sum_i q_i)/t^2$, so the line bound on
page two applies to every one of these lines, even lines with sites.

Fix a selected ball of radius $r$ and translate its center to zero.
For $s in [r/8,r/4]$ let $Q(s)=[-s,s]^3$ and let $M_(+)(s),M_(-)(s)$
be the maxima on $Q(s)$ of $u,-u$ respectively. They are positive
by the ball mean identity and nonvanishing as a function. Each is
attained on the boundary by the maximum principle.

For either sign write $v=plus.minus u$, $M(s)=max_(Q(s)) v$.
Then
$
  max_(norm(y)<=r/16) abs(v(y)) <= 7 M(r/8) .
$
Indeed $M(r/8)-v$ is nonnegative on the ball of radius $r/8$.
Its average there is $M(r/8)$. A ball of half the radius centered
at such a $y$ lies inside, so its average is at most eight times
that amount. This gives the required lower bound on $v(y)$.

The Lean theorem
#lean("Angular", "Angular.component_bound") controls each doubling
of the radius by $2^(132N)$ when four times the smaller radius
is at most the initial site distance. Double three times from
$r/16$ to $r/2$. Since $Q(r/4)$ lies inside this last ball,
$
   M(r/4) <= 2^(399 N) M(r/8)
$
for each sign. This comparison works even if the two maxima
are of very different sizes.

#pagebreak()
= Many shells with both signs

Split $[r/8,r/4]$ into $1600N$ equal intervals of length
$w=r/(12800 N)$. At least $800 N$ of them satisfy
$
   M_(+)(s+w)<=2 M_(+)(s), quad M_(-)(s+w)<=2 M_(-)(s)
$
where $s$ is the left endpoint. Indeed each sign fails on fewer
than $400N$ intervals by monotonicity and the last doubling estimate.

For one such interval let $y$ be a point attaining a chosen maximum
$M(s)$ on the boundary of $Q(s)$. On the radius $w$ ball about $y$,
the function $2M(s)-v$ is nonnegative with average $M(s)$.
At any point within $w/8$ of $y$ its value is at most
$(8/7)^3 M(s)<2M(s)$, by taking a ball of radius $7w/8$ there.
Thus $v$ is positive throughout the smaller ball. We have obtained
opposite signs stable under small translations near two points of
the same cube boundary.

Join the points by at most seven coordinate-parallel segments
on that boundary. From each point one may go to an incident vertex
by at most two segments within a face, then join the vertices by
at most three edges. Consider the closed shell
$
     s-w/32 <= norm(z)_infinity <= s+w/32 .
$
The shells are disjoint over these intervals. All lie strictly
inside the original ball, so shells from different selected balls
are also disjoint.

== One lattice across the entire family

Choose a single lattice spacing $h>0$ less than $w/128$ for every
ball of the finite family. In the original common coordinates round
each vertex of the path to the nearest lattice point coordinate by
coordinate with consistent ties. This preserves the segment directions,
allowing collapses. Translate by lattice vectors with each coordinate
in $[-w/64,w/64]$. Each resulting path stays in the indicated shell
and retains the opposite endpoint signs. Indeed every point moves
by less than $w/32$ per coordinate, hence less than $w/8$ in Euclidean
distance.

#pagebreak()
= Counting the translated paths

There are $K^3$ translations for this shell, with $K>=c w/h$.
Each translated path crosses a zero by continuity. A given segment
can lie on a given lattice line of its direction for at most $K$
translations, since the two transverse coordinates of the translation
are fixed. For a collapsed segment retain its original direction.
Thus at least $K^2/7$ distinct coordinate-parallel lattice lines meet
a zero in this shell.

For one selected ball, summing over its good shells gives at least
$
     c N (w/h)^2 = c' frac(r^2,N h^2)
$
incidences between lines and shells containing a zero on that line.
In an enclosing ball of radius $R$ there are at most $C (R/h)^2$
such lines. Each has at most $2N-1$ incidences, since the shells
are disjoint. This proves (9), and the summation on page four now
gives the $O(N^3)$ weighted bound. The argument also works with any
uniform bound on the number of line zeros, replacing one factor $N$
by that bound.

== Limits and examples

Two positive sites at $0,1$ on an axis with strengths
$epsilon^2,1$ give a root at $epsilon/(1+epsilon)$. For
$0<epsilon<1$ its ratio $d/D$ is $sqrt(epsilon)$. Thus the first
loss in (5) concerns roots which need not have any nearby companion.

For a different loss, even when $d$ and $D$ stay comparable to one,
roots can approach each other. Use the three sites and strengths
in #raw("maxwell-curvature.typ"), in the section on a short interval.
The two nearby roots have separation $O(sqrt(epsilon))$ while both
distance quantities tend to one. Any disjoint balls at both roots
then have vanishing weight.

There are examples of total weight at least $c N$. Take pairs of
unit strengths at distance two in each pair and move their midpoints
arbitrarily far apart for each fixed number of pairs. Near each
midpoint the field converges in $C^1$ to the two-site field, with
invertible derivative at its zero. A nearby zero persists with
$D,d -> 1$. Radius $1/4$ works for each. The optimal growth between
this lower example and (1) is left open.


#pagebreak()
= Mixed signs with a cancellation parameter

Take distinct sites and real strengths, at least one nonzero. For any
selection on page one use the signed field and write
$
  S_0=sum_i frac(abs(q_i),d_i^3), quad
  D_0^2=frac(sum_i abs(q_i)/d_i,S_0), quad
  kappa=frac(abs(sum_i q_i/d_i^3),S_0), quad w_x=frac(r_x^2,D_0^2).
$
Here $0<=kappa<=1$ and $D_0>=d$. Write $B$ for the local constant in
$sum r_x^2<=B R^2$ and $A=320 B (N-1)$. For $0<eta<=1$ and $alpha>0$,
$
 sum_(x in Z : kappa(x)>=eta) w_x <= A (4+log_(2)(1/eta)), quad
 sum_(x in Z) kappa(x)^alpha w_x <= A (3+frac(1,1-2^(-alpha))).
$
The paper proof of (2) gives $B=O(N)$, hence quadratic dependence
on $N$. The Lean theorems #lean("Packing/Signed", "Selection.signed_log, signed_power")
give cubic dependence. They use #lean("Packing/Rotation", "signed_local")
with $B=203843174400 N (2N-1)$.

*Proof.* First restrict to $kappa>=2^(-m)$, $m in NN$. As on page four
choose $T=2^l$ with $2T<=d<4T$ and $p in P_l$ within $2T$ of a nearest
site. Nesting gives $p in P_k$ for $k=l-m$. Put $s=2^k$,
$u=norm(x-p)/(2T) in [1,3]$, $t_i=norm(p_i-p)$ and
$lambda_i=abs(q_i)/(S_0 d_i^3)$. The equilibrium equation gives
$
 sum_i lambda_i t_i >= norm(sum_i frac(q_i (p_i-p),S_0 d_i^3))
   = 2 T kappa u >= 2 s u .
$
Thus $L=L(k,p)$ exists. Since $t_i^2>=L(t_i-s)$ and $t_i<=(1+u)d_i$,
$
 s L (2u-1) <= sum_i lambda_i t_i^2 <= (1+u)^2 D_0^2 <= 4(2u-1)D_0^2 .
$
Hence $s L<=4D_0^2$. The balls for this pair lie in $B(p,8T)$.
Using $D_0>=2T$, their total weight is at most
$64B min(1/4,4 dot 2^(2m) s/L)$. By (3) there are at most $10(N-1)$
pairs per bin $j$, with $s/L<=2^(-j)$. Use the cap for $j<2m+5$,
then the geometric tail. This gives $A(m+3)$.

Choose $m=ceil(log_(2)(1/eta))$ for the first estimate. For the second,
put $rho=2^(-alpha)$. The drop in $min(kappa^alpha,rho^m)$ from $m$
to $m+1$ is at most $(1-rho)rho^m$ and vanishes below
$kappa=2^(-m-1)$. Thus the sum is bounded by
$sum_(m>=0) (1-rho)rho^m A(m+4)=A(3+1/(1-rho))$.

The restriction matters. Alternating unit signs on a horizontal
square inscribed in the unit circle give $kappa=0$ and $F=0$ on
the entire vertical axis. At heights $2^k$, $k>=1$, balls of radius
$2^(k-2)$ are disjoint and allowed, each with $w_x>=1/32$.
