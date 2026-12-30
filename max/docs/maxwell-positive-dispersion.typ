#set document(title: "Which weak sites can cost an exponent for positive charges?")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.74em, spacing: 0.98em)
#show heading: set text(fill: rgb("#18494a"))
#let pm = link("maxwell-positive-moments.typ")[positive moment estimate]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let gj = link("maxwell-green-jets.typ")[Green jet test]
#let df = link("maxwell-diffuse.typ")[averaged denominators]
#let ct = link("maxwell-contact-transfers.typ")[contact argument]
#let card = math.op("card")
#let ii = math.upright("i")

= Positive charges with arbitrary ratios

Consider $n$ positive charges at real sites
$p_i$ in the unit ball of three-space, subject
to a polynomial four-column margin below.
Suppose for every fixed $epsilon>0$ any ball
of radius $n^(-epsilon)$ contains $o(n)$ sites.
Then the number of real off-site equilibria is
$
                           exp(o(n))
$
as an upper bound, *uniformly in all the
positive strengths*. This includes singular
equilibria. In particular the result holds if
the empirical site measures have an atomless
weak limit.

Compare #df. Here we can allow concentration
about a circle or line, even of all of the
sites. We require no information on which
charges have polynomial size. The use of
positivity is important.

We will actually count by the number of sites
that are both extremely weak and much closer
to the equilibrium than the nearest site of
polynomial strength. This allows concentrated
arrays as well. We can restrict the condition
to just the equilibria of interest.

The proof is on paper. We first extract weights
controlling complex distance ratios by testing
positive harmonic moments at a real start. We
use them to control the sign changes of weak
labels, with a scale depending on that start.
The list of exit packets will be common to
all starts.

#pagebreak()
= Count by a local exceptional set

Fix $A>=1$, $B>=1$, $0<epsilon<1$. Set
$ell=log(n+2)$, $L=A ell$. Assume that the
least singular value of any four distinct
columns among
$
               (1,p_i,norm(p_i)^2), quad (0,0,1)
$
is at least $exp(-L)$. Use positive strengths
normalized by $q_1=max_i q_i=1$ and put
$D_i=-log q_i$. Take any set $cal(R)$ of
distinct real off-site solutions of
$
              F(x)=sum_i q_i frac(x-p_i,r_i^3)=0,
                           quad r_i=norm(x-p_i).
$
At each such $x$ put
$
  h_B (x)=min(1,min_(i:q_i>=n^(-B)) r_i), \
  E(x)={i:D_i>=epsilon n ell, quad r_i<n^(-epsilon) h_B (x)} .
$
Use $b=max_(x in cal(R)) card E(x)$, zero
for the empty set.

*Theorem.* For all sufficiently large $n$
depending only on the fixed parameters,
$
   card cal(R) <= n^(C_A) 2^b
              sum_(j=0)^(min(n,floor(C epsilon n))) binom(n,j) .     quad (1)
$
Here $C$ is absolute and $C_A$ can depend on $A$.
In particular if $b=o(n)$ for each $epsilon$
with some fixed $B=B(epsilon)$, the count is
subexponential. This also holds if the upper
limit of $b/n$ can be made arbitrarily small
by increasing $B$ at each fixed $epsilon$.

The statement on page one follows since
$h_B<=1$. For the weak limit assertion, pass to
a convergent subsequence of the centers of
any violating balls and use the closed-set
bound on each fixed neighborhood of the limit.

#pagebreak()
= Examples and the remaining obstruction

For a site-only sufficient condition, take
for each $epsilon$ the sites of depth at least
$epsilon n ell$. Suppose that, after discarding
$o(n)$ of them, each has a neighbor of strength
at least $n^(-B)$ at distance at most
$d$ from it, for some common
$d<=1$. Suppose also that any ball of radius
$2n^(-epsilon) d$ contains only $o(n)$ of the
deep sites. Indeed if a retained site is in
$E(x)$, then
$
             h_B (x)<= n^(-epsilon) h_B (x)+d .
$
So all such sites fit in one of those small
balls. Here $d$ may vary with $n$ and $epsilon$.

In the diffuse case on page one an example
with support tending to a line is
$
      p_i=1/2 (t_i,n^(-1) t_i^2,n^(-1) t_i^3),
                    quad t_i=i/n .
$
The first projection gives the ball bound.
Four finite columns have a minor of modulus at
least $c n^(-8)$ by the Vandermonde formula.
With the column at infinity use the first
three powers and the last row. All operator
norms of these small matrices are bounded.
Any strengths are permitted.

Conversely, an exponential count would
require for some fixed $epsilon,delta>0$
at least $delta n$ sites of depth at least
$epsilon n ell$ in a ball around a solution
of radius $n^(-epsilon) h_B (x)$, for every
fixed $B$ at large sizes in the sequence.
One can take $B$ growing sufficiently slowly.
We have no exclusion here for such clusters.

#pagebreak()
= Physical starts

Use the bilinear dot and cross products and
Hermitian norms. In the coordinates of the #pa
put
$
 b_i=p_i-p_1, quad u=z dot z, quad
 G_i=1-2 b_i dot z+norm(b_i)^2 u=v_i^2!=0, \
        H=sum_i q_i frac((z-u b_i,z times b_i),v_i^3),
                  quad v_1=1 .
$
On the normalized polar curve of that theorem
take $Omega={norm(H)<r}$ at a regular $1<r<2$.
For each physical equilibrium mark one start
$P$ above
$
          z=(x-p_1)/r_1^2, quad v_i=r_i/r_1 .
$
These are zeros of $H$ and the list is finite.
There is no simplicity assumption. We use the
following estimates from pages two through
four of the #pa, throughout $overline(Omega)$,
$
  norm(z)<=e^(C L), quad -C L<= -log abs(G_i)<=D_i+C L, \
              card {i:-log abs(G_i)>C L}<=3                  quad (2)
$
for a sufficiently large absolute $C$. In
particular $r_1>=e^(-C L)$ at every start.
Also $r_i<=2$, since $x$ is in the convex
hull of the sites by positivity in the
equilibrium equation.

Write $omega_P$ for exit harmonic measure from
$P$. For any packet $cal(P)$ specifying one
open half-plane through zero for each $v_i$,
$
                  sum_P omega_P (cal(P))<=e^(C L) .           quad (3)
$
This holds for all the packets simultaneously.
Our goal is to put at least half of each
relevant exit measure in a common short list.

#pagebreak()
= A background field with small jets

Take $J=n^(2/3)L$ and $k=floor(ell^c)$ with
a sufficiently small fixed $c>0$. Discard at
most $exp(n^(5/6+o(1)))$ starts. At every
remaining start use (24), (25) and the unweighted
conclusion on page twenty-seven of the #gj,
by (27) there. Thus if the nearest distance is
at least $exp(-P_4 (k)J)$, every Taylor coefficient
of $F$ at $x$ through order $k$ has norm at
most $e^(-J)$. Below that distance the same
holds through order $k-1$ for the field with
the nearest site omitted.

Take *any* sequence of remaining starts with
$n->infinity$. Pass to a subsequence. We can
retain all labels or omit just the nearest one,
obtaining a set $I$ with
$
      min_(i in I) r_i>=n^(-C'), quad
               {i:q_i>=n^(-B)} subset.eq I ,                 quad (4)
$
such that all fixed-order Taylor coefficients
of the field from $I$ tend to zero faster than
every inverse power of $n$. Here $C'$ is fixed
along the subsequence.

Indeed either the nearest distance is at least
an inverse power along a subsequence, when we
use all labels, or it is smaller than every
inverse power. In the latter case omit that
nearest label $j$. The remaining distances
are at least $e^(-C L)$ by the site gaps.
Label $j$ has $q_j<n^(-B)$ by (2) at $P$ and
the lower bound for $r_1$. The only case left
to check is when we have the small coefficients
for the full field and want them after omission.

#pagebreak()
= The cost of one omission

For each fixed $l>=0$ restrict to the line
through $x$ in direction $(x-p_j)/r_j$.
The order $l+1$ coefficient from $j$ has norm
$
                         (l+2) q_j r_j^(-l-3) .
$
This is bounded by a fixed power of $n$ by the
small full coefficient and the background
distances in (4). Indeed one label at distance
$r_i$ contributes at most $C_l q_i r_i^(-l-3)$
at that order, by scaling to distance one.
At order $l$ *every* coefficient from $j$
is bounded by $C_l q_j r_j^(-l-2)$, hence by
$r_j$ times a polynomial. This proves the
assertion about $I$.

For $i in I$ use the inverted sites
$
                   a_i=(p_i-x)/r_i^2 .
$
For any fixed null $v in CC^3$, $v dot v=0$,
we now have at every fixed integer $d>=1$
$
         sum_(i in I) frac(q_i,r_i) (v dot a_i)^d
                             =o(n^(-M))                      quad (5)
$
for every fixed $M$. Indeed the derivative in
$t$ of
$
          sum_(i in I) frac(q_i,r_i)
                        (1-2t v dot a_i)^(-1/2)
$
is the negative dot product of $v$ with the
field from $I$ at $x+t v$, by continuing the
positive radicals at zero. The coefficient of
$t^d$ in this sum is a nonzero constant depending
only on $d$ times the left side in (5).

#pagebreak()
= Choosing a scale

Write $h=h_B (x)$ and put
$
          rho=min(1,n^epsilon h), quad
          I'= {i in I:r_i<=2rho}, quad
          y_i=rho a_i .
$
There is a label in $I'$ with $r_i<=2h$ and
$q_i>=n^(-B)$ by (4). If $rho<1$ we can
take $r_i=h$. In particular $rho$ is at least
an inverse power. The retained $norm(y_i)$
on $I'$ are between $1/2$ and some fixed
power of $n$.

Apply the #pm at $y_i$ with strengths on $I'$
divided by their maximum $q_*$ there. To check
(1) of that estimate we can cancel the common
normalization factors. The denominator is
$
               sum_(i in I') frac(q_i,r_i^(d+1))>=2^(-d-1) n^(-B).
$
If $rho=1$ there is no further deletion in (5).
Otherwise this denominator is at least
$n^(-B) h^(-d-1)$, and the absolute contribution
from $I without I'$ to the corresponding null
moment in (5), divided by the denominator, is
at most
$
               n^(1+B) norm(v)^d (2n^epsilon)^(-d-1) .
$
Thus the normalized null moment tends to zero
for all sufficiently large fixed even $d$.
This is why the moment estimate was stated
with a lower cutoff.

Extend its weights $w_i$ by zero. Since
$q_*>=n^(-B)$ and $B$ is fixed we get
$
                   max_i w_i (1+D_i/ell)=o(1) .              quad (6)
$
The other conclusion controls small distances
on all the complex sheets at once.

#pagebreak()
= A harmonic reference on the curve

Fix the real $x$ for the remainder of this
estimate. At a variable point of $overline(Omega)$
write
$
   Y=z+u p_1, quad T=1+2p_1 dot z+u norm(p_1)^2, \
   b=(Y-u x)/rho, quad
   c=(T-2Y dot x+u norm(x)^2)/rho^2, \
                    M=norm((u,b,c)).
$
We have $Y dot Y=u T$, hence $b dot b=u c$.
Also $M$ is bounded below by an absolute
constant and above by a fixed power of $n$.
For the lower bound reverse the two translations
and the scaling to recover $(u,z,1)$ by a
bounded linear map.

For every label, defining $y_i$ by the same
formula even outside $I'$, direct expansion gives
$
  G_i=T-2Y dot p_i+u norm(p_i)^2 , \
         G_i/r_i^2=u-2 b dot y_i+c norm(y_i)^2 .              quad (7)
$
Thus for every fixed $eta>0$ the total weight
where $abs(G_i)/r_i^2<=n^(-eta) M$ is $o(1)$,
uniformly over the whole closure, by (2) of
the #pm.

Use the harmonic function
$
       H_x=sum_i w_i log frac(abs(G_i),r_i^2).
$
It has value $-2log r_1$ at $P$, and everywhere
on the closure
$
                         H_x>=log M-o(ell) .                  quad (8)
$
Indeed the loss at ordinary labels is at most
$eta ell$. On the exceptional weight just found
it is $O(ell)$ by (2), with an extra $D_i$ at
at most three labels, harmless by (6).
Let $eta$ decrease to zero.

#pagebreak()
= The two cyclic orders

Partition the labels by
$
       S={i:D_i<epsilon n ell}, quad
       W={1,...,n} without (S union E(x)).
$
Use the cyclic order of page five of the #ct
restricted separately to $S$ and $W$. At a
variable point of the closure write
$
              v_i=sigma_i abs(v_i) e^(ii theta_i),
        quad sigma_i in {plus.minus 1}, quad 0<=theta_i<pi .
$
A switch means a cyclic edge on which the
signs differ. Write $s_S,s_W$ for the switch
counts. Empty lists use no edges.

On each cycle discard edges incident to the
at most three exceptions in (2) for the
logarithmic lower bound on $abs(G_i)$.
On the remaining edges the sum of the
absolute increments of $log abs(v_i)$ is
$O(n^(2/3)L)$. That of $theta_i$ is $O(n^(2/3))$.
Indeed integrate the crossings of the clipped
logarithms and the angles as in the #ct.
These estimates also apply to $log r_i$ using
the start $P$, with the corresponding at most
six incident edges removed.

Discard all indicated edges at both points,
and those on which any of these increments
exceeds $n^(-1/6)$ in modulus. This costs
$O(n^(5/6) L)=o(n)$ edges. On every remaining
switch $i arrow.r j$,
$
          abs(1+v_i/v_j)+abs(1+frac(v_i r_j,v_j r_i))
                                   <=C n^(-1/6) .             quad (9)
$
This is just the estimate of the exponential
near zero applied after extracting the minus
sign.

#pagebreak()
= Paying for switches

Use the following subharmonic functions,
with the indicated cyclic edge sets,
$
 U_S &= sum_(i arrow.r j " in " S)
                      log abs(frac(1+v_i/v_j,2)), \
 U_W &= sum_(i arrow.r j " in " W)
               log abs(frac(v_i/r_i+v_j/r_j,2))
                    -frac(card W,2) H_x .
$
At $P$ the first is nonnegative by telescoping
and the arithmetic-geometric mean. The second
is zero by the value of $H_x$ at $P$.

For $U_S$, positive parts are at most the
absolute increments of $log abs(v_i)$. Restoring
the clipped logarithms costs at most
$3epsilon n ell$ in total variation, by (2)
and the definition of $S$, with the factor
one half for the square roots. Thus by (9)
$
      U_S<=3epsilon n ell-frac(ell,8) s_S+o(n ell).           quad (10)
$
For $i in W$ we have $rho/r_i<=n^(2epsilon)$.
Thus by (7)
$
                abs(v_i/r_i)<=2n^(2epsilon) sqrt(M).
$
So each edge term in $U_W$ is at most
$log(M)/2+2epsilon ell+log 2$. On a retained
switch subtract a further $ell/8$ by (9).
Using (8) gives
$
      U_W<=2epsilon n ell-frac(ell,8) s_W+o(n ell).           quad (11)
$
All errors here are uniform over the closure
along our subsequence. These inequalities
allow values of minus infinity.

#pagebreak()
= A common list despite the deletions

Apply submean to $U_S+U_W$ with exit measure
$omega_P$. One may first truncate from below
by a constant smaller than the right sides
combined for all $s_S+s_W<=n$. By (10), (11),
$
       integral (s_S+s_W) dif omega_P <=40epsilon n+o(n) .
$
Thus for all sufficiently large sizes, at
*every* remaining start we have
$
           omega_P {s_S+s_W<=100epsilon n}>=1/2 .            quad (12)
$
Indeed a violating sequence would have a
subsequence as on page five, contradicting
the last integral estimate. The weights and
the auxiliary omissions for that argument
are absent from (12).

There are only $n^C$ choices of $E(x)$ as $x$
varies. Intersect the fixed list of deep sites
with a ball of arbitrary center and radius.
Use the hyperplane arrangement bound in the
center and squared radius minus squared norm
of the center, including all faces.

For each choice the two orders are fixed.
In (12) we have at most
$
                  4 dot 2^b
                   sum_(j=0)^(min(n,floor(100epsilon n))) binom(n,j)
$
words of signs. Take initial signs, the
switching edges and free signs on the deleted
labels. Finally split the directions of $G_i$
into eight half-open sectors with the positive
real ray as a cut. There are only $n^C$ sector
words by an arrangement in $(z,u)$, as on
page ten of the #ct. Each combined word fits
in one packet, by taking the indicated signed
half angles.

#pagebreak()
= Completing the estimate

The resulting list works in (12) independently
of the start. Sum (12) over all remaining
starts of $cal(R)$ and apply (3) to each
packet. Add back the $exp(n^(5/6+o(1)))$
possible exceptions of page five. For fixed
$epsilon>0$ even the binomial sum eventually
dominates this number. This proves (1), for
example with $C=100$.

Equivalently on any sequence of such arrays
and selected equilibria, put
$
    gamma=lim_(epsilon arrow.r 0+) inf_(B>=1)
             limsup_(n->infinity) frac(b,n) .
$
The limit exists by monotonicity. Taking the
upper limit of the base two logarithm in (1),
divided by $n$, yields
$
     limsup_(n->infinity)
        frac(log_2 max(1,card cal(R)),n)<=gamma .
$
Indeed the logarithm of the binomial sum costs
$O(epsilon log(1/epsilon))$ after division,
for small $epsilon$. This proves also the
obstruction on page three, passing to an
exponentially large subsequence if needed.

The use of the moment estimate is local to
each selected equilibrium. For instance, if
all sites are close to a line in the original
coordinates, the scales and the reference
weights arising on page seven may differ
between successive equilibria. Requiring one
global choice in (8) would impose an extra
condition. The polynomial number of possible
exceptional sets is what allows the reference
to move while retaining the common list needed
for the flux bound.
