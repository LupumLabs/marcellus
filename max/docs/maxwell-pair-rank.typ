#set document(title: "Two independent distances in Coulomb exit laws")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball estimate]
#let ap = link("maxwell-active-pivot.typ")[one active charge argument]
#let diam = math.op("diam")

= Two independent distances at exit

On the complex curve through real Coulomb
equilibria, start at a high Green level.
Normalize each squared distance ratio by
its value there. If the signs have exponential
cost in harmonic measure on a lower level,
then for a positive fraction of *pairs* every
normalized linear combination of the two
functions must become polynomially large with
probability bounded below.

The constants are uniform in all coefficients.
The exit events can depend on the coefficients.
There is no strength margin. We assume inverse
polynomial margins on four site columns.

The assertion holds at every launch outside
a set of extremely small projected size.
For the weaker test using suprema we obtain
a fixed list of boundedly many pairs covering
a whole connected set of launches. Each launch
is near two hyperplanes after normalizing by
the motion available below its level.

The argument abstracts the comparison of
roots in the #ap. No charge needs to be active.
A finite-dimensional choice of errors lets us
test probabilities in place of uniform bounds.
These are paper results. We give no exclusion
of the simultaneous large motions required.

#pagebreak()
= An exit test in fixed dimension

Use a compact connected bordered Riemann
surface with smooth nonempty boundary, started
at an interior point $Q$. Take $n$ nonvanishing
holomorphic functions $G_i$ with continuous roots
$v_i^2=G_i$, all continuous and nonzero up to
the boundary. Let $h$ be real harmonic and
continuous up to the boundary with $h(Q)=0$.
Write $omega$ for harmonic measure at $Q$. Set
$
  f_i=frac(G_i,G_i (Q)), quad
       norm(f)_h=max abs(f) e^(-h)
$
using the whole closed surface for the norm.
A packet prescribes an open half-plane through
zero for each root at exit.

*Theorem 1.* Fix $d>=1,C>=1,epsilon>0$.
There exist $delta,p>0$ depending only on
these data such that the following holds for
all sufficiently large $n$. On a set $I$ of
at least $(1-delta)n$ labels suppose
$
   dim_CC "span"{f_i:i in I}<=d, quad
                norm(f_i)_h<=n^C quad(i in I).             quad (1)
$
Call an unordered pair in $I$ independent
at scale $delta$ if for all complex
$lambda,mu$ with $abs(lambda)+abs(mu)=1$,
$
 omega {e^(-h) abs(lambda f_i+mu f_j)>=n^delta}
                                      >=delta .             quad (2)
$
If there are fewer than $delta n^2$ such
pairs, a list of at most $exp(epsilon n)$
packets has probability at least $p$.

#pagebreak()
= Selecting errors

It suffices to prove the list conclusion
along every sequence with $delta -> 0$ and
$n -> infinity$, with a fixed $p>0$ below.
Failure of the theorem for that $p$ would
give such a sequence by taking successively
smaller constants.

For every pair failing (2) choose coefficients
witnessing the failure and use the error
$
                   E_(i j)=lambda f_i+mu f_j .
$
Take a basis $E_1',...,E_r'$ from all these
errors with largest absolute determinant in
any fixed coordinates on their span. Use
the empty basis for dimension zero. Then
$r<=d$ and all errors have coefficients of
modulus at most one in this basis, by
replacement of one column.

Solve the Dirichlet problem for the harmonic
function $H$ with boundary data
$
            log max(1,max_(k<=r) e^(-h) abs(E'_k)) ,
$
omitting the inner maximum for $r=0$. These
data are nonnegative and at most $C log n$
by (1). Off a set of probability at most
$d delta$ they are at most $delta log n$.
Therefore
$
               H(Q)<=(1+C d) delta log n .
$
Put $h'=h+H-H(Q)$. By the maximum principle
for $log abs(E'_k)-h-H$,
$
 norm(E_(i j))_(h')<=d e^(H(Q))=n^(o(1)), \
     norm(f_i)_(h')<=n^(C+1) quad(i in I).                 quad (3)
$
In particular $h'(Q)=0$. No comparison of the
exceptional events for different pairs was
needed.

#pagebreak()
= Choosing one pivot

Discard from $I$ the vertices in more than
$sqrt(delta)n$ independent pairs, at most
$2 sqrt(delta)n$ vertices. Pick $k$ of largest
$norm(f_k)_(h')$ among the remaining ones.
Discard its independent neighbors as well.
The total number omitted, including those
outside $I$, is $o(n)$.

For each retained label we have
$
   f_i=a_i f_k+E_i, quad abs(a_i)<=3,
                quad norm(E_i)_(h')<=n^(o(1)) .            quad (4)
$
Take $a_k=1$. To see (4) for the others, let
$T>=1$ be the error bound in (3). If
$norm(f_k)_(h')<=4T$, use $a_i=0$. Otherwise
write the chosen error as $lambda f_i+mu f_k$.
By maximality,
$
        (abs(mu)-abs(lambda))norm(f_k)_(h')<=T .
$
Thus $abs(lambda)>=3/8$ and division by
$lambda$ gives (4). Set $a_i$ to zero if
$abs(a_i)<n^(-C-2)$, adding at most $1/n$
to the norm of the remainder.

Use the notation
$
  F_i=e^(-h') abs(f_i), quad M_i=1/abs(a_i)
$
with $M_i=infinity$ at zero. We have
$F_i (Q)=1$, $log F_i$ harmonic, and
$
              abs(F_i-F_k/M_i)<=n^(o(1)).                  quad (5)
$
The bound is uniform over all retained labels.
A zero coefficient requires no pivot comparison.

#pagebreak()
= Changing the path law

Set $beta=1/(20(d+1))$. A retained label
is lost if $F_i<=n^(-beta)$ at any time up
to and including exit. Take a fixed
$0<alpha<beta/10$ and levels
$
 R_l=n^(l alpha), quad -1<=l<=N, quad
                   N=ceil((C+3)/alpha) .
$
Start at $R_0$. From $F_k=R_l$ run Brownian
motion to exit or to $R_(l-1)$ or $R_(l+1)$,
whichever comes first. Accept exit, including
ties, or the upper level. Use a smooth conformal
metric. Exit is almost surely finite and each
$log F_i$ is a bounded martingale up to exit,
with the bound allowed to depend on the data.

The conditional probability of acceptance is
at least one half since $log F_k$ starts at
the midpoint of its stopped range. Condition
on acceptance at each step. Under this law
there is exit by step $N$, since $F_k<R_N$.
The density with respect to ordinary motion
is the product of acceptance indicators divided
by the conditional acceptance probabilities.
Use factors one after exit and terminate with
zero density at the first rejection.

These products have mean one, also conditionally
for each future block given its past, by taking
the last factor first. The total cost is at most
$2^N$ and on a block of at most four steps,
given the past, the cost is at most sixteen.
This is the path law in the #ap.

#pagebreak()
= Probability of losing a label

For $M_i$ finite choose $l$ with
$R_l<=M_i<R_(l+1)$, so $-1<=l<N$ for large
$n$. Use the block starting at indices from
$max(0,l-1)$ through $l+2$, cut short by exit
or the end of the list. For $M_i=infinity$
let the whole motion precede an empty block.

Before this block, through arrival at it or
an earlier exit, (5) gives $F_i<=n^(o(1))$
since $F_k<=M_i$ on any such steps. Include
first rejection as an end under ordinary
motion. Starting with $F_i=1$, the ordinary
chance of reaching $n^(-alpha)$ here is
$o(1)$ by optional stopping of $log F_i$.
The same holds after changing the law as
$N$ is fixed. If the block begins at once
we already have $F_i=1$.

Thus except with probability $o(1)$ the entry
value is at least $n^(-alpha)$ if needed.
Throughout the block up to first rejection,
exit or completion,
$
          F_k<=n^(3alpha) M_i, quad F_i<=2 n^(3alpha) .
$
Optional stopping also at first loss gives
ordinary conditional loss probability at most
$
                  frac(4alpha log n+log 2,beta log n) .
$
Pay sixteen here. If accepted motion continues
afterward, $F_k>=R_(l+2)>n^alpha M_i$, so
(5) precludes any later loss. Altogether the
changed probability of loss is at most
$
                       frac(64alpha,beta)+o(1) .                   quad (6)
$

#pagebreak()
= Grouping the coefficients

For finite $M_i$ group the labels by dyadic
ranges $M<=M_i<2M$. Within one range partition
the complex $a_i$ at mesh $n^(-2beta)/M$.
Group the zero coefficients separately.
In each such cell partition the $E_i$ in
the norm of (3) to diameter $n^(-2beta)$.
All lie in a ball of radius $n^(o(1))$
in a complex space of dimension at most $d$.
A maximal separated set at half that mesh
has size at most $n^(4d beta+o(1))$, by
comparing volumes of disjoint smaller balls
with that of the enlarged ball.

Including the $O(log n)$ ranges and the
coefficient mesh, the total number of groups
is at most
$
                n^(4(d+1)beta+o(1))=o(n).
$
For labels $i,j$ in one group and $M$ finite
we have at every time
$
 e^(-h') abs(f_i-f_j) &<=C' n^(-2beta)(1+F_k/M) \
   &<=C'' n^(-2beta)(F_j+n^(o(1))) .
$
The second line follows from (5) and $M_j<2M$.
At zero coefficients it holds directly.
If $j$ is never lost, this gives
$
          abs(f_i/f_j-1)<=n^(-beta+o(1))                      quad (7)
$
throughout. In particular the root of this
ratio starting at one stays close to one.
No lower bound for the minimum modulus of
all the original functions enters the mesh.

#pagebreak()
= The output list

Choose $0<eta<1/4$ so small that
$eta log(frac(8 e,eta))<epsilon/2$. Then choose
$alpha$ so that $frac(64alpha,beta)<eta/4$.
By (6), in the changed law with probability
at least half there are at most $eta n$ lost
or omitted labels in all, for large $n$.
Hence the ordinary probability is at least
$
                         p=2^(-N-1).
$

Guess this exceptional set. For each group
with any good labels take its first good label
$j$ as representative. Record the direction
of $v_j$ at exit within $pi/8$, with eight
choices. By (7) the directions at the other
good labels $i$ in this group are then known
to within $pi/8+o(1)$, using the rotation
from $v_j (Q)$ to $v_i (Q)$. Indeed the
continuation of the normalized root ratio
starts at one. Record each exceptional label
individually with eight choices as well.
All these angular windows fit in open
half-planes.

The number of packets needed is at most
$
        exp(o(n)) sum_(s=0)^(floor(eta n)) binom(n,s) 8^s
                                            <=exp(epsilon n)
$
for large $n$, proving Theorem 1. The pivot,
groups and rotations in this argument can
all depend on $Q$. The lower probability
does not require any bounded complexity of
the boundary or of the given holomorphic
functions.

#pagebreak()
= Coulomb motion

Take $n>=4$ distinct real sites $p_i$ in the
unit ball in three dimensions. Require every
four distinct columns among
$
                   (1,p_i,norm(p_i)^2), quad (0,0,1)
$
to have least singular value at least
$n^(-A)$, for fixed $A>=1$. Allow nonzero
complex strengths with $abs(q_1)=max_i abs(q_i)=1$.
In inversion coordinates write
$
   b_i=p_i-p_1, quad u=z dot z, quad v_1=1, \
   G_i=1-2 b_i dot z+norm(b_i)^2 u=v_i^2!=0, \
   H=sum_i frac(q_i (z-u b_i,z times b_i),v_i^3)
$
with bilinear products and Hermitian norms.
Use the normalized curve of the #pa cut by
two fixed linear forms on $H$. Take
$Omega={norm(H)<r}$ with regular $1<r<2$.
Mark one point for each real off-site equilibrium
$x$ on the physical sheet with positive roots
at $z=(x-p_1)/norm(x-p_1)^2$. Use $g$ for
the sum of positive Green functions of the
marks in $Omega$, with unit logarithmic poles.

On $overline(Omega)$ all $norm(z),abs(G_i)$
are bounded by $n^(C_0)$ and at most three
$abs(G_i)$ are less than $n^(-C_0)$ for a
fixed $C_0$ depending only on $A$. These
are the four-column estimates on pages four
through six of the #pa. Note that the $G_i$
lie in the span of just five functions.

#pagebreak()
= Two levels

Use $F'>F>=0$ and fixed $c>0$ such that
$
                frac(F'-F,1+F)>=exp(c n) .                   quad (8)
$
Take $V=Omega$, ${g>F}$ or
${norm(H)<r e^(-F)}$ with regular boundary,
and use its component containing the launch
$Q in {g>=F'}$. Use $omega_Q$ at exit from
this component.

*Theorem 2.* Fix $B>=1$. Outside an exceptional
set of launches whose $z$ projections are covered
by balls with sum of radii at most
$
                      exp(-exp(c n/4)),                     quad (9)
$
the following holds simultaneously for all
real harmonic $h$ continuous up to the boundary
of the component and satisfying
$
                   h(Q)-min h <= B log n .
$
Write $w_Q=e^(h(Q)-h)$ and
$I_Q={i:abs(G_i (Q))>=n^(-C_0)}$. There are
at least $delta n^2$ pairs in $I_Q$ satisfying
(2) with $w_Q$ in place of $e^(-h)$ and
$omega_Q$ in place of $omega$, for a constant
$delta>0$ depending just on $A,B,c$.

Indeed by Theorem 1 of the #ee the set where
any packet has probability at least $e^(-c n/2)$
admits (9). Outside it apply Theorem 1 here
with $epsilon=c/4$, $d=5$, $C=2 C_0+B$,
$h-h(Q)$ as harmonic function and $I_Q$ as
label set. A successful list would give one
packet of probability at least $p e^(-c n/4)$.
This proves the assertion for large $n$.

#pagebreak()
= Two exits suffice to see large minors

Fix a launch outside (9) and an allowed $h$.
Take two independent samples $X,Y$ from
$omega_Q$. Write
$
                   T_i=w_Q f_i .
$
For any pair in Theorem 2 we have
$
  "Pr" {abs(T_i (X) T_j (Y)-T_j (X) T_i (Y))
                             >=n^(2delta)}>=delta^2 .         quad (10)
$
In fact $abs(T_i (X))>=n^delta$ with probability
at least $delta$. Given such an $X$, divide the
coefficients at $Y$ by
$abs(T_i (X))+abs(T_j (X))$ and use (2) again.

Consequently with probability at least
$delta^3/2$ the same two exits display the
large minor in (10) for at least $delta^3 n^2/2$
pairs. This follows by expectation since
there are at most $n^2$ pairs. All other
aspects of the two motions can be ignored.
No linear combination needs to be chosen
before the launch.

== When the levels occur

If at least $exp(c_0 n)$ physical marks occur
for fixed $c_0>0$, take $F'$ as on page ten
of the #ee. At least half the marks lie in
components of ${g>F'}$ of $z$ diameter at
least $n^(-C)$, and (8) holds for example
with $c=c_0/4$ and regular $F$ between
$exp(c n)$ and twice that value. The polynomial
powers here can depend on $A$.

#pagebreak()
= Extending a supremum test

Take a connected set $U subset {g>=F'}$ with
$diam z(U)>=exp(-n^m)$ for fixed $m>=1$.
Use its single component of $V$. Fix $h$
as in Theorem 2 with the bound there at
all points of $U$. Suppose a positive function
$J$ on $z(U)$ satisfies, uniformly there,
$
 n^(-B)<=J<=n^B, quad
    e^(h(Q))<=n^(o(1)) J(z(Q)) ,                           quad (11)
$
and has Lipschitz constant at most $n^B$.
Increasing $B$ beforehand is allowed. For
example take $J=1$ if $h=0$. Put
$
            D_(i j)=min_(a in CC) norm(G_i-a G_j)_h .
$
These are fixed numbers computed on the lower
component. The minimum exists by continuity
and $G_j!=0$.

*Theorem 3.* At every $Q in U$, at least
$delta n^2$ unordered pairs satisfy both
$
  abs(G_i (Q)) &<=n^(-delta/2) J(z(Q)) D_(i j), \
  abs(G_j (Q)) &<=n^(-delta/2) J(z(Q)) D_(j i).              quad (12)
$
Moreover a single list of boundedly many
pairs suffices to find at least one such
pair at every point. The list size depends
only on $A,B,c$.

Indeed at $Q'$ outside (9) each pair in
Theorem 2 satisfies
$
    abs(G_i (Q'))<=n^(-delta) e^(h(Q')) D_(i j)
$
and the same inequality with indices
exchanged, by using coefficients proportional
to $G_i (Q'),-a G_j (Q')$ in (2).

#pagebreak()
= Passing to every launch

For every $Q in U$ there exists such a $Q'$
in $U$ within $z$ distance $exp(-2 n^m)$ of
$Q$, for large $n$. In fact the distances
from $z(Q)$ on this connected set contain
the interval from zero to $exp(-2 n^m)$,
whereas (9) removes an interval union of
much smaller total length. For the pairs
at $Q'$ the lower bound $n^(-C_0)$ and the
polynomial derivative bounds for $G_i,G_j$
in $z$ permit relative errors $o(1)$.
Likewise for $J$ by (11). This proves (12),
using the spare exponent to absorb the
$n^(o(1))$ in (11).

In particular, normalize the linear forms
by the two launch values. For any pair
satisfying (12) and $abs(lambda)+abs(mu)=1$,
$
  J(z(Q)) norm(lambda f_i+mu f_j)_h
                            >=n^(delta/2)/2 .               quad (13)
$
To see this take the coefficient with larger
modulus, say $lambda$. Factoring out
$frac(lambda,G_i (Q))$ leaves a combination used
in $D_(i j)$. This proves (13) since
$abs(lambda)>=1/2$.

The only continuity from $Q'$ to $Q$ used
here was in $z$. Neither harmonic measures
nor the actual signs are compared between
the two launches. In particular (13) is a
statement about the accessible functions on
the whole lower component. It does not give
the probability in (2) at exceptional points.

#pagebreak()
= A common list on the connected set

For each launch call the set of pairs in (12)
its range. On any list of $l$ pairs, allowing
repetitions, the number of distinct intersections
with ranges is at most $C(1+l)^D$ for absolute
$C,D$. Indeed the comparisons after squaring
use only the signs of $2l$ linear forms in
all real monomials of degree at most four
in the six coordinates of $z$ and the separate
variable $J^2$. The number of sign patterns
of linear forms in a fixed dimension grows
polynomially. For strict signs this follows by
adding hyperplanes in succession, counting
split cells by the same bound one dimension
lower. For zeros first choose a basis among
the vanishing forms and restrict the rest to
their common kernel.

Draw two lists of $l$ independent uniform pairs
each. Every range has probability at least
$delta$. If the first list misses some range,
choose one missed range. There are only finitely
many subsets of the pairs. With conditional
probability at least half, the second list
hits it at least $delta l/2$ times for large
$l$, by the binomial variance.

Equivalently, draw $2l$ entries and split
uniformly in two. Conditional on the entries
the chance that any intersection of size
at least $delta l/2$ lies wholly in the
second half is at most
$
                 C (1+2l)^D 2^(-delta l/2) .
$
Taking $l$ sufficiently large in terms of
$delta$ gives positive probability of missing
no range on the first list. This proves
Theorem 3.

#pagebreak()
= What moves in inversion coordinates

Take $h=0$, $J=1$. For $i!=1$ put
$
 d_i=frac(b_i,norm(b_i)^2), quad
 L_i=frac(G_i,norm(b_i)^2)=(z-d_i) dot (z-d_i) .
$
For a launch outside (9) and a pair from
Theorem 2 avoiding label one, write
$
        M=abs(L_i (Q))+abs(L_j (Q)), quad a=d_i-d_j .
$
In (2) take coefficients $frac(L_i (Q),M),-frac(L_j (Q),M)$.
Their combination is $(L_i-L_j)/M$.
Hence with probability at least $delta$
at a single exit $X$ we have
$
    2 abs((z(X)-z(Q)) dot a)>=(n^delta-1) M .              quad (14)
$
By expectation one exit must show this for
at least $delta^2 n^2/2$ pairs for large $n$,
since label one removes fewer than $n$ pairs.

At *every* launch on $U$, (13) likewise gives
for each pair in (12) avoiding label one
$
  2 max_(overline(V_0)) abs((z-z(Q)) dot a)
                         >=(n^(delta/2)/2-1) M,             quad (15)
$
where $V_0$ is the lower component. In particular
there must be motion in the direction of the
real chord. The common list on page fourteen
can avoid label one by sampling after removing
it and decreasing the fraction bound.

These tests constrain motion even at real
starts. If the motion available at a complex
launch is small compared to the two squared
distances divided by the chord length, that
pair cannot supply the required independence.
