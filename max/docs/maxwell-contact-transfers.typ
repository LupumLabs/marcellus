#set document(title: "A graph of transfers at weak Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let an = link("maxwell-annulus.typ")[annulus argument]
#let wr = link("maxwell-weighted-rank.typ")[cyclic product]
#let pc = link("maxwell-packet-curves.typ")[packet theorem]
#let sx = link("maxwell-sign-exchange.typ")[exchange example]
#let dist = math.op("dist")
#let arg = math.op("arg")
#let ii = math.upright("i")

= Transfers at weak contacts

Use $n>=4$ sites $p_i$ in the real unit ball in three
dimensions. For $L>=ell=log(n+2)$ suppose every four
distinct columns among
$
            (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $e^(-L)$.
Use nonzero strengths with $abs(q_1)=max_i abs(q_i)=1$
and write $D_i=-log abs(q_i)$. Count the real zeros off
the sites of
$
                 sum_i q_i frac(x-p_i,norm(x-p_i)^3).
$
Real or complex strengths are allowed.

We give a graph test for subexponential growth. The
vertices are weak labels. An edge requires a small
vector on the *exact conic* of two distance contacts
or at one of its intersections with a third distance
divisor. Only the stronger charges enter the vector.
There is a restriction on its radical signs.

For example take $L=O(log n)$ and $max D_i<=n^a$
for any fixed $a$. Use the labels with $D_i>=10T$
as weak, for any $C_0 L<=T=o(n)$. If every vertex
reaches only $o(n)$ vertices, the count is $exp(o(n))$.
One may also delete $o(n)$ vertices, with arbitrary
depths, before testing reachability.

This is a paper proof using the #pa. We choose
a very small field level on a curve through all
the roots. We can force a path to exit there with
few sign changes, unless it can transfer a small
distance between labels. The graph accounts for
such transfers. We do not know a general bound on
its reachable sets.

#pagebreak()
= Data for the test

Translate by the first site and use the notation
of the #pa, with bilinear products and Hermitian
norms. Thus on the inverted graph
$
    b_i=p_i-p_1, quad z in CC^3, quad u=z dot z, \
    G_i=1-2 b_i dot z+norm(b_i)^2 u, quad
    v_i^2=G_i!=0, quad v_1=1, \
    C_i=(z-u b_i,z times b_i), quad
    W_i=frac(q_i C_i,v_i^3), quad H=sum_i W_i.
$
We will also evaluate the polynomials $G_i,C_i$
at contacts where some radicals are missing.

Fix $T>=C_0 L$ with a sufficiently large absolute
constant and take
$
       S={i:D_i<10T}, quad U={i:D_i>=10T}, \
       h=max(L,max_(i in S) D_i) .
$
Fix any deleted set $R subset.eq U$. Put $V=U without R$,
$f=abs(R)$ and
$
  D=max({T} union {D_i:i in V}), quad J=1+log(D/T), \
                   K=n^(2/3)L, quad B(t)=frac(K+t,1+log(1+t/K)) .
$
The directed graph will have vertex set $V$.
In particular neither $D$ nor $J$ charges the depths
on $R$.

Fix the cyclic order of the sites on page five.
On any sublist use the inherited cyclic order. With
the convention $0<=arg G_i<2pi$ write
$
        v_i=epsilon_i sqrt(abs(G_i)) exp(ii theta_i), quad
                          theta_i=frac(1,2) arg G_i.
$
Count the edges of the cycle where $epsilon_i$
changes, with count zero on an empty list or a
singleton. This is the switch count of the list.

#pagebreak()
= The directed graph

For distinct $j,i in V$ use both types of sets $A$
given by
$
                   A={i,j} quad "or" quad A={i,j,k}
$
with any $k!=1,i,j$. Write $E=S without A$.
Use $z in CC^3$ with
$
 norm(z)<=e^(C_1 L), quad G_l=0 quad (l in A), \
                 abs(G_l)>=e^(-T/50) quad (l in.not A).        quad (1)
$
Here $C_1$ is a sufficiently large absolute constant
from (4) of the #pa, chosen before $C_0$.
Use any roots on $E$ with $v_1=1$ and switch
count at most
$
                        C_2 J B(h) .                          quad (2)
$
Take $C_2$ sufficiently large and absolute.

Include $j arrow.r i$ if at *some* such choice
$
  dist lr((sum_(l in E) W_l,
             "span"_CC {C_l : l in A without {i}}))
             <= cases(e^(-T/2) & abs(A)=2,
                      e^(-T/200) & abs(A)=3).                quad (3)
$
Thus the column of the new label $i$ is *unavailable*
for the fit. On the conic one has only the column of
$j$. When meeting a third divisor one may use that
column too. The remaining terms in (3) are defined
by (1).

The two-label locus lies on a smooth projective
conic. A third equation cuts out two points before
the chart and size restrictions. See pages eleven
and twelve of the #pc. These tests concern approximate
cancellation. Counting the exact zeros of a scalar on
the conic alone would leave a gap.

#pagebreak()
= The count

Let $b$ be the maximum number of vertices reachable
from any single vertex by directed paths, including
the starting vertex. Use zero if $V$ is empty. Put
$
        M=C_3 (J B(T)+b+f), quad
        P(m)=sum_(a=0)^(min(n,floor(m))) binom(n,a).
$
*Theorem.* The number on page one is at most
$
                  (1+T) exp(C(L+J)) P(M) .                     quad (4)
$
Here $C_3,C$ are absolute. This holds for any
fixed choice of $R$, including the empty set.
In particular if
$
         J B(T)+b+f=o(n), quad log(1+T)=o(n),
$
the count is $exp(o(n))$. Indeed $log P(m)=o(n)$
for $m=o(n)$ by the binomial bound, and $L,J=o(n)$
in this range. For the example on page one,
$J=O(ell)$. If $T<=n^(5/6)$ we have $J B(T)=o(n)$
directly. Otherwise $log(1+T/K)>=c ell$, so again
$J B(T)=o(n)$.

*Method.* Until a weak denominator becomes small,
a cyclic product controls the number of sign changes.
When one becomes small we set aside a reachable set
of vertices. A single test will do two jobs.

+ It limits the changes of signs on the other labels,
  keeping separate track of the stronger ones.
+ It pushes the maximum logarithmic depth of the
  designated denominators up by a factor two,
  unless we reach the field boundary first.

A transfer to a vertex outside the set while the
test is positive would produce (3), a contradiction.
Thus there are only $O(J)$ steps. We prove a lower
bound on exit *probability* in a common packet list.
Existence of one path would be insufficient for the
flux argument.

#pagebreak()
= One order for angles and moduli

There is a cyclic order with at most $C n^(2/3)$
crossings of every threshold of $abs(G_i)$ or
$theta_i$, uniformly in $z$. For this claim put
$theta_i=0$ at a vanishing $G_i$. Indeed these
tests are Boolean combinations of boundedly many
real polynomial inequalities of bounded degree in
the three real site coordinates. For angles use
half-planes through zero and tests of rays. Thus
the dual shatter function of the combined family
is $O(k^3)$ on $k$ tests, by the sign-condition
bound. Apply the low-crossing matching construction
on page four of the #an, including the closing edge.
Fix any such order, with an absolute crossing bound.
Deletion and shortcutting do not increase crossings.

Work for now at $norm(H)<=2$. By (4) of the #pa,
with $s_i=-log abs(G_i)$,
$
             -C L<=s_i<=D_i+C L, quad
              norm(z)+max_i norm(W_i)<=e^(C L).
$
At most three of the $s_i$ exceed $C L$ for a
sufficiently large fixed $C$. On any sublist $I$
with $s_i<=t+C L$ for $i in I$, $t>=L$, we have
$
 sum_(i arrow.r j) abs(log abs(v_i/v_j))<=C(n^(2/3)L+t), \
 sum_(i arrow.r j) abs(theta_i-theta_j)<=C n^(2/3).             quad (5)
$
Here and below use cyclic edges on the specified
sublist. Integrate the crossings of the levels
of $s_i$ clipped to $[-C L,C L]$, then restore
the at most six affected edges. The second bound
integrates the crossings on $[0,pi)$. It uses
ordinary differences even across the angular cut
and is valid without any depth bound.

#pagebreak()
= A moving choice of phases

For one step fix a starting point $P$. For each
label in $I$ choose a unit complex $alpha_i$ making
$alpha_i v_i (P)$ positive. At another point $Q$
use the logarithm of the modulus of a rotated
#wr,
$
       u_I (Q)=sum_(i arrow.r j)
            log abs(frac(1,2) lr((1+frac(alpha_i v_i (Q),alpha_j v_j (Q))))).
$
The empty sum is zero. We have $u_I (P)>=0$ by
the arithmetic-geometric mean and telescoping
ratios. The function is subharmonic on a complex
curve, allowing minus infinity. The phases stay
fixed during the step.

By (5) we can take $A(t)=C_4 (n^(2/3)L+t)$
with an absolute constant large enough that
$u_I (Q)<=A(t)$ whenever the depth condition there
holds at $Q$. If it holds and
$
                         u_I (Q)>=-10 A(t),
$
then the switch count of the relative word
$(epsilon_i (P) epsilon_i (Q))_(i in I)$ is at
most $C B(t)$.

Indeed take $eta=1/(100 sqrt(1+t/K))$. Discard
edges where either angle difference at $P,Q$
or the log modulus difference at $Q$ exceeds
$eta$ in modulus. For log moduli discard the at
most six exceptional edges *first*. Thus (5)
costs at most $C K/eta<=C' B(t)$ edges, using
$1+log x<=C sqrt(x)$ on $x>=1$. At any remaining
switch the ratio inside the half-sum differs
from $-1$ by at most $5 eta$. Such an edge costs
at least $c(1+log(1+t/K))$ in the negative
logarithm, while all positive parts together
are at most $A(t)$. This proves the claim.

#pagebreak()
= Seeing the graph at a transfer

Suppose
$
       norm(H)<=e^(-T), quad s_i=T, quad s_j>=T                 quad (6)
$
for distinct $i,j in V$. We claim that $j arrow.r i$
is an edge provided the switch count on $S$ is
at most $C_2 J B(h)/2$. In particular the strength
at $i$ is too small to supply an unrestricted
column in (3), since
$
                   norm(W_i)<=e^(-10T+3T/2+C L).
$
The weight at $j$ may be significant.

Take $A={i,j}$ if $s_l<=T/100$ for $l!=i,j$.
Otherwise adjoin the only further label $k$
with $s_k>T/100$ to $A$. Use page five here,
taking $C_0$ large. Put $E=S without A$. At our
current point, (6) gives
$
         norm(sum_(l in E) W_l+sum_(l in A without {i}) W_l)
                                  <=2 e^(-T) .                 quad (7)
$
Indeed the omitted weak terms other than $W_i$
have depth at most $T/100$ in their denominators.
Each coefficient $q_l/v_l^3$ in the second sum
has modulus at most $e^(C L)$, by the independence
of the two or three columns on page six of the #pa
and the individual term bounds there.

Move to an exact contact for $A$. The displacement
needed is at most
$
           exp(C L-T) quad "or" quad exp(C L-T/100)
$
in the two or three label case respectively. On the
next page we give the quantitative justification.
In the three label case all other depths were at
most $C L$. Thus after the move, in both cases,
the remaining denominators obey (1).

#pagebreak()
= Reaching exact contacts

The gradient rows of the $G_l$ for two or three
contacts have least singular value at least
$e^(-C L)$ at our point. Indeed let $z_l=b_l/norm(b_l)^2$
and use the rows $z-z_l$ before multiplication by
$2 norm(b_l)^2$. The diagonal of their bilinear Gram
matrix has entries $G_l/norm(b_l)^2$. Its off-diagonal
entries differ from $-norm(z_l-z_r)^2/2$ by half
the sum of the corresponding diagonal entries.
The inverted site gaps are at least $e^(-C L)$.
The Gram determinant is therefore at least $e^(-C L)$
in modulus, by the same two and three column
calculation as for the $C_l$. Cofactors give the
claimed bound. Apply a right inverse to the desired
decrement minus the quadratic remainder. This is
a contraction in the ball of twice the right
inverse norm times the size of the decrement,
since the latter size is at most $3 e^(-T/100)$.
This proves the displacement estimates.

Continue the roots on $E$ along this segment.
In the two-label case the first derivatives of
the first sum in (7) are at most $exp(C L+T/30)$
by the original clearance $e^(-T/100)$ and the
displacement. With three labels they are at most
$exp(C L)$. Transport the second sum by keeping
its coefficients fixed and moving only the
polynomial columns. Thus (7) at the old point
implies (3) at the new one.

The argument of each continued root changes by
less than $1/100$. The relative word for $E$
before and after the move has at most $C n^(2/3)$
switches. Indeed discard the edges with absolute
$theta$ difference at least $1/4$ at either end,
using (5). On an undiscarded edge a switch would
force the two root rotations to differ by nearly
$pi$. This is impossible. Deleting labels does
not increase switches, so (2) follows, increasing
$C_2$ if necessary. This proves the claim.

#pagebreak()
= A small field boundary

Use the two rows and normalized curve of the #pa.
Choose a regular value
$
                     e^(-T-1)<r<e^(-T)
$
of $norm(H)$ on that curve. Let
$Omega={norm(H)<r}$. Its closure is compact.
On the boundary take
$
           dif mu_r=frac(1,2pi) norm(nabla log norm(H)) dif s
$
as in that paper. We have
$
     mu_r (cal(P))<=(1+T)e^(C L)                              quad (8)
$
for every packet $cal(P)$ specifying an open
half-plane through zero for each radical. Also
$
                 sum_P omega_P<=mu_r                          quad (9)
$
for one marked branch $P$ through each physical
equilibrium. Here $omega_P$ denotes harmonic measure
from $P$ in the component of $Omega$ containing it.

Indeed the proof on page fifteen there uses
$max(0,log(norm(H)/r))$, now at most $C L+1+T$
on each middle box instead of $C L$. The jump
of the normal derivative still charges the
boundary, the function still vanishes near
the base points and all area bounds are unchanged.
Applying the same cutoffs and summing proves
(8). The Green identity on page sixteen there
works at any such regular $r$, proving (9).

We will use only comparisons of subharmonic with
harmonic functions on open subsets of $Omega$.
These may have nonsmooth boundaries. All the
functions compared extend continuously to their
relative closures in $overline(Omega)$. Thus the
ordinary maximum principle applies on each piece.
There is no component without boundary by
compactness and the nonconstant map of each
curve component into affine space.

#pagebreak()
= The common output list

For the *output* concatenate the ordered lists
$S$ and $U$ into a single cycle. Every point with
at most $M$ switches in this order lies in a fixed
union of at most
$
                          n^C P(M)
$
packets. Indeed there are at most $2 P(M)$
sign words, by specifying the first bit and
the switching edges. Divide the $G_l$ directions
into eight equal half-open sectors. The sector
words come from the signs of $O(n)$ real linear
or affine forms of $(z,u) in CC^4$, including
zero signs. There are at most $n^C$ such words
by the hyperplane arrangement bound. The sector
word and the signs put each radical within
$pi/16$ of a specified direction. This proves
the assertion with room to spare in each open
half-plane.

Take continuous data $0<=F<=1$ on $partial Omega$,
equal to one on the closed angular windows just
described and zero off the union of packets.
This is possible by compactness, since the
radicals never vanish on the closure. Let $a$
be the harmonic extension to $Omega$.

We show that at every marked start
$
                         a(P)>=e^(-C J).                       quad (10)
$
Indeed if this holds, integrate $F$ against (9),
use (8) on the common list and absorb $n^C$ in
$e^(C L)$. This gives (4).

For the comparison fix
$
                   m=3+ceil(log_2 (2+D/T)).
$
By the depth bound on page five this allows
one preliminary step, then all possible doublings
of a maximum depth starting at $2T$, and a final
step to the field boundary. We have $m<=C J$.
We may assume $V$ nonempty in the description
of a maximum. For an empty list use only the
preliminary step, without a depth boundary.

#pagebreak()
= One comparison step

At a step starting at $P'$ use two lists of
labels. They are $S$ and a subset $I$ of $V$.
Use the rotations at $P'$ on page six and set
$
             U_0=frac(u_S,A(h))+frac(u_I,A(2T)).
$
We always stay where $s_i<=2T$ for $i in I$.
On $S$ the bound $s_i<=h+C L$ is automatic.
Thus $U_0<=2$ and $U_0 (P')>=0$.

We use continuous nonnegative subharmonic tests
$w<=1$ with $w(P')>=1/11$, positive only where
$U_0>=-9$. The positive part in the formulas
gives continuity also at the logarithmic zeros.
Every point where $w>0$ on the closure satisfies
the single list estimates on page six for *both*
lists, since each normalized term is at most
one. Thus from $P'$ to such a point the two
relative words have switch counts at most
$
                      C B(h), quad C B(T),                     quad (11)
$
respectively, using $B(2T)<=2B(T)$.

*Preliminary step.* At a marked start with all
$s_i<2T$ on $V$ take $I=V$, and work where those
strict bounds hold in $Omega$. Use
$
                       w=(1+U_0)_+ /3 .
$
A boundary point with $w>0$ either belongs to
$partial Omega$ or has maximum depth $2T$ on $V$.
In either case (11) holds. If a marked start
already has maximum at least $2T$, skip the
preliminary step.

The switch count of a product of sign words on
the same list is at most the sum of their counts.
In particular at any start of a later step reached
by these positive tests, the switch count on $S$
is at most $C m B(h)$, since all the initial
radicals are positive real.

#pagebreak()
= Keeping a set of labels fixed

At the first interior start with maximum at least
$2T$ on $V$, take all vertices in $V$ with $s_i>=T$
there. There are at most three. Let $Z$ be their
union of reachable sets in our graph, so
$abs(Z)<=3 b$. Use the *same* $Z$ for all later
steps on this history, always taking
$
                I=V without Z, quad x=max_(j in Z) s_j .
$
Then $x$ is subharmonic since each $s_j$ is
harmonic on the curve. At the step start $P'$
we have $x_0=x(P')>=2T$ and $s_i<T$ on $I$.

Work on the open part of $Omega$ with
$
                x_0/2<x<2x_0, quad s_i<T quad (i in I).
$
Here use
$
           w=frac(1,11) (1+U_0+8(x/x_0-1))_+ .
$
It has the properties on page eleven and is
zero on the lower side $x=x_0/2$. At any point
of the closure with positive $w$ we cannot
have $s_i=T$ for an $i in I$. Otherwise choose
$j in Z$ giving the maximum $x>=T$. The switch
count on $S$ is still at most $C m B(h)$ by
(11). Take $C_2$ sufficiently large to apply
page seven. The resulting edge from $j$ to $i$
contradicts reachability.

Thus any boundary point with positive test is
either on $partial Omega$ or an admissible start
of another step with the same $Z$ and twice the
maximum. In particular a change of which vertex
attains the maximum poses no difficulty.

#pagebreak()
= Backward comparison

At a terminal point on a positive history the
switch count on $S$ is at most $C m B(h)$. On
$I$ it is at most $C m B(T)$ by the same addition
of relative switch counts, since in a preliminary
step deletion down to $I$ cannot increase the
count. With no later steps take $I=V$, $Z=emptyset$.
Reinsert the labels of $Z$ and $R$ in the weak
cycle. Each insertion adds at most two switches.
Concatenation with $S$ adds at most two more.
Since $B(h)<=10B(T)$, the switch count on page
ten is at most $M$ for $C_3$ sufficiently large.
In particular $F=1$.

At a step with at most $d$ steps left including
the current one, the harmonic function $a$ is
at least $11^(-(d-1))$ at each boundary point
with $w>0$. This follows by backward induction
using the terminal assertion and the possible
next starts. Elsewhere on the boundary $a>=0$.
Hence $a>=11^(-(d-1))w$ throughout the step
domain. At the start it is at least $11^(-d)$.
This proves (10), and with it the theorem.

== Which contacts matter?

The estimate does not require the absence of
two simultaneous very small distances. In a test
for $j arrow.r i$, one of the two weak terms has
to be negligible at the crossing. That is why
the corresponding column is absent from the
span in (3). The #sx shows why the possibility
of moving a very small distance to a new label
deserves attention. Here the strengths are held
fixed throughout the motion.
