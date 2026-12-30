#set document(title: "A near-linear strength cutoff for high precision on the Coulomb curve")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let ascale = link("maxwell-activity-scales.typ")[scale estimate]
#let va = link("maxwell-visible-activity.typ")[normal coefficient test]
#let am = link("maxwell-active-minors.typ")[active pole estimate]
#let aw = link("maxwell-active-witnesses.typ")[stationary witness proof]
#let sc = link("maxwell-signed-core.typ")[small core proof]
#let pa = link("maxwell-polar-area.typ")[polar area proof]
#let pj = link("maxwell-pair-jensen.typ")[boundary comparison]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball proof]
#let rd = link("maxwell-ruling-data.typ")[radial estimates]
#let ii = math.upright("i")
#let wedge = $∧$

= Suppression to high precision

We work with the counting curve for real
equilibria of signed point charges in
space. The sites must have inverse
polynomial four-column margins. The
nonzero strengths can have arbitrary
ratios and can also be complex.

On large connected sets at high Green
levels, one can omit all the strengths
of magnitude at most
$
                       exp(-n log^2000 (n+2))
$
after normalizing the largest to one.
The resulting field error is at most
$
                       exp(-n log^100 (n+2)).
$
We give a family of such bounds on paper.
They include estimates with fixed powers
of $n$ just above one in both exponents.

The #am starts suppressing the terms
sooner, with a much larger field error.
Here we use the #va with the parameters
of the #ascale. This lets us read the
depth of the lost square from the field
of the other charges after projection.
The resulting test is supported away
from the boundary of a depth interval.

We do not bound how often an omitted
charge can have a small distance square
or how many signs it can take in a
collection of possible motions.

#pagebreak()
= Setup

Take $n>=4$ real sites $p_i$ in the unit
ball of dimension three, and a fixed
$A>=1$. Require least singular value at
least $(n+2)^(-A)$ for every four distinct
columns among
$
              (1,p_i,norm(p_i)^2), quad (0,0,1),
$
using zero middle block in the last
column. Use nonzero complex strengths
$abs(q_i)<=abs(q_1)=1$. Write
$
 ell=log(n+2), quad D_i=-log abs(q_i), quad
     b_i=p_i-p_1, quad k_i=norm(b_i)^2, \
            y_i=b_i/k_i quad(i!=1).
$
As in the #pa use the normalized polar
curve with two fixed rows on the field.
Use complex bilinear products and
Hermitian norms. Write
$
 z in CC^3, quad u=z dot z, quad
 G_i=1-2 b_i dot z+k_i u=v_i^2!=0, \
 v_1=1, quad s_i=-log abs(G_i), quad C_i=(z-u b_i,z times b_i), \
     lambda_i=frac(q_i,v_i^3), quad W_i=lambda_i C_i,
                          quad H=sum_i W_i .
$
Take the domain $Omega={norm(H)<r_0}$
of the #pa with regular $1<r_0<2$.
Use $g$ for the sum of positive Green
functions with unit log poles at one mark
per distinct off-site real equilibrium.
Such a mark has $v_i>0$ and
$
                    z=frac(x-p_1,norm(x-p_1)^2)
$
for the equilibrium $x$.

#pagebreak()
= The theorem

Fix $m>=1$ and take
$
     ell^100<=r<=n^(1/250), quad Y=n/r^4, quad
                      B=ceil(exp(n^(0.005))).
$
Take any connected $S$ with
$
             g>=exp(Y) quad "on" S, quad
                 "diameter of" z(S)>=exp(-n^m) .
$

*Theorem.* For all sufficiently large
$n$ depending only on $A,m$, everywhere
on $S$,
$
   n r^20<=D_j<=B quad ==> quad
                         abs(lambda_j)<e^(-2 n r),           quad (1) \
   D_j>=n r^20 quad ==> quad
                         norm(W_j)<e^(-1.5 n r).            quad (2)
$
Thus for the fixed sublist
$I_*={i:D_i<n r^20}$ we have
$
                  norm(sum_(i in I_*) W_i)<=e^(-n r).        quad (3)
$
In particular $r=ell^100$ gives the claim
on page one. For every fixed
$0<epsilon<=0.08$, taking $r=n^(epsilon/20)$
gives the cutoff $n^(1+epsilon)$ and
log precision $n^(1+epsilon/20)$.

For a fixed $r$ the estimates hold at all
but $exp(2Y)$ marks. Use a regular level
in $[exp(Y),2exp(Y)]$. As on page three
of the #am, in smaller components above
it the roots stay in the right half-plane
up to the boundary with at most one
exceptional label per mark. The packet
bound (1) of the #ee then charges at most
$n^C exp(Y)$ marks on all these components.

#pagebreak()
= Scales and nearby points

We follow pages four through eight of
the #am. On $overline(Omega)$ we have
$
 norm(H)<=r_0 e^(-g), \
 norm(z)+max_i (abs(G_i)+norm(W_i))<=n^C, \
                        -C ell<=s_i<=D_i+C ell .            quad (4)
$
Use $C$ for changing constants depending
only on $A,m$. Above any lower level of
$g$ less than $exp(Y)$ take the component
containing $S$. Use its closure for maxima.

Choose fixed many regular levels between
$exp(Y/4)$ and $exp(Y)$ with successive
ratios at least $exp(c Y)$ for a sufficiently
small fixed $c>0$. Recall $Y>=n^(0.984)$.
For any two such levels $F<F'$ call a
point of $g>=F'$ exceptional if from it
a packet has probability at least
$
                            exp(-c Y/4)
$
at exit from $ {g>F}$. A packet specifies
an open half-plane through zero for
each $v_i$. The exceptional projections
lie in balls of total radii at most
$exp(-exp(c Y/2))$ by (5) of the #ee.

Every point of our closed upper component
has a nonexceptional replacement inside
the component within $2e^(-4B)$ in $z$,
by connectedness and the diameter
assumption as on page five of the #am.
This changes $s_i$ by at most $e^(-2B)$
for $D_i<=B$ by (4). The same replacement
works to avoid the balls in (3) of the
#pj with $theta=0.005,rho=0.84$.

#pagebreak()
= Very small terms and the vertex

Throughout our component above
$exp(Y/2)$ every term with $D_i>B$ has
$
                        norm(W_i)<=exp(-n^2) .               quad (5)
$
Use the #aw with field exponent two,
exactly as on page four of the #sc.
One may take $alpha=0.983$ in that
argument since $Y>=n^(0.984)$. The
connected component still contains $S$.
In particular all its needed diameter
bounds hold.

Use four regular levels $F_0<F_1<F_2<F_3$
between $exp(Y/2)$ and $exp(Y)$, leaving
two further levels for the vertex argument
between $exp(Y/4)$ and $exp(Y/2)$.
Use the ratios on page four, writing
$V_l$ for our open component above $F_l$.

For $j!=1$ with $D_j<=B$ we have
$
              s_j<=2D_j/3+C_1 ell quad "on" overline(V_0).   quad (6)
$
Indeed at $s_j>2D_j/3+C_2 ell$ for
large fixed $C_2$ the bound on $W_j$
forces $norm(C_j)$ small. Thus we are
in a small inverse polynomial ball about
$y_j$ by the inequality on page five
of the #am. There all other roots stay
within single half-planes along any
path in the closed ball by separation.
If the depth exceeds this threshold by
two, replace to avoid exceptional points
for the two further levels. Stop at the
lower level or the threshold. Harmonicity
and (4) give probability at least $1/(2B)$
for level exit, using only four packets.
This contradicts nonexceptionality.

#pagebreak()
= A cap with controlled exterior squares

Suppose (1) fails for $j$ somewhere in $S$.
Put
$
      m_*=2D_j/3, quad tau=n r^(1.25), quad
                      R=n r^5 .
$
Then there is a point of $V_3$ with
$s_j>=m_*-2 n r$. On the cap
$
       Q in overline(V_1), quad s_j>=m_*-tau                 quad (7)
$
we claim for $i!=j$ with $D_i<=B$ that
$
           s_i<=C ell^9+C (1+D_i) tau/D_j + C/B .            quad (8)
$
This is the argument on pages six and
seven of the #am. Replace to avoid the
exceptional balls of the #pj for $F_0,F_1$.
For both depths above $K=C_0 ell^9$
use (6) there on the component of
$s_i,s_j>K$ in $V_0$. As upper bounds
on the two faces use
$
     X_j=m_*+C_1 ell, quad X_i=max(K+1,2D_i/3+C ell).
$
These are valid by (6) and the column
bounds at pairs. Since $X_j-K>=D_j/2$
for large $n$, the estimate after
multiplying by $X_i-K$ gives (8).
The replacement changes these depths by
at most $e^(-2B)$, negligible against
the displayed error even after allowing
a factor $O(B)$.

This proof of (8) uses no lower bound
on the contribution at the second label.
The cap width can be taken larger than
the initial loss in the depth at $j$.

#pagebreak()
= Which charges to retain

Take
$
             I={i!=j:D_i<=R} .
$
In particular $1 in I$. On (7) we have
$
       s_i<=n r^(-12.5)-1 quad (i in I), \
       norm(H_I+lambda_j C_j)<=e^(-0.9R),
                     quad H_I=sum_(i in I) W_i .              quad (9)
$
For the first bound, (8) uses
$
             R tau/D_j <= n r^(-13.75).
$
This is $o(n r^(-12.5))$ and even at the
largest $r$ the latter quantity dominates
every power of $ell$. For $R<D_i<=B$
outside $j$ we have instead $s_i=o(D_i)$
uniformly. Thus those terms cost at most
$exp(-0.99 D_i)$ each by (4). Use (5) for
the remaining terms, and (4) at the given
levels for the full sum. This proves (9).

We choose a point $Q_0 in V_2$ away from
a small ball about $y_j$, nonexceptional
for $F_1,F_2$, with
$
        s_j>=m_*-C n r, quad norm(z-y_j)>=n^(-C).           quad (10)
$
Indeed first replace the point in $V_3$
from page six to ensure nonexceptionality
for $F_2,F_3$. If it lies near the vertex,
the following stopping argument suffices.

#pagebreak()
= Choice of a chart

Take an inverse polynomial ball as on
page five. If inside, stop when reaching
its sphere, leaving $V_2$ or reaching
$s_j=m_*-100 n r$. The last event has
probability less than $1/10$ by (6) and
harmonicity applied to $m_*+C_1 ell-s_j$.
Exit from $V_2$ while still in the closed
ball costs $o(1)$ by the four packets and
nonexceptionality. Thus we can obtain
a point in $V_2$ at least the ball radius
away, with the stated order of depth loss.
Replace again for $F_1,F_2$ by page four.
This proves (10), including when starting
outside the ball.

Set $Z=z-y_j$. Choose a fixed real
orthonormal frame such that at $Q_0$
$
                  abs(y)>=n^(-C), quad y=(Z_1-ii Z_2)/2 .
$
Signed permutations suffice by (10).
Let $U$ be the component through $Q_0$
of the open set in $V_1$ given by
$
           s_j>m_*-tau, quad abs(y)>exp(-ell^4).             quad (11)
$
Its closure is contained in (7). Use the
coordinates
$
      t=frac(Z_3,2y), quad nu(t)=(1-t^2,ii(1+t^2),2t),
                       quad e=(1,-ii,0) .
$
In particular $abs(t)<=exp(2 ell^4)$ and
$abs(y)<=n^C$ on this closure. The lower
bound in (11) also lets us quantify the
normal displacement in this chart.

#pagebreak()
= Projecting to the cone

On $overline(U)$ use
$
             hat(z)=y_j+y nu(t), quad
                  z=hat(z)+frac(G_j,4 k_j y)e .
$
This identity follows by taking the
square and the coordinate $Z_1-ii Z_2$
or from page eleven of the #rd. We have
$
                   norm(z-hat(z))<=e^(-D_j/2)               quad (12)
$
by (11), since $tau=o(D_j)$. Thus
$norm(hat(z))<=n^C$. Put hats on the
squares, columns and field terms at
the projected point. Continue the roots
on $I$ by ratios near one. Their new
depths are at most $n r^(-12.5)$ by
(9), and
$
   norm(hat(H)_I-H_I)<=exp(-0.4 D_j).
$
Indeed along the short segment (12)
the squares change by at most
$n^C exp(-D_j/2)$ and the derivative
cost for this field is at most
$exp(C n r^(-12.5))$.

Also, at the true points,
$
        -1.5 tau <=log abs(lambda_j)
                           <=C ell                           quad (13)
$
by (6), (7). Thus changing the column
$C_j$ to $hat(C)_j$ at the *same*
multiplier costs at most $exp(-0.4 D_j)$.
By (9), since $D_j>=n r^20$, we obtain
$
           norm(hat(H)_I+lambda_j hat(C)_j)<=e^(-0.8R).     quad (14)
$
The multiplier was not evaluated at
a vanishing square.

#pagebreak()
= Reading the depth

Use $B_j=hat(C)_j/y$ and the row
$L$ on page three of the #rd with
$L B_j=1$. Define
$
        F=hat(H)_I wedge B_j , quad
                      lambda=frac(L hat(H)_I,y).
$
The row has bounded norm, and
$norm(B_j)$ costs at most $exp(C ell^4)$.
Thus
$
       norm(F)+abs(lambda+lambda_j)<=e^(-0.7R),             quad (15) \
       abs(log abs(lambda)-log abs(lambda_j))<=e^(-R/2) .   quad (16)
$
For the latter use (13) and
$tau=o(R)$. In particular (1) of the
#ascale holds since
$
   n r^(4.5)=o(R), quad tau=o(n r^(1.5)) .
$
The actual roots for all labels are the
original $v_i$ on $overline(U)$. Their
squares differ from the projected
$hat(G)_i$ by at most $n^C exp(-D_j/2)$
by (12) even at $j$. The required angle
agreement on $I$ follows from the same
root continuation as above.

Choose a constant $C_3$ large enough that
$log abs(lambda),log abs(y)<=C_3 ell$
throughout $overline(U)$. Put
$
 h=frac(log abs(lambda)-C_3 ell,4 tau)
                 +frac(log abs(y)-C_3 ell,4 ell^4).          quad (17)
$
This function has the prescribed form
on the cone graph with the roots on $I$.
In particular its recovery does not
require knowing the original value of
$v_j$.

#pagebreak()
= Exits

We have $-1<=h<=0$ by (11), (13), (16).
At any internal boundary point of $U$
in $V_1$ one inequality in (11) is an
equality. In the first case
$log abs(lambda_j)=-1.5 tau$, in the second
$log abs(y)=-ell^4$, so $h<=-0.2$.
At $Q_0$, by (10) and (16),
$
 abs(h)<=C(r^(-1/4)+ell^(-3))=o(theta^2), quad
                       theta=frac(250 log r,ell).
$
This uses $r>=ell^100$ and the lower bound
on $abs(y)$ there.

Apply the #ascale on $overline(U)$ with
one input window containing $Q_0$ in its
true root directions. Its continuous test
is subharmonic in $U$ since $y,t$ are
holomorphic there. It vanishes on the
internal boundary just described. Thus at
exit from $V_1$ the output list has
probability at least $exp(-n/r^(4.5))$.
Indeed extend the test by zero in
$overline(V_1)$ off $overline(U)$, using
zero on internal boundary points. At a
boundary point on $partial V_1$ where
both inequalities are strict, the same
component occupies the entire nearby
interior side by regularity. Thus the
extension is continuous and the submean
inequality applies at $Q_0$.

There are at most $exp(n/r^(4.5))$ output
windows, each in a packet. Consequently
some packet has probability at least
$exp(-2 n/r^(4.5))>exp(-c Y/4)$. This
contradicts nonexceptionality, proving
(1). Equations (4), (5) now give (2),
and summation gives (3).
