#set document(title: "Relative field tests at many Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let mp = link("maxwell-marker-promotion.typ")[promotion theorem]
#let fx = link("maxwell-flat-exchange.typ")[flat example]
#let cj = link("maxwell-contact-jets.typ")[contact jet theorem]
#let po = link("maxwell-pair-omission.typ")[pair omission argument]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair theorem]
#let cp = link("maxwell-complex-planes.typ")[complex plane theorem]
#let aw = link("maxwell-active-witnesses.typ")[active contact theorem]
#let pw = link("maxwell-polynomial-window.typ")[polynomial window argument]
#let pa = link("maxwell-pair-ascent.typ")[two-contact ascent]
#let cc = link("maxwell-cone-clearance.typ")[cone clearance theorem]
#let card = math.op("card")
#let flatmatrix = math.mat(($tau$, $-3$, $0$), ($-3$, $-2tau$, $0$), ($0$, $0$, $tau$))
#let ii = math.upright("i")

= Relative field tests

At inverse polynomial site margins and
with arbitrary strength ratios, we give new
necessary conditions for exponential growth
of the count of signed Coulomb equilibria.
We test the field and potential near two
or three vanishing distance squares with
the corresponding charges omitted.

The #fx passes the earlier static tests
by making the exterior field tiny on an
entire region. We divide by a local size
of that field. This requires retaining
more exterior charges. We still control
the number of switches in their signs.

For example at a triple, in a suitable
basis at most one exterior field coefficient
can be substantial on the local scale.
At a pair either the exterior field itself
is relatively small, or many derivatives
along the conic must be small. The tests
use neither a lower bound on the charge
magnitudes nor a rank assumption on the
field derivative.

This is a paper proof. There is no general
bound here on the number of contacts
passing the new tests.

#pagebreak()
= Configuration

Use the data on page two of the #mp. In
the real unit ball in three dimensions take
$n$ sites $p_l$, with each four distinct
columns among
$
             (1,p_l,norm(p_l)^2), quad (0,0,1)
$
of least singular value at least $(n+2)^(-A)$
for fixed $A>=1$, with zero middle block
at infinity. Use complex charges with
$0<abs(q_l)<=abs(q_1)=1$. Count the distinct
real solutions off the sites, assigning a
value at each by
$
 sum_l q_l frac(x-p_l,norm(x-p_l)^3)=0, quad
          w(x)=lr((sum_l frac(q_l,norm(x-p_l))))^2 .
$
Write $ell=log(n+2)$. Fix $epsilon>0$,
$2/3<beta<1$, $0<rho<beta$, and set
$
 T=n^beta, quad R=n^rho, quad D_l=-log abs(q_l), \
 S={l:D_l<10T}, quad W={l:D_l>=10T}, \
                        V={l:D_l<=n^1002}.
$
Use the cyclic order on page nine of the
#po, restricted separately to $S$ and to
$W inter V$. Deletion within either order
joins across the deleted labels.

Constants may depend on these fixed
parameters. We take $n$ sufficiently large
in terms of the same parameters. The
particular power 1002 can be increased
to any larger fixed integer.

#pagebreak()
= Contact data

In $CC^3$ use bilinear products and
Hermitian norms, writing
$
 b_l=p_l-p_1, quad u=z dot z, \
 G_l=1-2 b_l dot z+norm(b_l)^2 u, quad
                  C_l=(z-u b_l,z times b_l) .
$
Test a pair $i,j in W$, $i!=j$, $D_i,D_j<=n^B$.
Use either $I={i,j}$ or $I={i,j,k}$ with
$k!=1,i,j$ and $D_k<=n^(B')$, where $B'>B$
and $B>=1002$ are sufficiently large fixed
integers. Use respectively
$
                  M=T quad "or" quad M=T^(1/3).
$
Take $E=V without I$. At $z_0$ require
$
    norm(z_0)<=n^(C_1), quad G_a=0 quad (a in I), \
      abs(G_l)>=exp(-2M^(1/3)) quad (l in E).                quad (1)
$
For a triple require also $D_k>=M$ and
$abs(G_l)>=n^(-C_1)$ outside $I$ on the
*entire* array. For a pair there is no
clearance test outside $V union I$.

Choose roots $v_l^2=G_l$ on $E$, $v_1=1$.
On the two restricted cycles count switches
of the signs
$
         frac(v_l,sqrt(abs(G_l))) exp(-ii arg(G_l)/2),
                         quad 0<=arg(G_l)<2pi .
$
Require at most $C_1 T$ on $S inter E$ and
$C_1 (T+r)$ on $W inter E$, with $r$ specified
below.

#pagebreak()
= The local scale

Continue the choices on $E$ on the closed
ball about $z_0$ of radius
$
              a_0=exp(-10 M^(1/3)).
$
This is possible by (1) and polynomial
derivative bounds. Write
$
 U_E=sum_(l in E) q_l/v_l, quad H_E=sum_(l in E) q_l C_l/v_l^3,
 quad B_E=u U_E^2, \
          Lambda=max_(norm(z-z_0)<=a_0) norm(H_E (z)).
$
We will have $Lambda>0$. Require
$
                      abs(q_a)<=Lambda e^(-4M/3)
                                    quad (a in I).           quad (2)
$
Use all maximizing charts and choices of
rows at $z_0$ as on pages three and four
of the #cj. In detail, use the $G_a$ on
$I$ as local coordinates together with
$t=z_nu-(z_0)_nu$ at a pair, maximizing
absolute Jacobian determinant. Use a
maximal absolute square minor of the
columns $C_a$ at the center to write
$
                H_E=sum_(a in I) C_a E_a+E_perp .
$
The indicated rows of $E_perp$ are zero.
The decomposition is holomorphic nearby,
with the row choice held fixed.

For a specified $w in CC$ require at $z_0$
$
   norm(E_perp)+abs(B_E-w)<=Lambda e^(-M/2) .                quad (3)
$

#pagebreak()
= The relative jets

Replace each $G_a$ in the local coordinates
by $v_a^2$. For every $h in I$, let $y$ be
the two variables other than $v_h$. Form
the holomorphic list
$
 cal(F)_h=frac(1,Lambda) lr((
     E_perp, (v_a^3 E_a)_(a in I without {h}),
                    u (U_E-sum_(a in I) G_a E_a)^2-w
                      )) .                                  quad (4)
$
There is just one power of $Lambda$ also
in the last denominator.

For sufficiently small absolute $xi>0$
take all integers
$
        1<=K<=M^xi, quad K(K+6)<=Q<=M^(3xi).
$
Use the Taylor matrix of the list at the
origin with $v_h=0$. The rows are all
monomials through total degree $Q$ in $y$.
The columns are the coefficients of
$
                 y^alpha f(y,0), quad abs(alpha)<=Q,
                            quad f in cal(F)_h .
$
Require for every minor of size
$binom(Q+2,2)-K$
$
                      abs("minor")<exp(-M^(1/2)).            quad (5)
$
Tests (3), (5) use every maximizing choice.
They are at the same point and with the
same roots for every test of this contact.
The choice of $h$ ranges over the whole
contact, including any third label.

#pagebreak()
= The count

Use the undirected graph on $W$ joining
$i,j$ when some such data pass the tests
on pages three to five. The constants
$B,B',C_1$ are common to the graph.

*Theorem.* There are fixed choices of
these constants and of $delta>0$ such
that with
$
                    r=floor(delta n/ell^9)
$
at all but $exp(epsilon n/2)$ solutions
every deletion of at most $r$ vertices
in the graph at $w(x)$ leaves maximum
degree greater than $r$.

The theorem includes singular real zeros.
It gives more than $delta^2 n^2/(2ell^18)$
edges at each of the indicated solutions
by counting vertices of degree at least
$r+1$ before deletion. One can retain at
least $c n^2/ell^18$ pair witnesses or
that many triple witnesses at mutual
distances at least $n^(-C)$ in $z$. In
fact if four distinct edges have witnesses
in a single ball of sufficiently small
inverse polynomial radius, at least four
distinct labels have small squares at
the center, impossible by the margin.
Keep the more numerous kind and select
greedily, as on page nine of the #cj.

Thus a uniform $o(n^2/ell^18)$ bound on
the number of edges at physical values
for all fixed choices of the test constants
would imply a subexponential count.

#pagebreak()
= More signs on the input paths

Use the paths in the proof of the #mp,
restricted to the large components on
page five there. We claim one can add the
following requirement at the endpoint,
$
            C_2 (T+r) " switches at most on " W inter V.   quad (6)
$
Here and on page three we use $C_1$ large
after $C_2$. We justify this strengthening
before any projection to exact contacts.

In the proof on pages eight to fifteen
there take the first gap exponent $c$
larger than 1002 as well as meeting the
other requirements. Then the first retained
list and all subsequent ones in the #pw
contain $V$. In preliminary and single
marker steps the sublist of their $I$
in $W inter V$ acquires at most
$
               C frac(n^(2/3) ell+T,1+log(1+T/(n^(2/3)ell)))
                               <= C' T/ell
$
relative switches per step. This uses the
bound on page nine of the #pw and deletion
in the cyclic order. Keep the same $I$
through a stage. Thus the $O(ell)$ steps
in the stage cost $O(T)$ switches. Restoring
the exceptional labels in their $J$ costs
$O(1+r)$ switches *once* for the whole
stage, since the $J$ list is fixed there.
The same bounds apply to the preliminary
step. The three-distance step costs just
$O(n^(2/3))$ on either sublist, by page
thirteen of the #mp.

#pagebreak()
= Relative signs at two small distances

For the #pa we use a refinement of the
test on pages six and seven there. The
visible list there includes $V$, since
its parameter $B$ can be taken at least
1002. Fix a launch and, on the tested
labels in (3) of the #cc, keep its actual
signs as initial data for relative switches.
The output list of angular windows can
still be the common one for the specified
input window in the ascent.

In fact on the good paths of the winding
proof, besides the output window we have
at most $C n^(2/3) ell^3$ relative switches
on the tested list. To check this, use
(32) of the #cc at its parameter $n+2$.
There are $O(ell^3)$ visited squares,
hence that many unvisited occupied leaves
or visited terminal squares in the pruned
tree. Discard the terminal exceptions and
the anchor and the two specified contacts.

Order the two roots of each quadratic in
(7) there as on page nine of the #po. The
squares apply to exactly these roots, even
when the moving parameter has been tilted.
Changing either leaf between consecutive
labels costs $O(n^(2/3) ell^3)$ edges in all,
by the crossing test in that order.
For two labels with the same ordered leaves
the changes in arguments of the distance
roots agree within $1.2$ radians modulo
$2pi$. We give the details since a list
bound alone would not imply (6).

#pagebreak()
= Preserving the estimate in the test

As on page eleven of the #po, each of
the two factors for a mark differs from
the corresponding factor for its leaf
center by a factor within $1/4$ of one.
This holds throughout the path. For an
argument change of a square root this
costs at most $arcsin(1/4)$ per factor per
label. The correction from the exact conic
is less than $1/100$ at this accuracy by
the inverse polynomial clearances and the
depths on page six of the #pa. The common
denominator has the same continuation
for all labels. This proves the stated
bound, also with both endpoints evaluated
on the original graph.

In the disk envelope proof of the #cc
use payoff one on the good outcomes from
this launch and zero off a sufficiently
small fixed angular neighborhood of them,
for instance of radius $1/100$ per root.
Use distance to their closure to make the
payoff continuous. The same lower bound
holds at the launch by the very same
probability estimate. Only this lower bound
is needed on page ten of the #pa. The
support still lies in the prescribed
enlarged list, and smoothing on page seven
there adds at most $1/100$ to each angle.
One may fix a full lift at launch and
take the same maximum over lifts as there.
Thus the agreement on the retained edges
survives with tolerance $1.3$.

#pagebreak()
= Adding the costs

Also discard the edges on which half the
arguments of the squares, taken using
$[0,2pi)$, differ by more than $1/4$ at
either launch or output. This costs
$O(n^(2/3))$ by (5) of the
#link("maxwell-contact-transfers.typ")[cyclic estimate].
A relative switch on a remaining edge
would require angular distance at least
$pi-1/2$ between the two root rotations.
This proves the relative switch bound
on the positive set of the smoothed test.
The argument allows limits of good
outcomes, since for fixed $n$ one can
hold the discarded edges fixed along a
subsequence before the final angular
discard.

All other uses of the test in the #pa
need only its range, smoothing estimates,
value at launch and the common list.
Thus the cost for its $O(ell)$ steps in
each stage is $O(n^(2/3) ell^4)=o(T)$.
The prescribed power changes and the
number of stages on page fifteen of the
#mp are fixed independently of $r$.
Multiplication of relative words adds
their switch bounds. This proves (6)
by the counting proof there, with the
same order of log cost. One uses the graph
of paths with the extra condition when
choosing the neighbors in that proof.

Take $B$ sufficiently large for all
endpoint depths in that construction.
The choice of $B'$ for the third label
does not enter the counting argument.

#pagebreak()
= Projecting and choosing a third label

Work from any of these path edges. On
its large component we have the bounds
on pages five and six of the #mp. At
its endpoint $z_*$ both $s_i,s_j>=T$.
For the moment fix any $B'>B$. If there
is some $k!=i,j$ with
$
                D_k<=n^(B'), quad s_k>=T^(1/3),
$
it is unique, distinct from one. Take the
triple and work on the full list, denoted
here by $P$. Otherwise take the pair and
use $P={l:D_l<=n^(B')}$. At the endpoint
all labels of $I$ have $s_a>=M$. Those
of $P without I$ have $s_l<=M^(1/3)$
for large $n$, by the choice for pairs
and the four-column bound for triples.

Project to exact contacts $G_a=0$,
$a in I$, moving by at most $n^C e^(-M)$
to $z_0$. Use pages ten and eleven of
the #cj. The gradients of the small
squares have right inverses of polynomial
size, by the Gram matrix with off-diagonal
entries given, up to scale and small
errors, by negative squared site gaps
after inversion. Their quadratic remainders
give the projection by contraction.
On the entire segment the columns of $I$
have least singular value at least $n^(-C)$
by the geometry there. In particular
$abs(q_k/v_k^3)<=n^C$ at the endpoint in
the triple case, giving $D_k>=M$.

#pagebreak()
= Keeping the partial list accurate

Continue the roots of $P without I$ from
the endpoint along the segment. The
clearance of (1) holds on this whole
sublist. For a triple all losses are
polynomial. For a pair use
$abs(G_l (z_*))>=exp(-T^(1/3))$ and the
much smaller displacement. The rotations
are less than $1/100$, adding $O(n^(2/3))$
switches by page nine of the #po.

Write $H_P,B_P$ as on page four with
the subscript changed. For a triple the
path gives
$
         norm(H_P)+abs(B_P-w(x))<=exp(-exp(c n))             quad (7)
$
for some $c>0$. For a pair we can have
the following on the entire path, for
any fixed power $a$ chosen before $B'$,
$
               norm(H_P)+abs(B_P-w(x))<=exp(-n^a).           quad (8)
$
Indeed apply the #aw with exponent $a+2$
and diameter parameter one to the same
large closed component. Take $B'$ sufficiently
large for that theorem. Each removed field
term has norm below $exp(-n^(a+2))$.
Each removed potential summand $q_l/v_l$
has modulus at most $n^C e^(-D_l/2)$ by
(4) of the #mp. All terms and $u$ have
polynomial bounds. This proves (8) after
increasing $B'$.

In particular there is no need to invert
a third strength without a depth bound.
The required pair precision will depend
only on the pair depth cutoff and geometry.

#pagebreak()
= A lower bound for the local size

On the ball of page four the terms on
$P without (I union E)$ cost at most
$exp(-frac(n^1002,2))$ in both field and potential
sum by their depths and the clearance.
We claim
$
       exp(-n^700)<=Lambda<=exp(C M^(1/3)).                 quad (9)
$
The upper bound is immediate from (1).
For the lower bound apply page two of the
#cp to $E$ at $z_0$, with anchor one
and input scale $n^2$. The separations
follow from the site margins, all of
which persist on deleting sites. There
is no lower bound needed on the other
charges. All the required spatial and
denominator bounds hold by (1).

In that result take order $Q=2K$ with
its defect $K=O(n^98)$. This gives a
minor of positive size $O(n^196)$ with
modulus at least $exp(-Q^6 n^2)$. If
$Lambda<exp(-n^700)$, each entry in the
minor has modulus at most
$
                 Lambda (C/a_0)^Q<exp(-frac(n^700,2))
$
by Cauchy in its two-frame. The factorial
in the determinant bound is harmless.
This contradicts the minor bound for large
$n$. This argument also works with just
the anchor, when the field is linear.

#pagebreak()
= The contact coefficients

Use a sufficiently large $a>1002$ in (8).
By (7) or (8), the field at $z_*$ satisfies
$
 norm(H_E+sum_(l in I) C_l q_l/v_l^3)
                           <=exp(-frac(n^1002,3)) .
$
Apply the column inverse and (9) to get
$
            abs(q_l/v_l^3)<=n^C Lambda quad(l in I).
$
Since $s_l>=M$, this gives (2) and
$abs(q_l/v_l)<=n^C Lambda e^(-M)$.
Thus at $z_*$, for every maximizing row
choice at $z_0$,
$
   norm(E_perp)<=exp(-frac(n^1002,4)), \
   abs(B_E-w(x))<=Lambda exp(-M+C M^(1/3)) .
$
Use the same inverse at the nearby point,
meaning inversion of the same rows there.

In the concentric half ball the derivative
of $E_perp$ costs $n^C Lambda/a_0$ by
Cauchy and the column bounds. Moreover
$
       dif B_E=2 U_E ((H_E)_1-2 z times (H_E)_2) dot dif z    quad (10)
$
in the two blocks, by differentiation as
on page seven of the #po. Thus
$norm(dif B_E)<=Lambda exp(C M^(1/3))$
even across $u=0$. Integrate along the
segment of page eleven to obtain (3).

The factor $Lambda$ in (10) is essential
when the two potential values are themselves
much larger than this field scale.

#pagebreak()
= A bounded holomorphic list

Use the coordinates on page five with
origin at the contact. On the polydisk
of radius $exp(-30 M^(1/3))$ these are
holomorphic substitutions into the half
ball of page fourteen. Indeed the original
coordinate inverse has polynomial bounds
on an inverse polynomial ball by the
same geometry as on page eleven. Taking
contact squares only decreases the sizes.
The same row inverse has polynomial bounds
there. Consequently
$
  norm(E_perp)+sum_(a in I) abs(E_a)<=n^C Lambda .
$
Also $abs(U_E)<=exp(C M^(1/3))$, by the
clearances on the ball. Thus (10), (3)
and the bound on $Lambda$ give
$
                         norm(cal(F)_h)<=exp(C M^(1/3))       quad (11)
$
on the polydisk. In fact the term from
$B_E-w$ uses (10) on the half ball,
and each other term in the last numerator
of (4) contains at least one $E_a$.

Before traversing the path backwards, the
endpoint lies within $exp(-M/3)$ of the
origin in these coordinates. Use its
actual contact roots, and in the pair
case the displacement bound for $t$.
These estimates are uniform in the charts.

#pagebreak()
= Restoring the charges

Fix one $h$. First restore the exterior
to $P without I$ with the choices from
page twelve. Denote the new functions
in the numerator by tildes. In (4) with
this change replace $v_a^3 tilde(E)_a$ by
$q_a+v_a^3 tilde(E)_a$ for $a!=h$, keeping
the divisor $Lambda$. Call the resulting
list $cal(G)_h$ and put
$
                   g_h=frac(q_h+v_h^3 tilde(E)_h,Lambda) .
$
Then on the same polydisk
$
 norm(cal(G)_h-cal(F)_h)<=e^(-M), quad
                            abs(g_h)<=exp(C M^(1/3)) .       quad (12)
$
Indeed the restored exterior costs at most
$exp(-frac(n^1002,3))$ before division, by the
clearance bounds, the row inverse and
the formulas. Use (9), (2).

On the portion of the path in this chart
with the selected exterior sheets we have
$
                  norm(cal(G)_h)+abs(g_h)<=exp(-Z)          quad (13)
$
where $Z=n^a/2$ for a pair and $Z=exp(c n)/2$
for a triple. Use the identities on page
thirteen of the #cj with $P$ for the full
list. In particular the coefficients in
the decomposition of $H_P$ are
$tilde(E)_l+q_l/v_l^3$ and cost at most
$n^C norm(H_P)$. The error in the potential
sum after their subtraction costs the
same times a polynomial. The loss from
$1/Lambda$ is absorbed by (9) in (7), (8).

#pagebreak()
= A transverse cylinder

Suppose a minor in (5) has modulus at
least $exp(-M^(1/2))$. Apply the #tp at
this one center with scale $M^(1/2)$
and parameter $p=ceil(M^(3xi))+20$.
Its chart and size bounds follow from
(11). Take $xi$ small enough for the
absolute exponent $C_3$ in that theorem
to have
$
                        p^(C_3) M^(1/2)=o(M).
$
Use its two combinations on $cal(G)_h$.
By (12) the change from the combinations
on $cal(F)_h$ is exponentially smaller
than $delta_0=exp(-p^(C_3) M^(1/2))$.
We obtain a pair $P_0$ over a disk in the
parameter $v_h$ with a rectangle in the
two transverse variables, each radius
between $delta_0$ and $exp(-M^(1/2))/4$.

On the transverse boundary the pair has
maximum norm at least $8 delta_0$. For
every $v_h$ in the disk and target
$norm(b)_infinity<delta_0$ it takes the
value $b$ a constant number $m_0<=p^(C_3)$
of times with multiplicities, enlarging
the exponent in the count if necessary.
The theorem applies also to the simultaneous
perturbation and target change. In fact
$m_0>=1$ since the endpoint is in this
cylinder and gives $norm(P_0)<=e^(-Z/2)$
by (13).

#pagebreak()
= A barrier in the parameter

For $s=v_h$ form the product
$
                D(s,b)=product_(P_0 (y,s)=b) g_h (y,s)
$
with multiplicities. This is holomorphic
on the stated disks by proper finiteness
and the symmetric product, as on page
fifteen of the #cj. Its modulus is at most
$exp(n^C)$ by (12), with a fixed power,
and
$
      abs(D(0,0))=abs(q_h/Lambda)^(m_0)>=exp(-n^C).
$
Use (9) and the upper bound on $D_h$,
which is $n^B$ in a pair and $n^(B')$ in a
triple. In particular all powers here for
a pair are independent of $B'$.

At a path point in the cylinder with the
selected sheets, put $b=P_0 (y,s)$. One
factor costs at most $e^(-Z)$ by (13).
Cauchy in the targets on the half disks
therefore gives
$
                         abs(D(s,0))<=exp(-Z/4)              quad (14)
$
by $norm(b)<=e^(-Z/2)$, taking $a$ large
enough for pairs. On a circle with radius
in $[delta_0/4,delta_0/3]$, on the other
hand, $abs(D(s,0))>=exp(-n^(C_4))$.
This is the Jensen and Blaschke argument
on page sixteen of the #cj. The function
is bounded on the disk of radius $delta_0$
and its negative log at the center after
normalization is at most a fixed polynomial.
Avoid the polynomially many zero moduli on
the inner two thirds, and apply Harnack to
the remaining zero-free factor.

#pagebreak()
= The order of the cutoffs

For pairs fix $a$ after all the required
powers in (14) and the circle bound, using
$D_h<=n^B$ and increasing $a$ also beyond
1002. These powers use just the indicated
strength bound, (1), (9), (11), (12) and
the cylinder costs. Now choose $B'$ on
page twelve. For triples the powers may
depend on this choice, since (7) supplies
precision beyond every polynomial.

Run the path backwards. The starting point
for this traversal is strictly inside the
circle and the rectangle. Until leaving the
cylinder the exterior signs on $P without I$
stay as prescribed by continuity. The
path cannot reach the transverse boundary
by (13) and cannot reach the circle by
(14). It would therefore stay in the chart
back to the original real mark, with both
$G_i,G_j$ smaller than every inverse
polynomial. This contradicts the real site
separation by the distance formula on
page sixteen of the #cj.

This proves (5) including $h=k$ at every
triple. Take $C_1$ large enough for the
geometry and switches, fixed before the
choices on this page. We have proved all
the required tests using the path edges
from page ten. Graph inclusion proves the
theorem on page six. We turn to consequences
of the relative minors.

#pagebreak()
= Two local consequences

Use any maximizing choices of coordinates
and rows at a witness. Put
$
     A_l=E_l/Lambda, quad A_perp=E_perp/Lambda, \
                 D=M^(2/5), quad k=floor(M^(xi/2)) .
$
Call a coefficient $A_l$ visible here if
$abs(A_l (0))>=e^(-D)$. We may take $xi$
still smaller by an absolute factor.

*Triple.* At most one of the three
coefficients is visible.

*Pair.* If either coefficient is visible,
then on the exact pair conic the Taylor
coefficients through order $k$ in $t$
have modulus below $e^(-D)$ for every
component of $A_perp$ and for
$
                         (B_E-w)/Lambda .
$
If no coefficient is visible, (3) already
gives $norm(H_E (z_0))<=Lambda e^(-D/2)$
since the columns have polynomial bounds.

For the triple suppose two coefficients
are visible and take the third label as
$h$. Write $v_1',v_2'$ for the remaining
variables. In the matrix use the two
columns and their shifts coming from
$(v_1')^3 A_1',(v_2')^3 A_2'$ with indices
corresponding to these variables.
For every monomial divisible by either
cube use a shift with leading entry on
that row. Ordered by total degree the
minor is triangular, omitting just nine
rows. With $K=9$, $Q=135$ its modulus is
at least $exp(-C D)$, contradicting (5).

#pagebreak()
= One variable with some large coefficient

For the pair use the following elementary
fact. Suppose $f(t)=sum_j a_j t^j$ is
holomorphic and bounded by $exp(C M^(1/3))$
on the disk of radius $exp(-30 M^(1/3))$,
as in (11). Suppose $abs(a_l)>=e^(-D)$
for some $0<=l<=k$. Use
$
              K=3k, quad Q=K(K+6).
$
These orders are allowed for large $n$.
There is $0<=l_0<=k$ such that the matrix
of multiplication by $f$, with columns
$t^j$ for $0<=j<=Q-k$ and rows
$t^(l_0+j)$ over the same range, has
determinant of modulus at least
$
                      exp(-C Q(k+1) D) .                         quad (15)
$
The conclusion also holds with a shorter
nonempty initial interval of columns and
the corresponding rows.

To see this, truncate at $Q$ and put
$u=log(1/r_0)$ for a radius to be chosen.
On $3D<=u<=4D$ no line
$log abs(a_j)-j u$ for $j>k$ can be
maximal for large $n$, by Cauchy since
$Q M^(1/3)=o(D)$. Omit zero coefficients.
Delete intervals where any two lines are
within $log(10(Q+1))$ of each other.
Their total length is $O(Q^2 log(Q+1))=o(D)$
for sufficiently small $xi$. Choose a
remaining $u$ and take the maximizing
index $l_0$.

#pagebreak()
= A pair with a visible coefficient

On conjugating the square matrix by the
diagonal of $r_0^j$ with row weights
$r_0^j$ and inverse column weights, the
diagonal stays $a_(l_0)$. Every off-diagonal
entry has modulus at most
$abs(a_(l_0))/(10(Q+1))$ by the choice of
$u$. We use
$
          abs(a_(l_0))>=exp(-D-4k D).
$
This follows by comparison with the
specified $l$. Thus (15) follows by the
row and column sum bounds, giving least singular
value at least $abs(a_(l_0))/2$.

Now choose the other label as $h$ when
$A_i$ is visible and put $v=v_i$,
interchanging the labels as needed.
Suppose one of the conic functions on
page twenty has such a coefficient. Take
the corresponding member $g(v,t)$ of
(4) at $v_h=0$, so $f(t)=g(0,t)$. In
particular the last member gives exactly
the stated conic function on $v=0$.

#pagebreak()
= Completing the pair minor

For each $0<=b<=2$ use the shifted columns
$
                v^b t^j g, quad 0<=j<=Q-b-k
$
with rows $v^b t^(j+l_0)$. Ordered by $b$
these blocks are triangular with diagonal
blocks as on the preceding pages. This
omits exactly $3k$ rows of $v$ degree
less than three. For the rows divisible
by $v^3$ take the shifts of $v^3 A_i$
with first term at the required row,
ordering by total degree in this last
block. These columns cannot enter the
first three blocks. The last determinant
has modulus at least $exp(-C Q^2 D)$
by visibility.

Thus the full minor of size $binom(Q+2,2)-K$
has modulus at least
$
             exp(-C (Q^2+Q(k+1)) D)>exp(-M^(1/2))
$
for large $n$ and sufficiently small $xi$.
This contradicts (5) and proves the pair
assertion.

An advantage of retaining the transverse
equations with their natural weights
$v_a^3$ is that no lower bound for $A_i$
along the conic is needed away from its
center. Large orders in the original
unscaled field do not by themselves show
that the normalized conic coefficients
pass the tests.

#pagebreak()
= Testing the flat example

We check that the new tests reject all the
displayed witnesses of the #fx. In fact,
use that construction with
$P>10d+100 B/delta$ in its notation and
consider every weak pair or weak triple
contact in
$
                         norm(X)<=3 m^(d-P)
$
in its physical coordinates. On the strong
sites use its branches from the origin,
and on the weak exterior allow all signs.
Then there are no witnesses in this region
for the tests on pages three to five.

Use $m,d,P,lambda=m^(-P)$ and $eta$ from
that construction in the rest of the
example. Put
$
     A_*=flatmatrix,
$
the matrix in (5) there, with $tau=9/2$.
All depths lie in $V$. By pages seven
to ten there the strong force equals
$
                 c_* eta A_* X+O(eta norm(X)^2+eta^3)       quad (16)
$
on $norm(X)<=10 m^(d-P)$ for a positive
$c_*$ bounded above and below. In fact the
central correction gives the leading term,
with bounded second derivatives after
division by $eta$. The other strong terms
together cost $O(eta^3)$, including the
final small adjustments. The weak terms
outside the contact cost less than
$eta^3$ on the ball defining $Lambda$ by
their charges and (1), with all derivatives
of any fixed order at its center.

#pagebreak()
= Comparing the linear part

Throughout the smaller region the anchor
root $r_1$ is close to its nonzero real
value at the origin. The inversion with
anchor one has bounded derivatives and
bounded inverse derivatives there. The
first field block is $r_1$ times the physical
force, by (1) in the #fx. Thus
$
                        Lambda<=C eta .
$
At any weak contact, $norm(X)>=n^(-C)$.
Indeed the weak site has at least inverse
polynomial distance from the origin, and
its physical distance square at $X$ is
zero. Consequently the least singular
value bound for $A_*$ and (16) give
$
               norm(H_E (z_0))>=n^(-C) eta .
$
Hence in a qualifying pair at least one
of the two coefficients on page twenty
must be visible.

Parametrize the physical pair conic.
Write the weak sites as in the #fx,
$
             p_l=lambda (t_l,-t_l^2,-m^(-80)).
$
Put $s=t_i+t_j$, $e=(s,1,0)/sqrt(1+s^2)$,
let $p$ be the midpoint and $a$ the real
half distance between the two sites.
Use
$
      X=p+frac(ii a,2) lr(((zeta+zeta^(-1))e
                       -ii(zeta-zeta^(-1))e_3)),            quad (17)
$
where $e_3$ is the vertical coordinate
direction. The two equations say exactly
that $X-p$ is perpendicular to the chord
and has square $-a^2$, giving (17).

#pagebreak()
= A nonconstant conic term

Both $abs(zeta)$ and $1/abs(zeta)$ are at
most $C m^(d+2)$ by (17), its two planar
coordinates in $e,e_3$ and $a>=lambda/(2m)$.
At the specified point let $zeta=zeta_0 e^t$
with $t$ a new local parameter. Throughout
$abs(t)<=1/10$ we have
$norm(X)<=10m^(d-P)$, since (17) rotates
the two coefficients by a complex rotation
of norm at most $e^(1/10)$. The derivative
$X'$ is bounded there by $C m^(d-P)$.

Let $F_E$ be the physical exterior force.
For a qualifying pair, page twenty implies
that the first four Taylor coefficients
in $t$, starting with the constant, of
$
                            F_E dot X'
$
have modulus at most $n^C Lambda e^(-D)$,
using $D=M^(2/5)$ from that page. Indeed
the first block of each $C_l$ on the
contact is $(X-p_l)/r_1^2$, perpendicular
to $X'$. Use the first block of $E_perp$
and divide by $r_1$. The change to the
conic coordinate of page four has polynomial
derivative bounds through fixed order by
(17) and the inversion.

But $A_* X dot X'$ is half the derivative
of $X dot A_* X$. In (17) the Laurent
coefficient of $zeta^2$ of the latter is
$
       -frac(a^2,4)(e dot A_* e-tau), quad
       e dot A_* e-tau=frac(-6s-3tau,1+s^2) .
$
Its modulus is bounded below by $c a^2$.

#pagebreak()
= Excluding the pairs

The derivative in $t$ of $X dot A_* X$
is a combination of $exp(j t)$ for
$j=-2,-1,1,2$. The first four Taylor
coefficients determine these four
multipliers by a fixed invertible
Vandermonde matrix with fixed row factors.
The displayed term on page twenty-six
therefore gives a coefficient of
$A_* X dot X'$ of modulus at least
$
             c a^2 abs(zeta_0)^2 >= c' lambda^2 m^(-2d-6).
$
The error after taking the product with
$X'$ in (16) costs
$
                O(eta m^(3(d-P))+eta^3)
$
in these four coefficients by Cauchy,
using the strong terms on the parameter
disk and the weak derivative estimates
at its center. This is negligible compared
with $eta lambda^2 m^(-2d-6)$ by the
choice of $P$. Thus $F_E dot X'$ has a
coefficient of size at least $eta n^(-C)$,
a contradiction.

This exclusion uses the relative jets.
The absolute size of every specified
coefficient in this calculation can be
smaller than $exp(-b n log n)$ for the
prescribed $b$ of the #fx.

#pagebreak()
= The triple points

For any three weak parameters let
$s_1,s_2,s_3$ be their elementary symmetric
functions. In the unscaled plane write
$(a,b')$ for their circumcenter after
reflection and $r_*$ for the radius. The
circle equation on $(t,-t^2)$ gives the
polynomial
$
      t^4+(1+2b')t^2-2a t+a^2+(b')^2-r_*^2 .
$
Its fourth root is $-s_1$, giving
$
  a=(s_3-s_1 s_2)/2, quad b'=(s_2-s_1^2-1)/2, \
                  r_*^2=a^2+(b')^2+s_1 s_3 .
$
The exact positions in the three variables
are $X=lambda (a,b',-m^(-80) plus.minus ii r_*)$
by subtracting the three distance equations.
All coordinates before scaling are bounded.

By direct multiplication,
$
 frac((A_* X) dot (A_* X),lambda^2)
    &=9a^2+6 tau a b'+(3tau^2+9)(b')^2 \
    &quad -tau^2 s_1 s_3 + O(m^(-80)) .
$
Here $a<=0$, $b'<=-1/2-s_1^2/3$ since
$s_2<=s_1^2/3$, and $s_1 s_3<=s_1^4/27$.
Thus the modulus is bounded below by a
positive constant. In particular by (16),
$
                 abs(F_E dot F_E)>=c eta^2 lambda^2 .
$

#pagebreak()
= A relative exclusion at every triple

The first block of every contact column
has bilinear square zero since each
$X-p_l$ is null there. For a qualifying
triple at most one $A_l$ is visible, by
page twenty. Thus (3) and the physical
formula for the first block would give
$F_E$ as a multiple of a single null
vector plus an error of norm at most
$n^C Lambda e^(-D)$. This also holds when
there is no visible coefficient, by taking
the multiple zero. Since $norm(F_E)<=C eta$
and $Lambda<=C eta$, this contradicts the
last bound on page twenty-eight.

It follows that even allowing all exterior
weak signs at each position cannot preserve
the indicated witnesses of the #fx under
relative normalization. We have used its
specified strong determinations in one
region. This gives no exclusion for a
different region or other strong signs.
In general neither visibility nor a lower
bound for the conic derivatives on the
relative scale follows from the site
margins in this proof.
