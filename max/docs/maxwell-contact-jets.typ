#set document(title: "Transverse jet failures at Coulomb transfers")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.71in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let po = link("maxwell-pair-omission.typ")[pair omission argument]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair lemma]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let ct = link("maxwell-contact-transfers.typ")[transfer graph]
#let ii = math.upright("i")
#let card = math.op("card")
#let dist = math.op("dist")
#let arg = math.op("arg")

= Degeneracy at many contacts

Consider signed Coulomb charges in three dimensions,
with inverse polynomial site margins and polynomial
bounds on logarithmic strength ratios. The #po
gives a necessary condition for an exponential
count. Quadratically many pairs of weak charges
must pass tests of field and potential on their
exact contact conics. A third contact is allowed.

We strengthen the tests using Taylor coefficients
of the same exterior field. At a pair we test
two transverse planes. At a triple we test three,
even when one of the three charges is allowed an
arbitrary contribution in the field test. A large
count forces all the tested matrices to have small
minors through orders growing as a power of the
site count. We give elementary derivative tests
that can already exclude such failures.

*Reason.* Use one small distance root as a
parameter. If a transverse minor is substantial
the #tp gives a local finite map over the
parameter disk, including its center. We put back
the omitted terms as holomorphic perturbations.
Over the center a remaining scalar equation has
a known nonzero value. A circle estimate prevents
escape through the parameter boundary. The whole
motion back to a real start would then have to
keep two distances small, which is impossible.

These are paper results. The local test applies
to actual motions without any assumption of
transversality of the Coulomb field.

#pagebreak()
= Sites and depths

Use the assumptions of the #po. Let $n$ sites
$p_a$ lie in the real unit ball. Use nonzero
real or complex charges $q_a$ with
$
   max_a abs(q_a)=abs(q_1)=1, quad
   D_a=-log abs(q_a)<=(n+2)^A=D
$
for fixed $A>=1$. Every four distinct columns from
$
            (1,p_a,norm(p_a)^2), quad (0,0,1)
$
have least singular value at least $e^(-L)$ for
$L=A log(n+2)$. We count distinct real solutions
$x$ off the sites of
$
   sum_a q_a frac(x-p_a,norm(x-p_a)^3)=0, quad
   w(x)=lr((sum_a frac(q_a,norm(x-p_a))))^2,                quad (1)
$
where the second expression assigns a value to
each solution. It is a square also for complex
strengths.

Fix
$
  2/3<beta<1, quad 5beta/6<rho<beta, quad
  T=n^beta, quad R=n^rho .
$
Put $S={a:D_a<10T}$ and $W={a:D_a>=10T}$.
Call $W$ the weak labels. All our statements
use sufficiently large $n$ in terms of the fixed
parameters. Constants $C,c>0$ may depend on them
and may change. By a polynomial bound we mean
$n^C$. Use bilinear dot and cross products and
Hermitian norms.

#pagebreak()
= Contact coordinates

Write
$
 b_a=p_a-p_1, quad z in CC^3, quad u=z dot z, \
 G_a=1-2 b_a dot z+norm(b_a)^2 u, quad
 C_a=(z-u b_a,z times b_a).
$
At a contact set $I$ of two or three distinct
labels other than one take a point $z_0$ with
$
     G_a=0 quad (a in I), quad G_l!=0 quad (l in.not I) .
$
We specify the size bounds below. Use $E=S without I$,
choose roots $v_l^2=G_l$ on $E$ with $v_1=1$
and set
$
 U_E=sum_(l in E) frac(q_l,v_l), quad
 H_E=sum_(l in E) frac(q_l C_l,v_l^3), quad B_E=u U_E^2 .
$
Use the cyclic order of page nine of the #po,
restricted to this sublist. Count switches of
$
       epsilon_l=frac(v_l,sqrt(abs(G_l)))
                    exp(-ii arg(G_l)/2), quad 0<=arg(G_l)<2pi .
$

For the Taylor coefficients, continue the chosen
roots locally. Use $G_a$ for $a in I$ as local
coordinates, completed at a pair by one coordinate
$t=z_nu-(z_0)_nu$ maximizing the absolute Jacobian
determinant. Replace each $G_a$ in these coordinates
by $v_a^2$, giving variables $v_a$ for $a in I$
and $t$ if present. The center is the origin.
The needed inverses exist as verified below.

#pagebreak()
= The transverse equations

Take $card(I)$ rows of the columns $C_a$,
$a in I$, maximizing the modulus of the square
minor at $z_0$. Using these same rows nearby,
decompose
$
        H_E=sum_(a in I) C_a E_a + E_perp,
$
with the chosen entries of $E_perp$ zero. This
defines scalar functions $E_a$ and a vector of
six entries $E_perp$. The distinction between
the sublist $E$ and its scalar coefficients
$E_a$ will be useful. All these functions are
even in each of the contact roots.

Choose *any* $h in I$. Use $v_h$ as parameter
and the other two coordinates as a vector $y$.
For a prescribed complex value $w$ take the list
$
 cal(F)_h=lr((
       E_perp, quad (v_a^3 E_a)_(a in I without {h}),
                       quad u (U_E-sum_(a in I) G_a E_a)^2-w
             )) .                                           quad (2)
$
We regard the entries of $E_perp$ separately.
The last entry uses a regular expression for
the potential at small field. To see the sign,
the coefficient of an omitted term in the full
field is $q_a/v_a^3$, which should be close to
$-E_a$. Its term in the potential sum is this
coefficient times $G_a$.

Although $h$ plays a different role from the
other labels, *none* of the charges in $I$
appears in the local formulas (2). Other weak
labels are also omitted.

#pagebreak()
= The matrices

For integers $K,Q$ write
$
 N_Q=binom(Q+2,2), quad
  1<=K<=T^epsilon, quad K(K+6)<=Q<=T^(3 epsilon) .             quad (3)
$
Here $epsilon>0$ is a sufficiently small absolute
constant. Take rows indexed by all monomials in
the two components of $y$ through total degree
$Q$. The columns are the ordinary Taylor
coefficients on these rows of
$
 y^alpha f(y,0), quad abs(alpha)<=Q, quad f in cal(F)_h ,
$
where the zero sets $v_h=0$.

Use the following two thresholds on the third
distance and two thresholds for the matrices,
$
 H_0=T^(1/3), quad H_1=T^(2/3), quad
      J_2=T^(5/6), quad J_3=T^(1/6).
$
Call a contact of size $r=card(I)$ *degenerate*
if for every $h in I$, every allowed maximizing
choice of coordinates and rows and every (3),
$
  abs("minor") < exp(-J_r)
       quad "for every minor of size" N_Q-K .                 quad (4)
$
This is the requirement for an edge where
specified below. In particular a single visible
minor in any one of these tests rules out the
required degeneracy.

Large $K$ tests ask for more than loss of the
ordinary derivative rank. We allow the smaller
$K$ as well to state simple consequences without
using large matrices.

#pagebreak()
= The graph at one value

Use an undirected graph on $W$ at $w in CC$.
For an edge $i,j$ choose a point $z_2$ with
$
   G_i=G_j=0, quad norm(z_2)<=n^(C_1), quad
   d=min(T,max_(a in.not {i,j})(-log abs(G_a))) ,
$
all evaluated there, using $+infinity$ at zeros.
The constant $C_1$ is fixed sufficiently large.
If $d>=H_0$ there must be just one label $k$
outside the pair with $abs(G_k)<=e^(-H_0)$.
It is different from one. We specify the
additional test then on the next page.

If $d<=T/80$, require the following at $z_2$
for $I={i,j}$ and some roots on $E$,
$
   abs(B_E-w)<=e^(-T/500), quad norm(H_E)<=e^(-R/2),
             quad "at most" C_1 T "switches".                quad (5)
$
If $d<=H_1$ require in addition (4) for this
pair at $z_2$. Thus for $H_1<d<=T/80$ we use
(5) without asking for a jet bound in a chart
with a very small exterior denominator.

When $d>T/80$ we only use $z_2$ to specify
the position of a triple. In particular if
$G_k=0$ at $z_2$ we do not impose any pair
test with that zero denominator.

#pagebreak()
= When a third label enters

If $d>=H_0$, require $D_k>=d$. Use the exact
triple $I={i,j,k}$ at some point $z_3$ with
$
   norm(z_3-z_2)<=n^(C_1) e^(-d), quad
        abs(G_(a)(z_3))>=n^(-C_1) quad (a in.not I) .
$
Require the following there with $E=S without I$,
$
  abs(B_E-w)<=e^(-d/2), quad
     dist(H_E,CC C_k)<=e^(-min(R,d)/2),                       quad (6)
$
at most $C_1 T$ switches and the triple test
(4) for *all three* choices of $h$. The third
label need not be in $W$. When (5) is used as
well, take its surviving roots continued along
the straight segment to $z_3$. This prescription
is well defined by the polynomial bounds and
the displacement. Otherwise choose the roots
just at the triple.

Thus $H_0<=d<=H_1$ requires both jet failures.
The two choices of contact are also consistent
with the older graph. For $d<=T/80$ we have
(5) with outside moduli at least $e^(-T/80)$.
For $d>T/80$, (6) implies the older field and
potential inequalities since $R=o(T)$. Constants
in that graph can be enlarged polynomially in
the geometric bounds by increasing its fixed
exponents.

The choices at different edges may differ,
including the exterior roots. The value $w$ is
common to the entire graph.

#pagebreak()
= Counting and density

*Theorem.* For $1<=b<=n$ integral put
$
 m=ceil(C_(2)(T+b)), quad
       A(m)=sum_(l=0)^min(n,m) binom(n,l) .
$
With sufficiently large fixed $C_1,C_2$, the
number of (1) for which the graph at $w(x)$ has
fewer than $b^2$ edges is at most
$
                          n^C A(m) .                          quad (7)
$
In particular a uniform $o(n^2)$ bound on the
number of edges at physical values gives a
subexponential count. Take $b=o(n)$ just above
the square root of the maximum edge count.
Then $m=o(n)$ and $log A(m)=o(n)$ by the binomial
estimate.

Conversely, if the count is at least
$e^(delta n)$ for fixed $delta>0$, take
$b=floor(c n)$ with $c>0$ sufficiently small
depending on $delta$ and the fixed parameters.
Except for at most $e^(delta n/2)$ solutions,
each solution then needs at least $c' n^2$
edges at its value. Indeed $m/n$ can be made
arbitrarily small and
$log A(m)<=m log(e n/m)$ for $1<=m<=n$.

In using (7) one may discard $o(n)$ vertices
of the graph and ask for sparsity on the rest,
since the discarded edges number $o(n^2)$.
Discarding a label as a *possible third contact*
is different. A single such label could occur
with many pairs.

#pagebreak()
= Separated witnesses

Under the exponential count assumption each
of the indicated solutions has at least $c n^2$
witnesses of one of the following two kinds
at its fixed value, with mutual distances in
$z$ at least $n^(-C)$.

+ Distinct pairs with (5) and the pair degeneracy
  (4), at their points $z_2$.
+ Distinct triples with (6) and the triple
  degeneracy (4), at their points $z_3$. In each
  at least two labels belong to $W$, and the
  other has depth at least $H_0$ in strength.

In fact choose witnesses at every edge. Use a
pair when $d<=H_1$, a triple otherwise, so in
this choice the third strength depth exceeds
$H_1$ for the triples. Keep the more numerous
kind. At most three different edges can use
one triple. Moreover at most three distinct
edges can have chosen witnesses in a ball of
radius $n^(-C)$ for a sufficiently large $C$.
Otherwise at least four distinct labels would
have simultaneously small $abs(G_a)$ at a
bounded point, impossible by the four-column
margin as recalled below. Here the bound on
the point and the derivatives is polynomial,
and $C$ is chosen after $C_1$. Greedy selection
gives the assertion.

The retained edges still involve a linear number
of labels, and a linear number of labels each
occur as endpoints of linearly many of them by
the degree sum. If there are few possible third
labels, the triple alternative can require many
different triples with the same third label.

#pagebreak()
= Geometry for the local proof

Use any fixed polynomial bound on $norm(z)$.
We recall the following consequences of the
margins. At most three $abs(G_a)$ can be below
$n^(-C)$ for sufficiently large $C$. Near a
pair or triple of such small distances the
columns $C_a$ for these labels have least
singular value at least $n^(-C')$. These are
the null vector and finite contact estimates
on pages four to six of the #pa. They apply
also at $u=0$ and do not use the values
of the charges.

The differentials of the small $G_a$ are
independent with a polynomial inverse bound.
Indeed write
$
   c_a=norm(b_a)^2, quad a'=b_a/c_a, quad
                 G_a=c_a (z-a') dot (z-a')
$
for $a!=1$. The $c_a$ and the distances between
the inverted sites have polynomial inverses,
by the site gaps and the inversion formula.
At exact contacts the bilinear Gram matrix of
the $z-a'$ has zero diagonal and off-diagonal
entries $-norm(a'-b')^2/2$ for two different
inverted sites $a',b'$. Its determinant is
bounded away from zero by an inverse polynomial
in sizes two and three, by direct expansion.
Small errors in the diagonals and off-diagonals
are harmless.

It follows by the sum of squares of the minors
for the Hermitian Gram determinant that the
maximizing choices on pages three and four
have polynomial inverse bounds. For the pair
coordinates, adjoining a coordinate row just
selects a minor of the two gradients.

#pagebreak()
= Local charts

At an exact pair or triple of polynomially
bounded norm, the coordinates before taking
square roots admit holomorphic inversion on
a polydisk of inverse polynomial radius, with
polynomially bounded derivative. Indeed use
the linear inverse and contract against the
quadratic remainder. On a ball of sufficiently
small inverse polynomial radius the composition
of the inverse with the derivative of the
remainder has norm below $1/2$. Taking a still
smaller target polydisk gives the inverse by
iteration. The same construction allows moving
a near pair or triple to an exact one with
displacement bounded by a polynomial times
the maximum contact error. In the pair case
keep the completing coordinate fixed.

After substituting the squares we have one
chart in the contact roots and the remaining
coordinate if present. In this proof every
other $G_l$ will be bounded below at the
center by $e^(-H_1)$ in modulus at a pair
and by $n^(-C_1)$ at a triple. Set
$
         J=J_r, quad r=card(I), quad
         P_2=H_1, quad P_3=log(n+2).
$
On the closed coordinate polydisk of radius
$2 e^(-J)$ the other $G_l$ vary relatively by
less than $1/100$ for large $n$. All their
roots extend there from the center. The chosen
column inverse extends with polynomial bounds
too. For polynomially bounded $w$ the functions
in (2) are then holomorphic with norm at most
$exp(C P_r)$, directly by the formulas.

#pagebreak()
= An obstruction along a path

We prove a local statement on the full graph
$v_a^2=G_a!=0$, $v_1=1$, writing $H,B,U$ as
on page three with all labels. Fix $I,z_0$
and the chart just described. Take the upper
bounds on positions and $w$ to be any fixed
polynomials.

Suppose a continuous path on the full graph
from a point over a real $z$ reaches a point
of the chart with its prescribed exterior signs
on $E$, subject to
$
   norm(H)+abs(B-w)<= e^(-F/2)
                quad "along the entire path".                quad (8)
$
Here $F>=n^(C_3)$ with $C_3$ fixed sufficiently
large. At its endpoint require
$
  norm((y,v_h))_infinity<=e^(-M_r/3), quad
             max_(a in I) abs(q_a)<=e^(-M_r),                quad (9) \
               M_2=T, quad M_3=H_0 .
$
For each maximizing chart and projection at
which the conditions hold, we claim (4) for
that test. No branch property or field rank
along the path is required.

To prove the claim suppose one minor is at
least $e^(-J)$. Add all the exterior labels
outside $I$ to $E$, with signs from the endpoint
and continued on the chart. Denote the resulting
$U_E,H_E,E_a,E_perp$ by
$tilde(U),tilde(H),tilde(E)_a,tilde(E)_perp$.
All changes cost at most $e^(-9T)$ on the
chart, since only weak exterior labels were
added.

#pagebreak()
= Holomorphic restoration

In (2) use the enlarged exterior with tildes.
In the middle list replace each $v_a^3 tilde(E)_a$
by
$
                     g_a=q_a+v_a^3 tilde(E)_a .
$
Call the new list $cal(G)_h$. It is holomorphic
on the chart, including the contact divisors.
It differs from $cal(F)_h$ by at most
$exp(-M_r/2)$ by (9) and the preceding bounds.
Keep the unused equation
$
                       g_h=q_h+v_h^3 tilde(E)_h               quad (10)
$
separate.

On the path while in this chart with these
sheets, the full field has decomposition
$
  H=tilde(E)_perp +
       sum_(a in I) C_a lr((tilde(E)_a+q_a/v_a^3)).
$
The indicated coefficients are bounded by
$n^C norm(H)$ by the chosen row inverse, and
so is the perpendicular remainder, where
the subscript indicates the chosen complement.
This is true even with very small nonzero roots.
Moreover
$
  U=tilde(U)-sum_(a in I) G_a tilde(E)_a
                 + sum_(a in I) G_a (tilde(E)_a+q_a/v_a^3).
$
The last sum is at most $n^C norm(H)$ in
modulus. Thus (8), the chart bounds and the
formula for $B$ yield
$
             norm(cal(G)_h)+abs(g_h)<=e^(-F/3) .             quad (11)
$
The signs outside $I$ cannot change from
their continued choices while staying in
the chart.

#pagebreak()
= A finite pair on the cylinder

Apply the #tp on this single chart and center
to the original list $cal(F)_h$, taking its
scale parameter to be $J$ and the integer
parameter $p=ceil(T^(3epsilon))+20$. The chart
bounds, (3) and the minor being tested give all
the hypotheses on pages two and three there.
Shrink $epsilon$ absolutely so that for its
fixed exponent $C$,
$
            p^C J=o(M_r) quad (r=2,3).
$
This is possible since $M_r/J=T^(1/6)$ in both
cases. Write $delta_0=exp(-p^C J)$.

Take the two combinations supplied there and
use their same multipliers on $cal(G)_h$.
Their degrees are polynomial in $p$ and their
coefficients bounded by one. By the difference
bound this perturbs the pair by less than
$delta_0$ even on the closed cylinder. Thus we
have a holomorphic pair $P$ over a parameter
disk in $a=v_h$, on a rectangle in $y$.
All three radii are between $delta_0$ and
$e^(-J)/4$. On the transverse boundary
$norm(P)_infinity>=8 delta_0$, throughout the
parameter disk. The number $m_0$ of roots of
the pair in the rectangle is at most $p^C$,
counted with multiplicities, increasing the
fixed exponent for the count if needed.

For every $a$ in the open parameter disk and
every constant pair $b$ with
$norm(b)_infinity<delta_0$, the equation
$P(y,a)=b$ has the same count. In fact the
stability in the #tp applies to the sum of
both perturbations. Our endpoint lies strictly
inside the cylinder by (9). By (11) there
$norm(P)_infinity<=e^(-F/4)$, so $m_0>=1$.

#pagebreak()
= A scalar product over the fibers

On these parameter and target disks set
$
 D(a,b)= product_(P(y,a)=b) g_(h)(y,a)
$
counting local multiplicities in the rectangle.
This is holomorphic. Indeed
$(y,a) mapsto (a,P(y,a))$ gives a proper finite
map over the disks by the transverse boundary
and fiber count. The product is holomorphic on
regular values and locally bounded, hence
extends across the analytic set of critical
values. Its values there are the displayed ones,
by conservation of the local degrees in disjoint
small neighborhoods of the fiber points.

There is a fixed $C_4$, independent of $F$,
for which
$
   abs(D(a,b))<=e^(n^(C_4)), quad
   abs(D(0,0))=abs(q_h)^(m_0)>=e^(-n^(C_4)) .               quad (12)
$
Use the chart bounds and polynomial degree
count, (10) at $a=0$ and the strength hypothesis.
Here the two arguments of $D$ distinguish this
product from the strength depth bound.

At any point of the path in the cylinder with
the selected signs, $norm(P)_infinity<=e^(-F/4)$.
With $b=P(y,a)$ one factor of $D(a,b)$ is
bounded by (11), and the product of the other
factors costs at most $e^(n^(C_4))$. Also the
first derivatives of $D$ in $b$ on the half
target polydisk cost at most
$C delta_0^(-1) e^(n^(C_4))$ by Cauchy.
Consequently, choosing $C_3$ large,
$
                       abs(D(a,0))<=e^(-F/5) .                quad (13)
$

#pagebreak()
= The circle blocking escape

There is a circle
$
                delta_0/4<=abs(a)<=delta_0/3
$
on which $abs(D(a,0))>=exp(-n^(C_5))$ for
another fixed $C_5$. For details, scale the
disk of radius $delta_0$ to one and divide by
the upper bound in (12). The function has
modulus at most one and negative log modulus
at the center at most $2 n^(C_4)$. By Jensen
it has at most $C n^(C_4)$ zeros in the disk
of radius $2/3$. Remove these by unit disk
Blaschke factors. The remaining function is
still bounded by one, by the maximum principle
on radii tending to one. Its center modulus
has only increased. Harnack on the disk of
radius $2/3$ bounds its negative log modulus by
$C n^(C_4)$ on the half disk. Choose the circle
avoiding the removed zero moduli by at least
$c/(1+C n^(C_4))$. Each Blaschke factor there
is bounded below by half this distance.
This proves the assertion.

Take $C_3>C_5+2$ and sufficiently large for
all preceding estimates. Run the path backwards
from the endpoint. By (9) it starts inside
this circle. By (13) it cannot reach it, and
the transverse boundary is impossible by the
lower bound on $P$. The chart is valid on a
neighborhood of this smaller closed cylinder,
so by continuity the whole path remains there.
But at real $z$,
$
      G_a=norm(b_a)^2 norm(z-b_a/norm(b_a)^2)^2
                           quad (a in I) .
$
Two such values cannot both be smaller than
every inverse polynomial by the site gaps.
This contradiction proves the local claim.

#pagebreak()
= Input from a real start

We apply Theorem 2 on page six of the #po.
Use its parameters with any fixed
$0<alpha<min(beta/8,beta-2/3)$. Take a regular
level $F$ between $n^(C_3)$ and $2n^(C_3)$,
with $C_3$ sufficiently large also for the
lower bound there. This choice will cost only
a polynomial. We give the precise consequence
used here.

Apart from at most $(1+F)n^C A(m)$ starts, at
each solution there are at least $b^2$ distinct
unordered pairs $i,j in W$ with the following
properties, orienting a pair as needed. There
is a continuous path in the full graph from
its real launch, with $w=w(x)$, to a point
of position $z_*$ with depths
$s_a=-log abs(G_(a)(z_*))$ satisfying
$
  s_j>=5T/4, quad s_i=T, quad D_j-3 s_j/2>=R .                quad (14)
$
At the endpoint the switch count on $S$ is
at most $C T$. We can use
$
   norm(H)<=2 e^(-F), quad abs(B-w)<=e^(-F/2)
$
on the whole path. Indeed the edge in that
theorem comes with a stopping rule of success
probability at least an inverse polynomial.
The probability of violating the potential
estimate anywhere is at most $e^(-F/2)$ by
(12) there, so take one successful path with
that estimate. These two bounds give (8)
with $F$ replaced there by $F-2$, which is
harmless by increasing the initial exponent.
We require no relation between the paths for
different edges.

#pagebreak()
= Projecting the endpoint

The #pa gives polynomial bounds on the positions
and on all individual field terms throughout
the path. At positions of real launches we
also have polynomial bounds on $w$, since
$abs(G_a)>=e^(-C L) abs(q_a)$ there bounds
each $q_a/v_a$. Use the same bounds at $z_*$.
All these exponents can be chosen before
$C_3$.

Move from $z_*$ to an exact pair point $z_2$
with displacement at most $n^C e^(-T)$ by
the coordinate estimate above. Define $d$ at
$z_2$ as on page six. If $d>=H_0$ the third
label $k$ is unique by the geometry. We have
$abs(G_(k)(z_*))<=n^C e^(-d)$, and a further
displacement from $z_2$ of at most $n^C e^(-d)$
suffices for the exact triple at $z_3$. In this
case all labels outside that triple have
$abs(G_l)>=n^(-C)$ throughout these segments.
Also, at $z_*$,
$
     abs(q_a/v_a^3)<=n^C quad (a in {i,j,k}) .
$
This follows from the individual term bounds
and the column independence. In particular
$abs(q_k)<=n^C e^(-3d/2)<=e^(-d)$.

At $z_*$ the two terms of the pair in $H$
are individually bounded by $n^C e^(-R)$,
by (14) and $D_i>=10T$. For either contact
set under consideration, the sum of the
terms from $W$ outside it costs at most
$e^(-9T)$ whenever that set is used. Indeed
the outside squared distances have modulus at
least $e^(-T/80)/2$ for a pair test and an
inverse polynomial for a triple.

#pagebreak()
= Field and potential tests

For the pair test (5), use its $E$ at the
endpoint. We have
$
       norm(H_E)<=n^C e^(-R), quad
                   abs(B_E-w)<=n^C e^(-T).
$
For the potential use that each omitted
pair term $q_a/v_a$ is bounded by
$n^C abs(G_a)$ and the other weak omitted terms
are even smaller. Continue the roots on $E$
to $z_2$. The other squared distances stay
above $e^(-T/80)/2$ in modulus along this
segment. Thus the derivatives of $H_E,B_E$
are bounded by $n^C e^(T/20)$ by differentiation.
The displacement gives the required bounds in
(5), using $R=o(T)$.

For the triple test use $E$ excluding $k$ too.
The same estimates at $z_*$ hold with $H_E$
replaced by $H_E+C_k q_k/v_k^3$ and with
potential error $n^C e^(-d)$. Keep that
coefficient on $C_k$ fixed on the segments to
$z_3$, continuing the roots on $E$. Now the
derivatives cost only a polynomial and we get
(6). This gives also
$
                   abs(E_i)+abs(E_j)<=e^(-min(R,d)/3)          quad (15)
$
at the triple for every maximizing minor, by
the polynomial column inverse.

For either test the continued roots rotate by
less than $1/100$ from start to finish on the
segments. Thus at most $C n^(2/3)$ switches
are added, by the angular crossing bound as on
page nine of the #po. The switch conditions
follow on enlarging $C_1$.

#pagebreak()
= Verifying the degeneracies

For $d<=H_1$ take any of the specified charts
at $z_2$ and any $h$ of the pair. On the full
graph the endpoint coordinates are bounded by
$n^C e^(-T/2)$ by the displacement and the
depths. Both strengths are below $e^(-T)$.
For $d>=H_0$ take any such chart at $z_3$,
including any $h$ of the triple. The coordinates
are bounded by $n^C e^(-d/2)$ and all three
strengths by $e^(-H_0)$. These are the bounds
in (9). The endpoint signs on $E$ agree with
the chart choices. Indeed the segment
continuations take place within a ball on
which the corresponding ordinary roots are
single-valued.

The local obstruction therefore proves (4)
in every required test. This proves that all
the input edges belong to our graph at the
same $w(x)$, and gives (7). To clarify the
constants, first fix $C_1$ large enough for
the geometry, the displacements and the
switch count of the input theorem. They are
independent of the polynomial level used.
Take $C_3$ large in terms of those polynomial
bounds. The factor $1+F$ is then absorbed by
the unspecified polynomial in (7).

== Reading the tests

The rank conditions are quantitative. In
particular exact singularity of the first
derivative of the exterior field need not
suffice for (4). We give two ways of excluding
edges with just the first derivatives in the
coordinates *before* taking contact roots.
All conditions below are sufficient for
exclusion at the indicated witness. Testing
the graph still allows different witnesses.

#pagebreak()
= A two-label derivative test

At a proposed pair with $d<=H_1$, use any of
the indicated row choices and coordinates.
Choose $h$ of the pair, writing $a$ for the
other label. Set $v_h=0$ and use $x=G_a$,
$t$ as coordinates. Let $f$ be any one
component of $E_perp$, and put $g=E_a$.
Subscripts below denote derivatives at the
center. If
$
        abs(f_t), quad abs(f_t g_x-g_t f_x)
                              quad "are both" >= e^(-T^(3/4)),   quad (16)
$
then (5) and (4) cannot both hold.

In fact assume (5). The constant terms of
$f,g$ have modulus at most $n^C e^(-R/2)$.
The coefficients of any fixed order are at
most $exp(C H_1)$ by Cauchy, since on a disk
of radius $exp(-C H_1)$ in $x,t$ the ordinary
denominators are still comparable in modulus.
This also holds after $x=v^2$, $v=v_a$.

First remove the two constant terms. The
list (2) includes the columns of the multiples
of $f$ and $v^3 g$ after the substitution, up
to the removal. Use $K=5,Q=55$ and restrict
the rows to all monomials through degree $Q$
except
$
                          1,v,v^2,v^3,v^4 .
$
Order the rows by increasing weight with $v$
of weight one and $t$ of weight two, breaking
ties by decreasing degree in $t$.

#pagebreak()
= The pair minor

For each retained row $t^a v^b$ with $a>=1$
use the column of
$
                         t^(a-1) v^b f .
$
It has first entry in that row with coefficient
$f_t$. For the rows $v^b$, $5<=b<=Q$, use
$
                 v^(b-5) (v^3 g-frac(g_t,f_t) v^3 f) .
$
This subtraction uses one of the already chosen
columns and leaves the first entry in the
required row with coefficient
$(f_t g_x-g_t f_x)/f_t$. Terms of larger weight
stay later, or are removed by total degree
truncation. Thus the original square minor,
for the list with constants removed, has
modulus at least $exp(-C T^(3/4))$ by (16).
Here and in the next test the matrix sizes
used for the exclusion are fixed.

Restoring the constant terms changes the minor
by at most $exp(C H_1-R/2)$ by the determinant
expansion. Since
$
              H_1=T^(2/3), quad T^(3/4)=o(J_2),
                          quad J_2=o(R),
$
the minor violates (4). This proves the pair
test. In particular, if for some allowed $f$
the derivative along the conic is substantial,
both choices of omitted label must still pass
the determinant obstruction for a pair to be
degenerate.

The argument uses no lower bound on any of
the weak charges beyond the original polynomial
depth hypothesis. The quantities in (16) use
only the indicated exterior field.

#pagebreak()
= A three-label derivative test

At the triple of (6) both $E_i,E_j$ have
small constant terms as in (15), even for a
static candidate. Use $h=k$ and write
$x=G_i$, $y=G_j$ with $G_k=0$. Take
$
  (a,b)=nabla_(x,y) E_i, quad (c,d')=nabla_(x,y) E_j
$
at the center. If
$
   abs(a), quad abs(d'), quad abs(a d'-b c)
                         quad "are all" >=e^(-T^(1/8)),       quad (17)
$
then the triple cannot qualify. In particular
this applies without testing how large a field
coefficient is needed on $C_k$.

There is another exclusion when the coefficient
at $k$ is substantial. Take $h=j$ and write
$x=G_i$, $y=G_k$ with $G_j=0$. If
$
   abs(E_k), quad abs(partial_x E_i)
                       quad "are both" >=e^(-T^(1/8))         quad (18)
$
at the center, we again have exclusion. One
can interchange $i$ and $j$ in (18).

To see this, remove the small constants of
$E_i,E_j$ and use the columns from the two
contact equations in (2). Write $v,w'$ for
the variables with squares $x,y$. The leading
homogeneous terms in (17) are
$
     v^3(a v^2+b (w')^2), quad
                     (w')^3(c v^2+d' (w')^2) .
$
In (18) use the first of these, with $a,b$
from $E_i$ in the new coordinates, and
$E_(k)(0) (w')^3$ as the other leading term.

#pagebreak()
= The triple minors

Write $p,q$ for the two degrees, either $5,5$
or $5,3$. The absolute resultant of the leading
forms is, respectively,
$
     abs(a^3 (d')^3 (a d'-b c)^2), quad abs(a^3 E_(k)(0)^5).
$
Indeed use the linear factors and multiplicativity
of the binary resultant. The multiplication
matrix of the two forms onto degree $p+q-1$
is square with precisely this absolute determinant,
by the Sylvester formula. All entries are bounded
by a polynomial by the exterior distance bounds,
so its least singular value is at least
$exp(-C T^(1/8))$.

For clarity, in degree $l$ this matrix takes
two homogeneous multipliers of degrees $l-p$
and $l-q$ to the sum of their products with the
two forms, using zero spaces in negative
degrees. Below $p+q-1$ the map is injective
with the same lower bound, by multiplying
everything by a power of $v$ to reach that
degree. Above it the map is surjective with
a right inverse of norm at most $exp(C T^(1/8))$
in any fixed degree. Indeed each target monomial
is a shift of one in degree $p+q-1$ and one
shifts its preimage too.

The sum of the codimensions through any
$Q>=p+q-1$ is $p q$. In fact in the degrees
$l<p+q-1$ these are
$
       l+1-max(0,l-p+1)-max(0,l-q+1) .
$
Sum the arithmetic progressions.

#pagebreak()
= Completing the exclusions

Take $K=p q$, $Q=K(K+6)$. In each degree
through $Q$, choose a maximal size minor of
the leading multiplication matrix with modulus
at least $exp(-C T^(1/8))$. Such a choice follows
from the product of the nonzero singular values
and the sum of squared minors, since the sizes
are fixed. Use the empty determinant in rank
zero. Taking these rows and columns in the
actual Taylor matrix, still with the indicated
constants removed, gives a block triangular
minor. Higher terms only enter subsequent
degrees. Thus the modulus is at least
$exp(-C T^(1/8))$ for a minor of size $N_Q-K$.

At the triple all fixed-order coefficients are
bounded by a polynomial on using the original
variables or the square roots. The restoration
error in this determinant is at most
$
                   n^C exp(-min(R,d)/3)
$
by (15). Since $min(R,d)>=T^(1/3)$ in the
test, the restored minor exceeds $e^(-J_3)$.
This proves both exclusions.

The tests use a single admissible minor to
exclude a witness, while the density conclusion
requires simultaneous failure at separated
points and at a common physical value. We have
no general sparsity bound on configurations
with these failures. In particular the number
of allowable sign choices and severe cancellations
of the exterior field are still issues for an
unrestricted count.

#pagebreak()
= Examples at a physical value

Here are witnesses passing the earlier field
and potential conditions but excluded by the
derivatives. We give one construction for a
pair and one for a triple. It uses signed real
charges and has a real equilibrium giving the
tested value. This is a comparison at the
specified witnesses. There could be other
witnesses for the same edges. We do not claim
a reachable transfer. No regularity condition
on the real equilibrium is used.

Use $A=10$ in the site and charge hypotheses.
In ordinary position coordinates take
$
  a=1/4, quad X_0=(0,0,ii a), quad X_* =0 ,
$
and sites
$
  p_i=(a,0,0), quad p_j=(0,a,0), quad p_k=(-a,0,0).
$
Include $p_k$ only for the triple. These
two or three sites, with index set $I$, have
zero squared distance from $X_0$.

The aim is to have an exterior list $S$ of
fixed size with field
$
       F_(S)(X)=sum_(l in S) q_l frac(X-p_l,R_l^3), quad
                     R_l^2=(X-p_l) dot (X-p_l)
$
satisfying, before common normalization,
$
       F_S (X_0)=0, quad D F_S (X_0)=M,
                         quad M=op("diag")(1,2,-3) .         quad (19)
$
All distances on $S$ at $X_0$ will be nonzero.
We prescribe also that the full field vanish
at $X_*$ and that the full potential there
equal $sum_(l in S) q_l/R_l$ at $X_0$.
Use positive roots at $X_*$.

#pagebreak()
= Interpolation by real strengths

Use an open real ball of possible exterior
sites $p$ in the unit ball separated from
$X_*$ and with squared distances from $X_0$
bounded away from zero in modulus. Take a
fixed analytic branch at $X_0$ as $p$ varies
in the ball, shrinking it if necessary.

The displayed prescriptions give 21 independent
real rows as functions of $p$. Indeed (19) uses
three complex field entries and five complex
entries for the symmetric trace-free derivative.
Take the real field at zero and the real and
imaginary parts of the potential difference
for the other five rows.

To verify independence, write a real relation
using the complex channels at $X_0$ and its
conjugate and the real channel at $X_*$. The
three quadrics
$
                    (X-p) dot (X-p)
$
for these $X$ are distinct and irreducible as
polynomials in complex $p$, by rank three of
the quadratic part. Continue the relation around
a smooth point of one of them away from the
others. Only that channel changes sign. Such
loops are available by joining points in the
complement on complex lines avoiding the
finitely many intersections on each line.
The initial relation extends holomorphically
from the real ball.

Thus each channel vanishes. With $u'=X-p$,
clear the fifth power of the root. The potential,
field and trace-free derivative rows have
homogeneous degrees four, three and two in $u'$.
The quadratics are independent by the pairing
with trace-free matrices, since the derivative
numerator is $(u' dot u') I_3-3u'(u')^top$.
The other two degrees are immediate. This
proves the asserted independence.

#pagebreak()
= Choosing all the sites

Choose 22 exterior sites in the ball so that
every 21 of the columns in this interpolation
problem are independent. This is possible
since independence of the functions gives
a nonzero evaluation determinant and we only
need finitely many open dense conditions by
real analyticity. Require also that among
these sites and the fixed contacts any at most
four are affinely independent. This is another
finite collection of open dense conditions
since the fixed contacts are affinely independent.

Take all remaining sites on a short real arc
$
                    p(t)=p_0+t d_1+t^2 d_2+t^3 d_3
$
in a separate open ball with the same distance
exclusions. The vectors and the center may be
chosen so the least singular value condition
holds with $A=10$. To see this, use first the
four rows $(1,p)$ of the site columns. For
any fixed frozen sublist and $m$ moving sites
making a total of at most four, the exterior
product divided by the Vandermonde in the $m$
parameters tends at zero to the exterior
product with the moving columns replaced by
the first $m$ Taylor columns. This follows by
column divided differences, here of polynomials.
All limiting products can be made nonzero by
generic $p_0,d_1,d_2,d_3$. Indeed one can first
adjoin $(1,p_0)$ and then extend by columns
$(0,d_l)$, for each of the finitely many tests.

Use a fixed short enough interval and parameter
spacing at least $c/n$. The volumes are at
least $c n^(-6)$. The bound also holds for
the full columns and when including infinity,
by using the last coordinate for that column.
The norms are bounded, so the stated margin
follows.

#pagebreak()
= The charges and the witnesses

Take all charges outside the 22 sites equal
to $e^(-20T)$ before normalization. Solve the
fixed real interpolation problem first with
these small charges set to zero. A vector in
the one-dimensional kernel has every entry
nonzero by the subdeterminants. Thus one can
choose a solution with all exterior strengths
nonzero. Restore the small charges and correct
the solution by a fixed right inverse. The
change is $O(n e^(-20T))$. Now divide by the
largest modulus, and designate a maximizing
exterior site as label one. All 22 strengths
stay bounded away from zero, so these are
precisely $S$ and the depth assumptions hold.

Near $X_0$ use $z=(X-p_1)/R_1^2$ and
$v_l=R_l/R_1$ on $S$. This change of position
is locally invertible by the inversion formula,
and $G_l=R_l^2/R_1^2$. Writing
$
               J_X b=(b,-(X-p_1) times b),
$
one has $C_l=J_X (X-p_l)/R_1^2$ and
$H_S=R_1 J_X F_S$ with corresponding normalization.
Also $B_S$ is the square of the exterior
potential. Thus we obtain (5) at the pair in
the first example, and (6) at the exact triple
in the second, with $w=w(X_*)$ and zero errors.
At the triple take $z_2=z_3$. Switch counts
on $S$ are bounded by 22. All other squared
distances at these witnesses have modulus
bounded below by a fixed constant.

It remains to check that the prescribed
derivative excludes these witnesses.

#pagebreak()
= Computing the two exclusions

At $X_0$ put $n_l=X_0-p_l$ for $l in I$.
For a position increment $b$ the differentials
of $G_l$ and $H_S$ are respectively
$
      2 n_l dot b/R_1^2, quad R_1 J_(X_0) M b ,
$
up to the common normalization of the charges
in the second formula. In differentiating the
decomposition of $H_S$ no derivative of the
columns is needed, since $H_S=0$ there.

For the pair put $d_0=(ii,ii,1)$, orthogonal
to both normals. The conic tangent is spanned
by $d_0$, and the tangent with $G_j$ fixed
by $d_0,n_j$. Some component of the remainder
has differential a nonzero multiple of
$b mapsto d_0 dot M b$, since on the image of
$J_(X_0)$ the remainder kills precisely the span
of the two columns. Together with the $i$
coefficient these two rows kill precisely
the $j$ direction before applying $M$.
Thus independence on that tangent is equivalent
to nonsingularity of the restriction of $M$
as a bilinear form. In the basis $d_0,n_j/a$
it has first diagonal entry $-6$ and determinant
$-5$. This proves both conditions of (16).

For the triple let $l_i,l_j$ be dual to the
indicated normals in the basis of all three.
Then $a l_i=frac(1,2)(-1,1,-ii)$, $a l_j=(0,-1,0)$.
With $G_k=0$ the derivative matrix in (17) is
a common nonzero scalar times the restriction
of $M$ to $a l_i,a l_j$. Its entries before
the scalar are $3/2,-1,-1,2$ in row order.
The diagonal entries and determinant are
nonzero. In both computations only finitely
many coordinate and anchor choices occur and
the common normalization stays bounded above
and below. Hence the lower bounds hold for
all sufficiently large $n$.
