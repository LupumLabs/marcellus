#set document(title: "A logarithmic correction for four-site Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.79in, y: 0.69in), numbering: "1")
#set text(size: 14.6pt, lang: "en")
#set par(leading: 0.74em, spacing: 1.02em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let ann = link("maxwell-annulus.typ")[the annulus note]
#let sc = link("maxwell-survival.typ")[the sign-group argument]
#let tr = link("maxwell-trace-obstruction.typ")[the degree proof]
#let contacts = link("maxwell-contact-curves.typ")[the contact-curve analysis]
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let av = math.op("Avg")
#let ii = math.upright("i")

= Paying for four-site contacts only once

At $n>=5$ real sites $p_i in RR^3$ take nonzero signed strengths
$q_i$. We count the isolated off-site zeros of
$
 F(x)=sum_i frac(q_i (x-p_i),norm(x-p_i)^3).
$
Write $Q_(i)(x)=(x-p_i) dot (x-p_i)$ using the bilinear dot product
over $CC$. A *contact* of three noncollinear sites means either
of the complex points
$
                 x_0=b plus.minus ii R v ,
$
where $b,R$ are their circumcenter and circumradius and $v$ is a
real unit normal to their plane. These are the two common zeros
of their $Q_i$. A fourth real site on the circle also has
$Q_(i)(x_0)=0$.

*Result.* Under the conditions on the next page the number is
$
                   exp(O_(A,B)(n^(2/3) log n)).
$
Any number of quadruples may be arbitrarily close to concyclic,
or exactly concyclic. We require polynomial separation from
five-site contacts and a condition on the initial strengths
when a quadruple is extremely close. The latter allows errors
exponentially small in any fixed power of $n$.

The proof is on paper. In the annulus method, some complex lifts
can approach a contact much more closely than any inverse power of
$n$. We sum a logarithm over all the roots in a small neighborhood.
The potentially huge term in this sum can be subtracted at the
start and end of the comparison.

#pagebreak()
= Hypotheses

Fix $A,B>=1$. Normalize by a similarity and a common strength
factor so $norm(p_i)<=1$ and
$n^(-A)<=abs(q_i)<=1$.

+ Pairwise separations and the areas of site triangles are at
  least $n^(-A)$.
+ At either contact of any triple there is at most one *other*
  label $i$ with $abs(Q_(i)(x_0))<n^(-A)$.
+ For each quartet, order it by label, locally calling the entries
  $1,2,3,4$. At either contact of the first three let
  $Delta=Q_(4)(x_0)$. If $abs(Delta)<exp(-n^B)$ impose (1) below.

For this last test set $u_i=x_0-p_i$ and solve
$u_4+sum_(i=1)^3 C_i u_i=0$. Require each $C_i!=0$ and
$
 abs(1+sum_(i=1)^3 C_i w_i^2) >= exp(-n^B)
 quad "for all" quad w_i^3=frac(q_i,q_4 C_i). quad (1)
$
There are 27 choices. The $u_1,u_2,u_3$ are independent by the
nonzero triangle area and imaginary normal component.

At an exact circle, $(C_1,C_2,C_3,1)$ is a real affine dependence.
Then (1) excludes near cancellation of the signed real cube roots
of $C_i q_i^2$, including $C_4=1$, after independent multiplication
by cube roots of unity and normalization by $abs(q_4)^(2/3)$.
The phases also arise in #contacts.

Pages sixteen and seventeen give a weaker test. These hypotheses apply only to the given array. In particular
we do not assume (1) along any complex continuation of the strengths.
For the proof we can increase $A,B$ by fixed amounts, for instance
after sufficiently small perturbations. A test newly required at a
perturbed array with the increased $B$ must, by continuity, have
been required before. Only finitely many tests are involved.

#pagebreak()
= Lifts and scales

First take sites of norm at most two, no four coplanar and
no right triangles. We keep the displayed lower bounds on the
separations and areas and the five-site exclusion. We will use a
full real input $q$ satisfying the strength conditions. Regularization
and passage to these data are given at the end.

For $a_i=q_i zeta_i$ with $1/n<=abs(zeta_i)<=n$ take all
complex lifts solving
$
 r_i^2=Q_(i)(x)!=0, quad sum_i frac(a_i (x-p_i), r_i^3)=0. quad (2)
$
We can allow twice these upper bounds and half the lower bounds
in all local estimates. By #tr and
#link(pm+"ComplexDegree/Generic/Discriminant.lean")[the full-fiber theorem]
there is a nonempty Zariski open set of strengths with
$
       D=2^n (n-1)(9(n-1)(n-2)+16)/8
$
lifts, all simple and no other solutions. Use a sign-invariant
open set obtained by intersecting all sign translates, and take
$q$ there. We call its elements good. On a line through a good
point only finitely many strengths are excluded. Locally the
$D$ lifts are holomorphic branches by the implicit function theorem.

Write
$
 Z_0=(1,x,x dot x), quad Z=(h,y,b)=Z_0/norm(Z_0), \
 g_i=b-2p_i dot y+h norm(p_i)^2=h Q_(i)(x).
$
Norms over $CC$ are Hermitian. In particular $h>0$ and $y dot y=h b$.
Write $P$ in estimates for a positive quantity at most $n^(C_A)$, allowing
the exponent to increase between uses. A polynomial lower bound
means at least $1/P$. Unless specified, all thresholds with this
convention are independent of $B$ and of the actual contact defects.
Take $n$ sufficiently large throughout.

#pagebreak()
= Finding a fourth small distance

Put $d=min_i abs(g_i)$. We show that if $d$ is below a sufficiently
small inverse power of $n$, then at least four labels have
$abs(g_i)<=P d$.

Use columns $V=(h,y)$, $W_i=(1,p_i)$. Put
$l_i=a_i/(sqrt(h) r_i)^3$. By (2),
$sum_i l_i W_i in CC V$.
If even one $g_i$ is small then $norm(V)$ is bounded below by an
absolute constant, since $norm(Z)=1$ and the sites are bounded.

At any two or three sufficiently small $g_i$ the corresponding
$W_i$, together with $V$, have least singular value at least
$1/P$. Here are details, including the chart at infinity.

- For tiny $h$, a small $g_i$ forces $norm(y)>=c>0$. Two small
  entries imply
  $abs(y dot (p_i-p_j))<=P(h+abs(g_i)+abs(g_j))$.
  Thus $y$ has a component of norm at least $c/2$ perpendicular
  to this real difference, provided the thresholds are sufficiently
  small. Subtract $h W_i$ from $V$ and $W_i$ from $W_j$ to obtain
  the two-label assertion. Three small entries would make $y$
  polynomially close to the complex span of a real unit normal
  to the triangle, by the area bound. More explicitly the error
  is at most $P(h+max abs(g_i))$ on the triple. This contradicts
  $abs(y dot y)<=h$.
- Otherwise $h>=1/P$. Subtract $V/h$ from the $W_i$. The Gram
  matrix of $x-p_i$ for the bilinear form has entries
  $(Q_i+Q_j-norm(p_i-p_j)^2)/2$. At zero distances the two-by-two
  or three-by-three determinant has modulus bounded below by
  $1/P$, by separation. This persists for sufficiently small
  $g_i$. All entries and operations here have polynomial size.

#pagebreak()
= From small distances to one contact

For a single column the same singular value bound holds at
solutions of (2). For $h$ tiny use $norm(y)>=c$. For $h>=1/P$, the
point $x$ cannot lie within a sufficiently small inverse power
of $n$ of $p_i$. There the other forces are bounded by $P$,
whereas the norm of this one is at least
$abs(a_i)/norm(x-p_i)^2$.

Order the distance moduli. If the fourth is small enough, apply
the singular value bound to the first three. Their largest
$abs(l_i)$ is at least $d^(-3/2)/P$, while the rest of the
sum has norm at most $P$ times the fourth modulus to the power
$-3/2$. This proves the claimed comparison. If the fourth is
above the fixed small threshold, apply the same argument to
just the entries below that threshold. This contradicts
sufficiently small $d$.

Hence $h>=1/P$, and for the four small entries $abs(Q_i)<=P d$.
Use the first three in label order. Subtract their squared-distance
equations to determine the projection of $x$ onto the triangle
plane up to error $P d$ by the area bound. This gives the
circumcenter $b_0$ up to that error. The normal coordinate $z$
satisfies $abs(z^2+R^2)<=P d$, with $1/P<=R<=P$ by separation
and area. Thus there is a contact $x_0$ with
$
      norm(x-x_0)<=P d, quad abs(Delta)<=P d . quad (3)
$
Every outside $Q_i$ there has modulus at least $n^(-A)$ by the
five-site hypothesis. At $x$ these stay at least $n^(-A)/2$.
The quartet is unique and the two choices of contact are separated
by $2R$. These labels and the choice of contact are locally constant
on the lifts with $d$ sufficiently small. All physical lifts stay
out of this region by the nonreal normal coordinate.

#pagebreak()
= Coordinates at a contact

Fix a quartet and choice of contact with $abs(Delta)$ below a
small inverse power of $n$. We always use label order locally,
even on a different ordering of the full array. By the same
Gram calculation, every triple of $x_0-p_i$ in the quartet has
determinant of modulus at least $1/P$. Cramer's rule gives
$1/P<=abs(C_i)<=P$. No four sites are coplanar in the present
argument, so $Delta!=0$.

Choose holomorphic square roots $R_(l)(x)$ of $Q_(l)(x)$ near
$x_0$ for all outside labels $l$. They and their reciprocals
are bounded by $P$ on a ball of radius $1/P$. This follows
from the five-site condition and the ordinary power series at
a nonzero value. An *exterior sign tuple* $sigma$ prescribes
$r_l=sigma_l R_(l)(x)$ there.

Use the inverse chart $X$ to
$x arrow.r (Q_(1)(x),Q_(2)(x),Q_(3)(x))$ at $x_0$, with $X(0)=x_0$.
For each exterior tuple use $t=r_4$, $r_i=t w_i$ for $i<=3$, and
$
 x=X(t^2 w_1^2,t^2 w_2^2,t^2 w_3^2).
$
After multiplication by $t^3$ the force equation is
$
 sum_(i=1)^3 frac(a_i (x-p_i),w_i^3)
 +a_4 (x-p_4)+t^3 sum_(l " outside") frac(a_l (x-p_l),r_l^3)=0.
 quad (4)
$
At zero it gives all 27 triples $w^0$ with
$(w_i^0)^3=a_i/(a_4 C_i)$. Their entries have modulus between
$1/P$ and $P$, and distinct triples are separated by at least $1/P$.
The derivative in $w$ at zero has columns
$-3a_i u_i/(w_i^0)^4$, with inverse bounded by $P$.

#pagebreak()
= The radial equation

Each of the 27 choices uniquely continues in (4) on
$abs(t)<=r_0$, with $r_0$ a fixed inverse power of $n$, as
$w(t)=w^0+O(P abs(t)^2)$. All functions used here are holomorphic
on a neighborhood of that closed disk. The inverse chart and the
implicit functions really have polynomial radii. Indeed after
translation and multiplication by the inverse derivative one
solves $z=b+E(z)$, with $E(0)=0$ and derivative bounded by
$P(norm(z)+abs(t))$, or by $P norm(z)$ for the inverse chart.
All second derivatives are polynomially bounded on inverse-power
balls by the displayed formulas and separation from the denominators.
Take a ball with derivative bound $1/2$ and then $b$ smaller than
half its radius. In (4), $b=O(P abs(t)^2)$.

Only one equation remains,
$
 cal(R)(t) =Q_(4)(X(t^2 w_(1)(t)^2,t^2 w_(2)(t)^2,t^2 w_(3)(t)^2))-t^2=0 .
$
The chain rule gives $D(Q_4 compose X)(0)=-(C_1,C_2,C_3)$. Thus
$
 cal(R)(t)=Delta-t^2 (1+sum_(i=1)^3 C_i (w_i^0)^2)
                    + O(P abs(t)^4). quad (5)
$
The bounds hold uniformly over all our strength annuli.

Every lift in (3) for sufficiently small $d$ belongs to exactly
one such disk description. Indeed $abs(t)^2$ lies between $d$
and $P d$, and all the ratios $w_i$ and their inverses have
polynomial bounds. Inverting the matrix of $x-p_i$ for $i<=3$
in (4) now gives $a_i/w_i^3=a_4 C_i+O(P abs(t)^2)$. This puts
$w$ inside the uniqueness ball at one separated triple. Conversely
each zero in a disk gives a lift, since $t=0$ is excluded.
At good inputs these zeros are simple by the invertible
eliminations. The label $4$ has both signs represented by $t$.

#pagebreak()
= A cyclic test with a small bias

For our ordering use the low-crossing bound in
#ann, also available in
#link(pm+"Annulus/Ordering.lean")[Lean]. It gives an ordering
such that each range $abs(Q_(i)(x))<=v$ has $O(n^(2/3))$
crossings by consecutive edges, simultaneously for all $x$ and
$v>=0$. Indeed these are real degree-four polynomial inequalities
on the sites in dimension three. Closing the path to a cycle
adds at most one crossing. Direct each edge forward.

For $1-2/n<=beta<=1-1/n$ set
$
 H(r)=product_(i arrow.r j) frac(1+beta r_i/r_j,2), quad
 L=n^(2/3) log n, quad U_0=(3L+log abs(H))_+. quad (6)
$
Set $U_0=0$ when $H=0$. This is continuous and subharmonic
on holomorphic branches. At a physical lift put $z=r_i/r_j>0$.
Then $(1+beta z)/2>=sqrt(beta z)$, so $U_0>=3L+(n/2) log beta>=1$
for large $n$.

For any edges $E$ retained in the cycle let $H_E$ be their
product. If all incident $abs(Q_i)$ lie in $[b_1,b_2]$, then
$
 av_sigma abs(H_(E)(sigma r))^2
   <= 2^(1-abs(E)) exp(C n^(2/3) log(b_2/b_1)). quad (7)
$
Indeed the edge signs are independent except for the full cycle,
where conditioning their product to one costs a factor two.
The independent average per edge is $(1+beta^2 abs(Q_i/Q_j))/4$.
Bound this by $max(1,abs(Q_i/Q_j))/2$ and integrate the crossing
bound against $dif v/v$. A common rescaling of all the moduli is
harmless.

#pagebreak()
= Fixing the bias and the collars

Choose one $beta$ in the indicated interval. At every potential
contact center of page six require
$
         abs(1+beta r_i/r_j)>=n^(-12)
$
on all exterior edges (both endpoints outside the quartet), with
both choices of relative sign. Also require this on internal edges
of the quartet for the limiting ratios at the *initial* $q$,
for every one of the 27 triples in (4), with $w_4^0=1$.
There are $O(n^5)$ tests. For a fixed complex $z$, the forbidden
interval $abs(1+beta z)<n^(-12)$ has length at most $4 n^(-12)$,
since a failure requires $abs(z)>=1/2$. Thus the choice exists.

Fix $tau=n^(-C_A)$ sufficiently small, and take the inner region
$d<tau$ and its collar $tau/2<=d<=2tau$. Use every quartet and
choice of center with
$
                     abs(Delta)<=P_0 tau ,
$
where $P_0$ is twice the polynomial bound in (3), fixed before
choosing $tau$. These are the *listed contacts*. In particular
they satisfy the conditions of page six. The inner region and
collar are classified uniquely as on page five and lie inside the
disk descriptions. Here and below this means every lift in those
regions for all the strength annuli.

The sum of the changes of the logarithms of the moduli of the
exterior factors from their center values is at most one in
absolute value, keeping the sign tuple fixed. Indeed (3) and the
bias bound give $O(P tau)$ per factor, absorbed in the choice of
$tau$. There are at most eight other edges. On the collar each
factor has modulus at most $P$, since $abs(g_i)<=C$ and
$d>=tau/2$. Thus on the collar
$
 abs(H)<=exp(1) P abs(H_("out")(x_0,sigma)),
$
where $H_"out"$ denotes just the exterior product at the center.

#pagebreak()
= Keeping only rare sign choices

At a listed contact enable precisely the exterior sign tuples with
$
                    abs(H_("out")(x_0,sigma)) >= exp(-5L).
$
The fraction enabled is at most $2^(-n) exp(O_(A)(L))$ by (7)
and Markov's inequality, since the exterior edges number at
least $n-8$ and their squared distance moduli at the center
are between $1/P$ and $P$. This test involves no strengths,
including when the internal cube roots move or permute.

Define $U=U_0$ except in the inner region, where on disabled
tuples we set $U=0$. This agrees with $U_0$ on the collar
for large $n$, by the last estimate. On the inner region the
listed contact and exterior signs are locally constant.
Consequently $U$ is still continuous and subharmonic on every
local holomorphic branch, and $U>=1$ at physical lifts.

There is also a direct estimate outside. Over a good input
let $T_"out"$ be the sum of $U$ on lifts with $d>=tau$. Then
$
      av_sigma T_("out")(sigma a) <= D 2^(-n) exp(O_(A)(L)).
                                                        quad (8)
$
For the sign average use the bijection $r arrow.r sigma r$
between the fibers. At $d>=tau$ (7) applies to the full cycle
and $U<=exp(6L) abs(H)^2$ by (6). These estimates are uniform in
the complex strengths in the annuli.

We now compute an additive correction for the inner region.
The rare event on the exterior edges makes the number of
enabled disks small, even though we must take *all* the zeros
of a disk into account. The number of listed contacts is at
most $2 binom(n,4)$. Thus the number of enabled disks, 27
per enabled tuple per contact, is at most $exp(O_(A)(L))$, using
$2^(n-4)$ exterior tuples at each contact.

#pagebreak()
= A uniform upper comparison

Write $b_I$ for the number of directed edges entering a quartet
$I$ from its exterior, so $1<=b_I<=4$. On its inner lifts each
of these factors in (6) is at most $P/abs(t)$, since
$abs(r_i/t)$ and its inverse are polynomially bounded for the
four internal labels. Every other factor is at most $P$.
Consequently
$
          U<= b_I log frac(r_0,abs(t))+P
$
on the inner lifts of an enabled disk. Here $P$ may absorb
$O_(A)(n log n)$ and $r_0$ is the disk radius on page seven.
By Jensen's formula on the whole disk,
$
  sum_(cal(R)(t)=0, abs(t)<r_0) log frac(r_0,abs(t))
    <= log frac(1,abs(Delta))+O_(A)(log n).
$
Indeed the constant term is $Delta$ and the supremum is
polynomially bounded. Use increasing radii if necessary.

Define the number
$
 J=sum_("enabled disks") b_I log frac(1,abs(Delta)).
                                                        quad (9)
$
It is independent of $a$ because the number of internal choices
at every exterior tuple is always 27. Let $T(a)$ be the sum
of $U$ over the full fiber. The preceding bounds give
$
 T(a)-J<=V(a):=T_("out")(a)+P (N_("in")(a)+N_"disk"),
$
where $N_"in"$ counts *enabled inner lifts* and $N_"disk"$ counts
enabled disks. We used positivity of the Jensen summands to
include roots outside the inner region. No bound on the number
of zeros per disk was used. In the sign average each inner lift
has probability at most $2^(-n) exp(O_(A)(L))$ of being enabled.
Thus (8) and page ten give
$
                  av_sigma V(sigma a)<=exp(O_(A)(L)). quad (10)
$

#pagebreak()
= Recovering the subtraction at the initial strengths

We claim that at $q$ the inner contribution is at least
$J-exp(O_(A,B)(L))$. This is where (1) is used.

A disk with $abs(Delta)>=exp(-n^(B+2))$ costs at most
$4 n^(B+2)$ in (9), so we can ignore its nonnegative contribution.
In each remaining enabled disk put
$
                H_0=1+sum_(i=1)^3 C_i (w_i^0)^2 .
$
Now $abs(H_0)>=exp(-n^B)$. By (5), on the circle
$abs(t)=2 sqrt(abs(Delta/H_0))$ the quadratic term dominates
the sum of the constant and the remainder. Indeed the remainder
divided by $abs(Delta)$ is at most $P abs(Delta)/abs(H_0)^2$.
Rouché's theorem gives two roots inside, counted with multiplicity.
They are simple at the good input. They are in the inner region
since $d<=abs(t)^2$, and they are distinct across the disks.
For this last assertion, $x$ is within $P abs(t)^2$ of its
listed center. The other distances outside the quartet are
bounded below there, and the choice of signs and of implicit
function is unique.

Each entering edge now has modulus at least $1/(P abs(t))$.
Edges leaving the quartet have modulus at least $1/4$, and
internal factors have a polynomial lower bound by the bias
choice and $w(t)=w^0+O(P abs(t)^2)$. The exterior product has
logarithm at least $-5L-1$. Hence the two lifts together give
at least
$
         b_I log frac(1,abs(Delta))-n^(O_(A,B)(1))
$
in $U$. The claim follows by the disk count. If $M$ physical
lifts are present, they are all outside, giving
$
                 M<= T(q)-J+exp(O_(A,B)(L)). quad (11)
$

#pagebreak()
= Sign averaging after subtraction

As a function on good inputs, $T-J$ is continuous and separately
subharmonic by analytic continuation of the full set of lifts.
It might have negative values. Instead apply the comparison to
$
                        W=(T-J)_+ .
$
This remains continuous and separately subharmonic there. Also
$W<=V$ by page eleven. In particular $W$ is bounded, including
near the excluded inputs in the product of annuli, and the
sign average of $W$ is at most $exp(O_(A)(L))$.

Here is the comparison from #ann in this setting. On a closed
annulus $1/n<=abs(z)<=n$ take a nonnegative subharmonic function
$f$, continuous up to the boundary, allowing finitely many
exceptions off $1,-1$, with
$(f(z)+f(-z))/2<=K$ at good pairs. Then
$
                      f(1)<=(1+4/(n+1))K.
$
On the right half of the annulus majorize the average of
$f(z),f(overline(z))$ by
$
 K op("Re") (1+frac(2z,n+z)+frac(2,1+n z)).
$
This harmonic function is at least $K$ there and at least $2K$
on the circular arcs. Use the pair estimate on the imaginary
axis and $f<=2K$ elsewhere. Enlarge exceptions by conjugation
and negation. Adding to the subharmonic side an arbitrarily
small positive multiple of the sum of $log(abs(z-b)/(3n))$ over
these punctures permits the maximum principle even at boundary
exceptions. Then let that multiple tend to zero.

Starting with (10), remove sign averages one coordinate at a time,
fixing the removed entries at $q_i$. Each slice through a good
input has only finitely many exceptions and sign translates
are good simultaneously. The total cost is at most
$(1+4/(n+1))^n<=exp(4)$. Thus $W(q)<=exp(O_(A)(L))$ and (11)
gives the asserted estimate on good fibers.

#pagebreak()
= Ordinary isolated equilibria

Given the original real array, apply
#link(pm+"Challenge/Bound.lean")[one-site regularization]
to retain at least the original isolated count as regular
equilibria at arbitrarily nearby sites, keeping all strengths.
Use a further small real perturbation to achieve the site
assumptions on page three and a good real input. This is possible
by avoiding finitely many nonzero polynomial equations in the
sites and then in the strengths. The selected regular equilibria
persist in disjoint neighborhoods by the implicit function theorem.

For clarity about thresholds, the enlarged bounds on site norms
and on the exponents $A,B$ hold after all sufficiently small
moves. Distances, areas and contacts vary continuously here.
For each triple at most one additional label can have
$abs(Q_(i)(x_0))<=n^(-A-1)$ at the original array. The other
labels remain outside this tighter threshold. For the tests in
(1) use the same argument and continuity of the separated cube
roots at the required inputs. A small common renormalization of
strengths is harmless. This transfers the estimate, including
to exact circles and configurations with nonisolated equilibria.
Finitely many small $n$ can be absorbed using the full degree
bound with the same regularization.

== Size of the excluded set of strengths

At fixed sites subject to the first two geometric conditions,
the last condition excludes little relative volume. For example,
take independent real strengths with densities bounded by
$n^A$ supported where $n^(-A)<=abs(q_i)<=1$.
For large $n$ the probability of failure of (1) is at most
$
                        n^(O_(A)(1)) exp(-n^B).
$
Indeed at each tested center the coefficients $C_i$ and their
inverses are polynomially bounded. Holding the last three
strengths fixed, each choice gives a complex affine function of
$abs(q_1)^(2/3)$ with slope modulus at least $1/P$. Use a union
bound over the choices and the quartets. This statement is
uniform in the actual defects, however small.

#pagebreak()
= Scope and a resonant control

Under polynomial four-column margins and polynomial strength
ratios #ann already gives the same rate. Here the triangle and
five-site conditions control the geometry *around* a single
four-site contact. They need no lower bound at all on the fourth
distance. The initial test (1) lets us pay for that missing
bound through a local sum. For an exact dependence with a margin
on each independent list, #sc also gives bounds with appropriate
value hypotheses on the physical roots. This argument needs no
value test but assumes (1) on the data.

There is a genuine loss in the simple recovery argument when
(1) is dropped. For example take two concentric squares in a
plane, with distinct radii and with a generic relative rotation.
Give the vertices alternating strengths $1,-1,1,-1$ on each.
The whole perpendicular axis consists of equilibria. At either
complex contact of the first square the second square has nonzero
distance squares. Take equal radii within each square, with a
fixed analytic sign for the second square near the contact.
Then (4) continues the axial branch, and $cal(R)$ is identically
zero. The first square has $H_0=0$.

These eight sites can have no collinear triple and no five
concyclic. A line through any two vertices of one square can
be avoided by every vertex of the other by excluding finitely
many rotations. Any five vertices include three from the same
square, which determine its circle. In particular the example
does not require additional contact labels. It concerns the
limiting radial equation, before making the generic site and
strength perturbations.

The example does not imply large isolated counts. Removing the
initial nonresonance criterion, extending the estimate to arbitrary
strength ratios or dropping the remaining geometric conditions
are separate open steps for this argument.

#pagebreak()
= A higher-order replacement for (1)

One can weaken the third hypothesis on page two as follows.
Whenever $abs(Delta)<exp(-n^B)$, use the disks of pages six and
seven at the given strengths. Require, for every internal choice
and exterior sign tuple, that
$
      max_(0<=k<=n^B) abs([t^k] cal(R)(t)) >= exp(-n^B).
                                                        quad (12)
$
As before require the $C_i$ to be nonzero. The disks are given
by (4), regardless of the value of $Delta$, even at zero.
The quadratic coefficient recovers (1). Again this is a finite
test that persists under sufficiently small perturbations with
$B$ increased. Local choices of the cube and square roots vary
continuously, and we check all choices. For good data alone it
suffices to check just enabled disks.

Only page twelve requires a new argument. For an enabled disk
with $abs(Delta)<exp(-n^B)$, put $rho=exp(-n^2)$. All zeros with
$abs(t)<rho$ represent distinct inner lifts, including across
disks as before. By the same edge bounds as on page twelve
each gives, for sufficiently large $n$,
$
      U>=b_I log frac(1,abs(t))-O_(A)(n log n)
          >=b_I log frac(rho,abs(t)).
$
We have absorbed the entire loss per lift by shrinking the radius.

For the analytic function $cal(R)$ choose $P>=1$ bounding its
modulus on the disk of page seven. By the Cauchy inequalities
and (12), somewhere on $abs(t)=rho/2$,
$
             log abs(cal(R)(t)) >= -n^(O_(A,B)(1)).
$
The Poisson kernel from that point to the circle of radius $rho$
has density at least $1/3$ relative to uniform measure. Apply
the submean inequality to the nonpositive function
$log(abs(cal(R))/P)$. Its circular mean is at least three times
its value at that point. If needed use a lower truncation of the
logarithm and then monotone convergence.

#pagebreak()
= Recovering from the whole background

Jensen's formula now gives
$
  sum_(cal(R)(t)=0, abs(t)<rho) log frac(rho,abs(t))
    >= log frac(1,abs(Delta))-n^(O_(A,B)(1)).
$
This proves (11) under (12) with the same rate. The other disks
with larger $abs(Delta)$ have polynomial cost per disk in (9).

The first odd coefficient which can help here has an explicit
interpretation. Set $M(x)$ to be the matrix with columns $x-p_i$
for $i=1,2,3$, and use
$
 G(x)=sum_(l " outside") frac(q_l (x-p_l),r_l^3),
 quad b=vec((w_1^0)^2,(w_2^0)^2,(w_3^0)^2),
 quad v=D X(0)b .
$
At a disk with the indicated choices we have
$
              [t^5] cal(R)(t) = -frac(4,3 q_4) v dot G(x_0).
                                                        quad (13)
$
Indeed (4) gives
$
 frac(q_i,w_i^3)
  =-q_4 (M(x)^(-1)(x-p_4))_i
             -t^3 (M(x)^(-1) G(x))_i .
$
The leading values are $q_4 C_i$. Since $w-w^0=O(t^2)$, the
position $x$ has no linear or cubic term. Thus the cubic coefficient
of $w_i^2$ is
$
   frac(2(w_i^0)^2,3 q_4 C_i) (M(x_0)^(-1) G(x_0))_i .
$
Pair with the row $-(C_1,C_2,C_3)$ to get the fifth coefficient
of the radial equation. There are no mixed contributions at that
order because the inputs to $Q_4 compose X$ start at order two
and have zero cubic term. Since $D X(0)=(2 M(x_0)^top)^(-1)$,
this gives (13). Thus even at quadratic resonance the exterior
field can supply the needed estimate. The example on page fifteen
shows why a higher coefficient need not always suffice.
