#set document(title: "Spherical weights at resonant Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.69in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.1pt)
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let pa = link("maxwell-angular-contacts.typ")[the path contact note]
#let sp = link("maxwell-angular-packets.typ")[the spherical test]
#let dg = link("maxwell-trace-obstruction.typ")[the degree theorem]
#let re = math.op("Re")
#let av = math.op("Avg")
#let ii = math.upright("i")

= Spherical weights at resonant contacts

For real sites $p_i$ and nonzero real strengths $q_i$ in three
dimensions consider all complex lifts $(x,r)$ satisfying
$
 r_i^2=Q_(i)(x)=(x-p_i) dot (x-p_i)!=0, quad
 sum_i q_i (x-p_i)/r_i^3=0 .
$
Use the complex bilinear dot product and Hermitian norms.
A physical lift has $x$ real and every $r_i>0$.
Write $B_y^T$ for #sp on a list $T$ of distinct labels, with
real off-site center $y$. Its definition is recalled below.

*Result.* With $O(log n)$ omissions, page four gives polynomial
control of the nearest nonresonant four-site packets.
At resonance, even this test can have a very large negative sum
after grouping the packets and all their signs.

There are fixed $A>K>0$ and $c>0$ such that for all sufficiently
large multiples of six $n$, one full simple array with
$norm(p_i)<=2$, $c<=q_i<=1$ and at least one physical lift has
$
 sum_(min_i abs(Q_(i)(x))<=n^(-K)) re B_y^(T)(x,r) <= -n^n . quad (1)
$
This holds simultaneously for every physical equilibrium center
$y$ and every list $T$ deleting at most $n/48$ labels. The sum takes
all lifts in the indicated region. They all have nonreal position.

Sites can have rational coordinates with $O(log n)$ bits.
Pair distances, triangle areas, tetrahedron volumes and absolute
right-angle dot products can all be at least $n^(-A)$.
The results here are paper proofs. The appendix obtains a
positive reversal by adjoining just $frac(4n,3)$ further lifts.

#pagebreak()
= The matching expansion

Let $d_i=norm(y-p_i)$, $d_(i j)=norm(p_i-p_j)$ and
$Q_(y)(x)=(x-y) dot (x-y)$. Use the numerator
$
 N_(i j)(x)=frac(Q_(i)(x)d_j^2+Q_(j)(x)d_i^2-Q_(y)(x)d_(i j)^2,2d_i d_j).
$
If $M$ is a perfect matching on an even set $V$, put
$
 F_M=product_({i,j} in M) frac(N_(i j)(x),r_i r_j), \
 B_y^T=2^(-abs(T)) sum_(V subset.eq T, abs(V) " even")
               frac(1,abs(V)+1) av_M F_M . quad (2)
$
Use the uniform matching average and include the empty matching.
The sum of $B_y^T$ over all formal distance signs at a fixed
position is $2^(n-abs(T))$. The same scale factor occurs for the
full trace. At general sites and a full simple fiber, the trace is
$D_n 2^(-abs(T))$, with $D_n$ the degree from #dg. Spherical
averaging gives weights in $[0,1]$ at every real position, with
value $1/(abs(T)+1)$ on the positive lift at $x=y$.

For $abs(T)=n-O(log n)$, a polynomial lower bound on the
*entire* nonreal sum at physical centers would suffice for the
polynomial counting problem by #sp. The example defeats a
particular split of that sum at one fixed inverse-power scale.
The global nonreal sum has modulus at most $2D_n$, so the
remaining nonreal lifts must compensate almost all the loss in
(1). Also, deleting linearly many labels has exponential cost
in the positive comparison. We include that range to measure
the persistence of the local obstruction.

#pagebreak()
= The contact calculation

We use pages three through eight of #pa. At one nonreal contact
$x_0$ of the first three sites in a quartet $I={1,2,3,4}$,
write
$
 Delta=Q_(4)(x_0), quad sum_(i in I) C_(i)(x_0-p_i)=0, quad C_4=1 .
$
The first three columns are independent and we assume $C_i!=0$.
Other labels $l$ are called exterior and $Q_(l)(x_0)!=0$.
Use $t=r_4$, $r_i=t w_i$ on $I$, with $w_4=1$, and
$r_l=sigma_l R_(l)(x)$, $R_l^2=Q_l$, with analytic choices near
$x_0$. At zero take all 27 words $(w_i^0)^3=q_i/(q_4 C_i)$
for $i<=3$. Each word and exterior sign tuple gives one chart
for the multiplied force and the first three squared distances.
Its remaining equation and logarithmic derivative are
$
 cal(R)=Q_(4)(x(t))-t^2=Delta-H t^2+O(t^4), \
 H=sum_(i in I) C_(i)(w_i^0)^2, quad
 G=frac(t cal(R)'(t),cal(R)(t)).
$
For $Delta!=0$ sum the values of $F_M$ at all the roots inside
the charts over every word and sign tuple. On any common circle
of radius $rho$ in the charts, free of roots, the answer is
$
        sum_(w^0,sigma) frac(1,2pi ii) integral_(abs(t)=rho)
                    F_M G frac(dif t,t). quad (3)
$
Indeed a matching is a subgraph of a path. Every nonempty
matching has odd endpoints. Thus the unwanted residue at zero
vanishes in the sum, exactly as in the path calculation.
Multiplicity is included. We call this whole set of lifts a
packet, for the specified radius.

#pagebreak()
= A polynomial bound without resonance

Suppose for some fixed $a>=1$ that sites have norm at most two,
the first triangle has area at least $n^(-a)$ and
$
 abs(q_i), abs(C_i) in [n^(-a), n^a], quad
 abs(Q_(l)(x_0)), abs(H)>=n^(-a)
$
for all relevant indices and all words. Here $C_i$ concerns
only the quartet. There are fixed $b,c$ depending only on $a$
such that, for $0<abs(Delta)<=n^(-c)$, the radius $rho=n^(-b)$
gives a packet with two roots per chart and
$
        abs(sum_("packet") B_y^T)<=2^(n-abs(T)) n^(O_(a)(1)).
                                                         quad (4)
$
This holds at all off-site real centers simultaneously.

Write $P$ for polynomial bounds with exponents depending only
on $a$ in this argument. Before the substitution
$z_l=t^3 sigma_l$ on page three of #pa, allow $z_l=t^3 u_l$
with independent $abs(u_l)<=1/rho$. The charts exist on
$abs(t)<=2rho$ for large enough $b$. The inverse triangle chart,
exterior square roots and implicit force rows have polynomial
scales by the derivative argument on page eighteen there.
Here $w_i=w_i^0+O(P rho^2)$ since all chart inputs have size
$O(P rho^2)$. Hence on $abs(t)=rho$
$
        cal(R)=Delta-H t^2+O(P rho^4).
$
Choose $b$ large, then $c$ larger still. Rouché gives two roots
throughout this polydisk of parameters, with $G$ of polynomial
size on the contour by Cauchy's estimate. Different words
remain separated. We can take the bound on $G$ to be an
absolute constant by using the expansion out to $2rho$.

#pagebreak()
= Decay in the exterior signs

For a matching on $V$ write $m=abs(V inter I)$ and
$r=abs(V without I)$. In (3) first remove the explicit
$chi=product_(l in V without I) sigma_l$ from $F_M$ and let
the remaining dependence on the exterior signs vary through
$u$. On the contour the product with $G$ is then holomorphic
on the polydisk above, of modulus at most
$
                     rho^(-4) P^(r+1).
$
The exponent in $P$ can be chosen before $b$. Each exterior
radical costs only a polynomial, each of at most four internal
ones costs at most $P/rho$. The numerators have polynomial
bounds uniform in $y$ by the expansion on page four of #sp.

Taking the uniform average with $chi$ costs a factor at most
$rho^r$. Indeed a signed average in one variable replaces a
function by its odd part evaluated at one. The odd part has
the same sup bound and vanishes at zero, so Schwarz's lemma
gives a gain of $rho$. Iterate over the $r$ selected exterior
labels, taking ordinary averages in the others.

There are $O(n^r)$ choices of $V$ at a given $r$ including the
constant number of choices inside the quartet. The matching
average costs nothing further. Choose $b$ with $n P rho<=1/2$.
Sum the geometric series, include $2^(n-4)$ for the sign words
and $2^(-abs(T))$ in (2), and obtain (4).

This argument applies to the contacts in the large negative
path example. In that example $H$ can be small by a fixed power
of $n$ and the defects can be taken as small as needed. The
ability to test the exterior signs on the whole polydisk is the
point that will fail at resonance.

#pagebreak()
= Plan of the resonant construction

Let $n=6k$ with $k$ sufficiently large. Place $k$ unit circles
in a plane. Each contains four sites, the *quartet* of its group.
Every other site lies strictly outside that circle, at a very
small squared distance from its nonreal contacts. One more site
per group, the *control*, will have its strength adjusted to
make a signed sum of exterior forces small at just two opposite
sign words. The remaining $k$ sites, called *additional sites*,
occupy a separate arc.

The construction has two small scales
$
                eta=n^(-B), quad delta=n^(-D),
$
initially $B>=20$, $D>=200$. We choose $B$ sufficiently large
and then $D$ sufficiently large. In the next estimates $P$ denotes
varying upper bounds of the form $n^C$ with $C$ independent of
*both* exponents. We display the costs in $eta,delta$ explicitly.
Use fixed positive comparison constants in $asymp$ and $O$.

For all the charts of the planar array we evaluate the limits
of (3) on closing the last gap $Delta$. This means computing
constant Laurent coefficients of $F_M G$ on circles enclosing
only $t=0$ in the limiting data. The calculation will give a
large negative answer for *each* matching testing almost all
labels when we add the answers at all groups. The use of all
groups lets us handle arbitrary deletions.

We subsequently take nonzero defects at full simple data.
The selected circles contain five roots for one word and two
for each of the others, for every exterior sign choice. We
verify that they capture precisely the region in (1).
The auxiliary planar array itself is never used as the full
simple fiber.

#pagebreak()
= Two narrow arcs

Identify the plane with $CC$ for real planar geometry only.
For $1<=g<=k$ set
$
 t_g=cos frac((2g-1) pi,2k), quad
 v_g=exp(ii r t_g), quad r=n^(-3).
$
Here $t_g$ is a real node, unrelated to the radial variable.
Write $s_(g h)=r abs(t_g-t_h)$ for $h!=g$.
Then $c n^(-5)<=s_(g h)<=2 n^(-3)$ by the cosine difference
formula. Put
$
 L_0=n^14, quad
 S_g=sum_(h!=g) 1/s_(g h), quad
 mu_g=(M_0 L_0 S_g)^(-2/3)
$
for a sufficiently large *constant* $M_0$.
Thus $c n^4<=S_g<=C n^6$, and
$n^(-14)<=mu_g<=C n^(-12)$.

Take the center $b_g=delta v_g$ and radius one. Use the sites
$
 p_(g j)=b_g+v_g exp(ii c_j n^(-14)), quad
    (c_1,c_2,c_3,c_4)=(1,2,4,8), \
 p_(g *)=b_g+v_g sqrt(1+delta mu_g) .
$
The last site is the control. Put the $k$ additional sites at
radius $1+3delta$ with angles evenly spaced in $[pi-r,pi+r]$.

We allow independent planar changes of size $O(delta n^(-100))$
in these coordinates, keeping each quartet on its unit circle
with the correspondingly perturbed center. Separation is at
least $c n^(-14)$ and triangle areas at least $c n^(-42)$.
Indeed projection radially to the unit circle changes positions
by $O(delta)$, and then the area is a quarter of the product
of the three chord lengths.

#pagebreak()
= Squared distance scales

At group $g$ use either contact $x_g=b_g plus.minus ii v$
where $v$ now denotes a fixed real unit normal. For every exterior
label $l$ put
$
 D_l=frac(Q_(l)(x_g),delta)=(norm(p_l-b_g)^2-1)/delta .
$
These are *scaled* squared distances. Write $*$ for the group's
own control label. Uniformly,
$
 D_* &= mu_g (1+O(n^(-2))), \
 D_l &= s_(g h)^2 (1+O(n^(-2))) quad
                 (l "in another group" h), \
 D_l &= 8 (1+O(n^(-6))) quad (l "additional"). quad (5)
$
For instance on another group, before its small angular
adjustments, the leading term is
$2 v_h dot (v_h-v_g)=norm(v_h-v_g)^2$.
The angular changes cost $O(n^(-14))$ in $D_l$, the radial
shift of another control costs $O(n^(-12))$, and
$s_(g h)^2>=c n^(-10)$. The additional directions are within
$O(r)$ of the antipode, so their dot product with $v_g$ differs
from $-1$ by $O(r^2)$.

Fix the permitted changes so the planar sites and the circle
centers are rational with $O(log n)$ bits, with these $k$
quartets the only concyclic ones. This follows just as on page
ten of #pa. Choose rational centers first. On each of their
circles use rational unit directions on grids fine enough for
the required precision, skipping the $O(n^3)$ forbidden points
from earlier triples on other circles. At sites free to move
in the plane use ordinary rational grids. The bit constant may
depend on $D$. The nondesignated fourth gaps thus have an
inverse-power lower bound with exponent allowed to depend on $D$.

#pagebreak()
= Precisely one resonant word

Fix a group and write $p_i$ locally for its four sites.
Normalize the real affine dependence $C$ by $C_4=1$.
Uniformly in the groups
$
        (C_1,C_2,C_3,C_4)=(-8,14,-7,1)+o(1).
$
Indeed on writing $u=n^(-14)$, the direction coordinates after
translation and rotation are $(cos(c_i u),sin(c_i u))$.
Subtracting the common first coordinate one and scaling the
rows gives in the limit the functions $1,c_i,c_i^2$.
The rational changes are negligible even after division by
$u^2$. The listed dependence is checked on these three rows.

Use the affine function on the plane
$
          L(p)=1+L_0 v_g dot (p-p_4).
$
On the quartet $L(p_i)=1+O(n^(-14))$. Set
$
 q_i=abs(C_i) L(p_i)^(3/2), quad
 w_i^0="sgn"(C_i)sqrt(L(p_i)) .
$
This is the real word, $q_4=w_4^0=1$, with
$H=sum_(i<=4) C_i L(p_i)=0$. All other words have
$abs(H)>=c>0$. Indeed, partition the four limiting coefficients
by the three cube phases of the squares. For the phased sum
and the original sum both to vanish, the three real group sums
must all be zero. No proper nonempty subset of $-8,14,-7,1$
has sum zero.

The exterior values satisfy
$
 L_* &= 1+O(n^(-14)), \
 L_l &= -L_0 s_(g h)^2 / 2 (1+O(n^(-2))) quad (l "in" h!=g), \
 L_l &= -2 L_0 (1+O(n^(-6))) quad (l "additional"),
$
where $L_l=L(p_l)$. These follow by the same dot product
estimates as (5).

#pagebreak()
= Tuning all the controls

In each row $g$ consider the coefficients
$
                  f_(g l)=L_l D_l^(-3/2).
$
Only the own control has a positive coefficient, comparable
to $M_0 L_0 S_g$. On other groups the moduli are comparable
to $L_0/s_(g h)$ and on additional labels to $L_0$. All the
comparison constants can be chosen independently of $M_0$
for large enough $n$ after fixing $M_0$.

Set the additional strengths to one. We choose the control
strengths to satisfy, simultaneously,
$
     (1-eta) f_(g *) q_*
            = sum_(l "exterior",l!=*) abs(f_(g l)) q_l .
                                                         quad (6)
$
After division by the coefficient on the left, the system is
$u=b+T u$ for the controls. The matrix is nonnegative with
row sums at most $C/M_0$, and $c/M_0<=b_g<=C/M_0$ by the
bounds on the quartet strengths and $S_g$. Fix $M_0$ large
enough that the row sums are at most $1/2$. The geometric
series solves the system with every strength bounded above
and below by fixed positive constants.

Let $J$ be the exterior labels except $*$, $N=abs(J)=n-5$, and
$
 x_l=frac(abs(f_(g l)) q_l,f_(g *) q_*), quad l in J .
$
We have $sum_J x_l=1-eta$ and $x_min=min_J x_l>=n^(-7)$
for large $n$. The $k$ additional labels have the smallest
weights up to a factor $1+O(n^(-6))$, by (5) and their equal
strengths. Specifically
$
 x_l<=x_min (1+O(n^(-6))) quad (l "additional").
$

#pagebreak()
= Coefficients on the sign cube

Use independent uniform signs $tau_l$ on $J$, and set
$
 R(tau)=frac(1,1-sum_J x_l tau_l), quad
 hat(f)(S)=av_tau f(tau) product_(l in S) tau_l .
$
All coefficients of $R$ and $R^2$ in this basis are nonnegative
by geometric expansion. For $abs(J without S)<=k/3$ we claim
$
 hat(R)(S)<=C 2^(-N)/eta, quad
 hat(R^2)(S)>=c 2^(-N)/eta^2 . quad (7)
$
The second inequality holds for every $S$. Indeed, for
$j=1,2$ use the Laplace integral
$
 hat(R^j)(S)=2^(-N) integral_0^infinity
       u^(j-1) exp(-eta u) Psi_(S)(u) dif u, \
 Psi_(S)(u)=product_(l in S)(1-exp(-2x_l u))
            product_(l in J without S)(1+exp(-2x_l u)).
$
This follows by averaging the factored exponential and using
(6). From $u>=log(2n)/(2x_min)$ the product is at least $1/2$.
The interval $[1/eta,2/eta]$ lies there, giving the lower bound.

For the upper bound put $w=exp(-2 x_min u)$. When $w<n^(-2)$,
$Psi_S<=exp(n w)<=2$. Otherwise
$
 log Psi_S <= 2 abs(J without S) w - sum_J exp(-2 x_l u)
        <= 2 k w/3 - k w (1-o(1)) <= 0 .
$
Use the $k$ additional labels with
$exp(-2x_l u)>=w^(1+C n^(-6))$.
This proves (7). In particular the first-power estimate still
applies after changing a bounded number of indices when the
initial number omitted is at most $k/4$.

#pagebreak()
= Physical centers and numerators

Every constructed array, including tiny perturbations with
positive strengths, has at least one physical root. Indeed the
two sets of sites lie in shrinking neighborhoods of $(1,0,0)$
and $(-1,0,0)$ and, after dividing by total mass, both carry
mass bounded below by a fixed positive constant. For two such
point masses the axial zero between them stays in a compact
subinterval and is simple. If their distances from it are $d_i$
and normalized strengths $q_i$, the eigenvalues are $-2s,s,s$
with $s=sum q_i/d_i^3$. On a fixed small neighborhood the
normalized fields are uniformly close in $C^1$ to the fields
of the two aggregate masses. The frozen inverse derivative
iteration gives a zero there.

All physical centers satisfy $norm(y)^2<=1-n^(-32)$. As on
page twelve of #pa, the nearest-site force compared to the
others gives a minimum distance at least $c n^(-29/2)$ using
the separation $c n^(-14)$ and total mass $O(n)$.
The barycenter identity gives
$
        norm(y)^2<= max_i norm(p_i)^2-min_i norm(y-p_i)^2 .
$
Here the sites have norm at most $1+O(delta)$ and under tiny
perturbations the normal coordinate of any physical center is
bounded by the largest absolute site normal coordinate.

Work for now with an arbitrary planar $y$ in this disk. Then
$
 N_(i j)(x_g)=frac((1-norm(y)^2)d_(i j)^2,2 d_i d_j)
              (1+O(n^60 delta)) >= c n^(-60) . quad (8)
$
Indeed both site gaps at $x_g$ are $O(delta)$ and the center
gap is $norm(y)^2-1+O(delta)$. The estimate is uniform over
either contact of every group and all edges. The numerator
products over any matching are comparable across groups.

#pagebreak()
= A scaled equation in the contact charts

Let $z=t/sqrt(delta)$ and let $d_(i)(p)$ be the affine coordinates
in the first three sites of the group. These coordinates are
bounded by $P$ throughout the bounded planar region. Write
$r_l=sigma_l sqrt(delta) S_l$ for exterior labels, choosing
$S_(l)(0)=sqrt(D_l)$. By the exact planar identities of #pa,
$
 S_l^2=D_l+z^2 sum_(i<=3) d_(i)(p_l) w_i^2, \
 frac(q_i,w_i^3)= C_i - z^3 sum_l
                      frac(sigma_l q_l d_(i)(p_l),S_l^3), \
 cal(R)=-delta z^2 W, quad W=1+sum_(i<=3) C_i w_i^2 .
                                                         quad (9)
$
The middle row concerns $i<=3$. In particular $w_i=w_i^0+O(z^3)$.
In this coordinate the analytic factors of the angular numerators
have coefficients through order four bounded by $P$ after division
by their nonzero values at zero. To see this, note that for every
planar point $p$
$
 Q_(p)(x(z))=Q_(p)(x_g)+delta z^2 sum_(i<=3) d_(i)(p) w_i^2 .
$
Use the raw numerator in (8) before dividing by $2d_i d_j$.

All coefficients through order seven of $w_i,S_l,W$ are bounded
by $P$ uniformly in the signs and words. Indeed (9) determines
them successively by power series at nonzero initial $w_i,S_l$,
with these initial values and their reciprocals bounded by $P$.
No division by $H$ or by a signed sum is involved.

#pagebreak()
= The exceptional radial order

At the real word, (9) gives
$
 W=z^3(A_1+A_2 z^2+A_3 z^3+A_4 z^4+O(z^5)), \
 a_l=frac(2 q_l L_l,3 D_l^(3/2)), quad b_l=L_l/D_l, \
 A_1=sum_l a_l sigma_l, quad
 A_2=-frac(3,2) sum_l a_l b_l sigma_l, \
 A_4=frac(15,8) sum_l a_l b_l^2 sigma_l . quad (10)
$
Here $A_3$ is quadratic in the signs with coefficients bounded
by $P$. Indeed raise the middle row of (9) to the power $-2/3$
near the chosen values. The linear contribution uses
$sum_(i<=3) d_(i)(p_l) (w_i^0)^2=L_l$ and the expansion of
$S_l^(-3)$, where $S_l^2=D_l+z^2 L_l+O(z^5)$.
The quadratic contribution starts at order six and has no
seventh term. Higher powers start at order nine.

With $tau_l=sigma_l sigma_*$ we obtain
$
 A_1=frac(a_* sigma_*,R(tau)), quad
 abs(A_1)>=a_* eta, quad a_*>0 .
$
In particular the zero of $cal(R)$ at the origin has order five
for *every* sign choice. At other words the order is two.
The corresponding logarithmic derivative at the real word is
$
 G= 5+2 frac(A_2,A_1) z^2+3 frac(A_3,A_1) z^3
       + (4 frac(A_4,A_1)-2 frac(A_2^2,A_1^2)) z^4+O(z^5).
                                                         quad (11)
$
This is where a double inverse of a signed sum enters the
grouped calculation.

#pagebreak()
= Laurent coefficients for one matching

Fix a matching $M$ on $V$. Set $m=abs(V inter I)$,
$d=abs(V)$ and $chi=product_(l in V without I) sigma_l$.
Removing the radial poles, write
$
 F_M = delta^(-d/2) z^(-m) chi alpha_g P_(g)(z), \
 alpha_g=frac(product_(e in M) N_(e)(x_g),
  (product_(i in V inter I) w_i^0)(product_(l in V without I)sqrt(D_l))).
$
Here $P_(g)(0)=1$, and $P_g$ is a product of the regular factors
divided by their origin values. The coefficients through order
four have polynomial bounds by (9). The linear coefficient is
zero. Degrees two and four are independent of the signs and
degree three is linear in them. These assertions follow from
the occurrences of $z^2$ and $z^3 sigma_l$ in (9).

Assume $d>=n-k/4$. In (3), take the limit at our planar data
on a contour enclosing only the origin in each word.
The contribution per word, divided by
$2^(n-4) delta^(-d/2) alpha_g$, is
$
                   av_sigma chi [z^m](P_g G). quad (12)
$
Every word except the real one contributes zero. Indeed $G$ then
has constant two, through fourth order only a possible additional
cubic term linear in the signs, by (9) and $H!=0$. The exterior
character $chi$ has degree $d-m>1$.

At the real word write $J_g=[z^2] P_g$. By (11), (12) is the
average against $chi$ of
$
 cases(
  4 A_4/A_1-2 A_2^2/A_1^2+2 J_g A_2/A_1 quad & "if " m=4,
  3 A_3/A_1 & "if " m=3,
  2 A_2/A_1 & "if " m=2,
  0 & "otherwise").
$

#pagebreak()
= The leading coefficient is negative

Pass to the $N$ independent signs $tau$ and the remaining sign
$sigma_*$. The character $chi$ is $sigma_*^(d-m)$ times the
character of $S=V inter J$ on $tau$. Since $d$ is even, the
extra sign cancels in each expression on page fifteen. Indeed
$A_1,A_2,A_4$ contain one factor of $sigma_*$ and $A_3$ has
even degree. Thus the averages use Walsh coefficients at $S$,
where $abs(J without S)<=k/4$.

The terms with just one inverse $A_1$ are bounded in absolute
value after averaging by
$
                        P 2^(-N)/eta . quad (13)
$
Each is a polynomial in the $tau$ of degree at most two times
$R(tau)$, with coefficient sum of moduli bounded by $P$.
Use (7), since each monomial changes at most two indices.
Here $a_*$ and its reciprocal are bounded by $P$ independently
of $eta$.

Now $a_l b_l>=0$ for every exterior label, so
$
       (A_2/A_1)^2 =
       frac(9,4) (b_* + sum_J (a_l b_l/a_*) tau_l)^2 R(tau)^2 .
$
The polynomial factor has nonnegative coefficients and constant
at least $9 b_*^2/4$. By (7) the contribution of the negative
double inverse for $m=4$ is at most
$
                        -frac(2^(-N),P eta^2). quad (14)
$
Also $alpha_g>0$ here. All four internal labels occur and
$product_(i<=4) w_i^0>0$ by the signs of $C$. When fewer occur
we will control $abs(alpha_g)$ by comparison with a group
all of whose labels are present.

#pagebreak()
= Comparing the products after deletions

Let $r_h$ count labels omitted from group $h$, including its
control, and let $f$ count omitted additional labels.
Write
$
       p(z)=product_(h=1)^k (z-t_h)^(r_h), quad
       M_p=max_h abs(p(t_h)).
$
The degree is at most $k/4$, so $M_p>0$. Choose $g_0$ attaining
this maximum. It has $r_(g_0)=0$ and $m=4$.

For a group $g$ let $Y_g=product_(l "exterior") sqrt(D_l)$.
By (5), with $U(z)=product_(h)(z-t_h)$,
$
  Y_g asymp sqrt(mu_g) 8^(k/2) r^(5(k-1)) abs(U'(t_g))^5 .
$
All products of relative errors are bounded by fixed constants,
since there are only $O(n)$ factors. Ratios $Y_g/Y_(g_0)$
and their inverses are bounded by $P$. Indeed $U$ is a scalar
multiple of the degree $k$ Chebyshev polynomial, with derivative
of modulus $k/sqrt(1-t_g^2)$ at a root, before making it monic.
This follows by differentiating $cos(k theta)$ at the specified
nodes. The polynomial in $cos theta$ follows by the cosine
recursion.

The product of *missing* exterior factors at $g$ is comparable
to
$
  mu_g^(j_g/2) 8^(f/2) r^(deg p-r_g)
       frac(abs(p^((r_g))(t_g)),r_g !) ,
$
where $j_g$ indicates omission of the own control.
Indeed the factors from other groups give the product
of the node differences after removing $(z-t_g)^(r_g)$.
At $g_0$ this display is $8^(f/2) r^(deg p) M_p$.

#pagebreak()
= A derivative bound from the node samples

For completeness, write
$
 p(cos theta)=sum_(a=0)^(k-1) c_a cos(a theta).
$
On the nodes $theta_h=frac((2h-1) pi,2k)$ these cosines are
orthogonal for the uniform average, with squared norms one
for $a=0$ and $1/2$ otherwise. Indeed the average of
$cos(j theta_h)$ vanishes for $1<=j<2k$, by summing a
geometric progression and taking real parts. Thus
$abs(c_a)<=2 M_p$. Differentiating up to order five in $theta$
costs at most a polynomial times $M_p$. At the nodes,
$sin theta_h>=c/k$, so applying $-(sin theta)^(-1)partial_theta$
up to five times gives
$
           abs(p^((j))(t_g))<=P M_p quad (0<=j<=5).
$
All powers lost in this estimate are independent of the number
of deletions. There are at most five omitted labels in a group.

Combine this with page seventeen. In the formula for $alpha_g$,
divide the product of missing exterior factors by $Y_g$.
Internal factors have absolute values bounded above and below.
By (8) the matching numerator products are comparable, so
$
                      abs(alpha_g)<=P alpha_(g_0). quad (15)
$
This explains the use of the nodes. Comparing a separate pair
of distances for each deleted label would have given a power
depending on the number of deletions.

#pagebreak()
= From the largest matchings to the test

Choose $B$ large enough that (14) for $g_0$ dominates (13)
summed over *all* groups with (15). Other double inverses have
the favorable sign. Both contacts of a group give the same
real parts. For each matching with $d>=n-k/4$ the sum over all
limiting contours is therefore negative and at most
$
                    -delta^(-d/2) n^(-C n). quad (16)
$
Here $2^(n-4)2^(-N)=2$, and $alpha_(g_0)>=n^(-C n)$ follows
directly from (5), (8) and page fifteen. Constants $C$ on
this page may depend on $B$ but are independent of $D$.

For *any* matching the sum is bounded in modulus by
$delta^(-d/2) n^(C n)$. Indeed the coefficients before averaging
have polynomial bounds after the factors $alpha_g$ are removed,
since $1/abs(A_1)<=P/eta$ at the exceptional word. Use also the
crude bound $abs(alpha_g)<=n^(C n)$ and count the words.

Now a tested list $T$ of size at least $n-k/8$ has a largest
even subset size $d_*>=n-k/8-1$. Keep just one such subset in
(2). Its average satisfies (16) with $d=d_*$. All other terms
of sizes at least $n-k/4$ have the same sign. Smaller terms lose
a factor at least $delta^(-(k/8-1)/2)$ relative to the leading
scale. Choose $D$ sufficiently large that this absorbs the
$n^(C n)$ bounds, the number of subsets, and the normalization
of (2). Thus, simultaneously on all such lists, the real parts
of the summed limiting contours for $B_y^T$ are at most
$
                   -delta^(-d_(*)/2) n^(-C' n) <= -2 n^n .
$
We may increase $D$ further for the stability margin below.

#pagebreak()
= Stability needs a relative estimate

A bound on individual integrands by $n^(C n)$ alone would
require excessive precision for the preceding cancellations.
Here is a polynomial comparison on the high matching terms.
From now on the exponents in $P$ may also depend on $B,D$.

Take $abs(z)=rho=n^(-J_0)$ with sufficiently large fixed $J_0$.
In all charts at the planar data the enclosed radial zeros
are exactly the zeros at zero, of orders five and two as stated.
Indeed on $abs(z)<=2rho$ the factor $W/z^3$ at the exceptional
word stays within $abs(A_1)/2$ of $A_1$, and at the other words
$W$ stays within $abs(H)/2$ of $H$. This follows from the
polynomial implicit-function bounds on page eighteen of #pa,
(5), (10) and Cauchy's estimate. Thus the denominators of $G$
on the contours have polynomial lower bounds. The contour
integrals vary holomorphically in inverse-power disks of parameter
changes, also moving the real center from its planar projection,
as on page nineteen there.

For the high matchings we must retain cancellation among the
$2^(n-4)$ exterior signs. A direct absolute comparison here would
lose an exponential factor against (14). We next show that the
real parts in (16) actually keep their sign and at least half
their magnitude on a fixed inverse-power neighborhood.

#pagebreak()
= Removing the leading denominator

Fix a chart, a point $abs(z)=rho$, and allow small complex
parameter changes. Peel off $chi$ in (12). Use auxiliary complex
variables $u_l$ in place of the exterior signs *in the force
equation*, with
$
                           abs(u_l)<=n^10 .
$
The remaining analytic factors in $F_M$ use the continued
exterior square roots from that equation, without explicit signs.
On this enlarged polydisk the implicit functions still have
inverse-power radii. Indeed the exterior force coefficients are
multiplied by at most $n^10$. Increase $J_0$ and reduce the
inverse-power variation radius as needed.

At the exceptional word, divide $cal(R)$ by $-delta z^5 a_*$
and subtract the reference linear expression $frac(A_(1)(u),a_*)$.
Call the result $E(u)$. At the reference data $E=O(P rho^2)$
uniformly on this polydisk by (10) and Cauchy's estimate. Hence
we can ensure
$
                       abs(E(u))<=eta/4
$
there, also for all parameter variations by Cauchy's estimate
after fixing the contour. Here $a_*, A_(1)(u)$ always refer to the
planar reference and do not move.

On the genuine sign cube $u=sigma$ the inverse of the divided
denominator is therefore
$
         sum_(p>=0) (-E(sigma))^p
                         sigma_*^(p+1) R(tau)^(p+1). quad (17)
$
The original denominator may vanish elsewhere in the enlarged
polydisk. The holomorphic factors to which we apply estimates
there are $E$ and the numerator functions only. For a word of
order two use instead division by $-delta z^2 H$. Its quotient
is uniformly close to one on the enlarged polydisk, so its
reciprocal is holomorphic and bounded there as well.

#pagebreak()
= Preserving the small Fourier factor

Divide the integrand $F_M G$ by
$delta^(-d/2) alpha_g$ with $alpha_g$ fixed at the reference.
Apart from $chi$, its exceptional-word expansion is (17)
times a function $V(u)$ holomorphic on the enlarged disk with
modulus at most $P$. To see this normalize every analytic
matching factor by its initial nonzero value. Each is within
$1/n$ of one by (5), (8), the polynomial chart bounds and the
choice of small contour and parameter radii. The remaining
$z^(-m)$ with $m<=4$ and the divided logarithmic derivative
numerator are bounded by $P$.

A Walsh coefficient of $V(-E)^p$ on a label set $L$ has modulus
at most
$
                      P (eta/4)^p n^(-10 abs(L))
$
by the odd-part argument on page five. On the other hand for
every integer $p>=0$, the same calculation as (7) gives
$
 0<=hat(R^(p+1))(S)<=C 2^(-N) eta^(-p-1)
                   quad "if " abs(J without S)<=k/3 .
$
Use $u^p/p!$ in the Laplace integral. For arbitrary $S$ drop
the $C 2^(-N)$ factor, by the uniform bound on $R$.

After shifting $chi$ by the character on $L$, averaging first in
$sigma_*$ gives zero or a coefficient of $R^(p+1)$ on the
shifted set in $J$. At most $k/4+abs(L)$ indices are missing.
Sum the Walsh bounds over $L$ using
$(1+n^(-10))^(N+1)<=2$. The tail with $abs(L)>k/12$ is at most
$2^(N+1)n^(-10 k/12)$ before the common factors, so it absorbs
the loss of $2^N$. Finally sum $4^(-p)$ over $p$. The result
for the normalized, sign-averaged integrand is at most
$P 2^(-N)$ in modulus. The order-two words satisfy the same
bound directly by the odd-part argument.

#pagebreak()
= Passing the sign to nearby data

It follows that the sum of the high matching contour integrals,
including all words, signs and groups, has modulus at most
$
                 P delta^(-d/2) abs(alpha_(g_0))
$
in an inverse-power disk of parameters. We used (15) here.
At the reference data, (13) and (14) give a *negative* real
part of magnitude at least
$
                 delta^(-d/2) abs(alpha_(g_0))/P .
$
Thus Cauchy's derivative estimate, applied on lines in arbitrary
directions with maximum coordinate of modulus at most one,
keeps at least half this negative contribution throughout a
smaller inverse-power neighborhood. The neighborhood can be
taken uniform over all matchings, paths of parameter change,
and planar centers on page twelve.

For lower matchings we need only the crude bound of page
nineteen. The same contour estimates give it directly.
Indeed $G$ is bounded by $P$ at all true sign choices and the
regular factors of the matchings have bounded product after
normalization by $alpha_g$. The new loss can thus be taken to
be a single polynomial with exponent depending on $B,D$,
since $rho^(-m)<=rho^(-4)$. After $D$ is fixed this does not
affect the exponential comparison on page nineteen. We get
the bound in (1) on the summed contours. For an actual physical
center use its planar projection at the reference data, as on
page twelve.

This estimate is for *whole* packets. It does not estimate a
selected part of the roots near zero on one radial disk and
does not require a consistent labeling of its roots. The
cancellation in (3) is used at the perturbed data, where
$Delta!=0$.

#pagebreak()
= Realizing the cutoff

At the planar data the only exact quartets are the $k$ groups.
All other fourth gaps, all triangle areas and all separations
are bounded below in modulus by inverse powers. These properties
for the nondesignated gaps persist by the triangle bounds and
the elementary circumcenter formulas. Pages twenty through
twenty-two of #pa therefore apply. For clarity, any lift with
$min_i abs(Q_(i)(x))$ sufficiently small has at least four squared
distances of modulus at most $P$ times that minimum. Three of
these put it near one of their two contacts. The fourth forces
a designated group. Solving the force rows in the first three
columns of the group puts the lift in one of the chart disks.
The group is unique by (5). Here and in this step the powers
are allowed to depend on all previously chosen exponents.

Fix $K$ large enough that the cutoff in (1) implies this
conclusion. Conversely all roots inside those contours satisfy
the cutoff on a still smaller inverse-power parameter box.
Indeed at the planar data throughout the disk, the radial
function has modulus at least $abs(z)^5/P$ by page twenty.
Its change is at most $P$ times the parameter variation,
so at every perturbed zero we may force
$abs(Q_(4)(x))=delta abs(z)^2<=n^(-K)$.
Rouché preserves the exact count per packet,
$
                     (26 dot 2+5) 2^(n-4) .
$
The positions are nonreal by proximity to the contacts.

Choose general rational sites within this box as on the last
page of #pa, avoiding repeated sites, collinear triples,
coplanar quadruples and right angles by polynomial interpolation.
A grid with $O(log n)$ bits per coordinate suffices. Take nearby
positive strengths giving a full simple fiber by #dg, then
normalize by a common factor. This proves (1), including its
quantitative margins with $A$ chosen last.

#pagebreak()
= Appendix · A reversal on the next scale

There are arrays as on page one and fixed exponents
$A>K>K_+>0$ giving (1) and, simultaneously,
$
 sum_(min_i abs(Q_(i)(x))<=n^(-K_+)) re B_y^(T)(x,r) >= n^n .
                                                        quad (18)
$
The larger cutoff still consists entirely of nonreal lifts.
It adds just two radial roots per contact at each of two opposite
exterior sign choices of one word. There are $8k$ added lifts
in all. Thus actual cross-scale cancellation is available in
this example, even after the permitted deletions.

We make one change to the reference construction. Use
$Lambda=L_0=n^26$ in place of $n^14$. The angular offsets in
the quartets are still $c_j n^(-14)$. The bounds on pages
seven to ten change as follows.
- $mu_g=(M_0 Lambda S_g)^(-2/3)$ now satisfies
  $c n^(-64/3)<=mu_g<=C n^(-20)$.
  The rational changes of size $O(delta n^(-100))$ are still
  allowed. All three estimates in (5) remain valid.
- $L$ on the quartet and its control is $1+O(n^(-2))$.
  The negative exterior estimates use the new $L_0$.
  In particular $a_* asymp Lambda S_g$ and $x_min asymp 1/S_g$.
  The same linear system keeps the strengths between fixed
  positive constants and the $k$ additional weights are again
  within relative $O(n^(-6))$ of the minimum.

All comparisons through the first cutoff therefore hold, with
changed polynomial exponents. We will explain the order of
choosing $B,D$ and the perturbations at the end.

#pagebreak()
= Two further roots

Use the scaled radial variable $v=sqrt(Lambda) z$ and put
$gamma_g=frac(a_*,Lambda^(3/2)) asymp S_g / sqrt(Lambda)<=C n^(-7)$.
At the real word the function
$
             V(v)=frac(W(v/sqrt(Lambda)),gamma_g v^3)
$
is holomorphic and bounded by an absolute constant in a disk
of fixed radius. We verify this uniformity below. At
$tau=bold(1)$, that is, all exterior signs equal,
$
        sigma_* V(v)=eta-c_g v^2+O(v^3), quad c_g asymp 1 .
$
Indeed $c_g= -sigma_* A_2/(Lambda a_*)$ by (10).
The products $a_l b_l$ are positive and
$abs(b_l) asymp Lambda$ for $l in J$, while
$0<b_*<=C Lambda$. Use (6).

Consequently on any sufficiently small circle with radius
much larger than $sqrt(eta)$, in the sense of a sufficiently
large constant multiple, $V$ has two zeros inside. Both have
modulus comparable to $sqrt(eta)$, by Rouché and the displayed
expansion. These two zeros are added to those from $v^5=0$ in
the radial equation. For every other $tau$,
$
          abs(V(0)) >= 2x_min >= 2 n^(-7).
$
On a circle of radius $n^(-J_+)$ for sufficiently large fixed
$J_+$ these other words in the sign cube gain no roots.
We will take $B>2 J_++10$. Words with a nonreal cube choice
have the same order two as before.

For the all-equal signs we can evaluate the resulting integral
on the larger circle $abs(v)=c n^(-1/2)$ with small fixed $c$.
There are no intervening zeros by the same expansion.

#pagebreak()
= Uniformity in the rescaled disk

For each exterior label,
$
                 abs(d_(i)(p_l))<=C n^2 abs(L_l) .
$
Use the two rescaled coordinates of page nine at the group.
A displacement through an angle of order $s=s_(g h)$ from
another group costs $O(n^14 s+n^28 s^2)$, including the
negligible radial errors. This is $O(n^2 abs(L_l))$ by the
new slope. At additional sites use $s=1$ and at the own control
the coordinates are bounded.

Solve (9) in the box $max abs(w_i-w_i^0)<=n^(-2)$ around the
real word. Since $sum d_(i)(p_l)(w_i^0)^2=L_l$,
$
        S_l^2/D_l=1+O(abs(v)^2)
$
there, with derivatives in $w$ bounded by $C n^2 abs(v)^2$.
Indeed $abs(L_l)/(Lambda D_l)<=C$. Also (6) gives
$
 sum_l frac(abs(d_(i)(p_l)) q_l,Lambda^(3/2) D_l^(3/2))
                  <=C n^2 gamma_g .
$
Thus on a fixed small $v$-disk the inverse cube root equations
are a contraction of the box into itself, with derivative
$O(n^4 gamma_g)$ and
$w_i-w_i^0=O(n^2 gamma_g abs(v)^3)$.
Expanding their squares as on page fourteen gives
$
 W=frac(2v^3,3 Lambda^(3/2))
          sum_l frac(q_l L_l sigma_l,S_l^3)
               + O(n^4 gamma_g^2 abs(v)^6).
$
This proves the bound on $V$. Every normalized factor in $P_g$
differs from one by $O(abs(v)^2)$ on the same disk, by (8),
(9) and the bound on $w-w^0$. Thus $P_g$ and $G$ are bounded
by absolute constants on the all-equal circle on page twenty-six.
Here use $G=5+v V'/V$ and the lower bound of order $abs(v)^2$.

#pagebreak()
= Removing one word of the sign cube

Set $T_g=S_g log n$ and
let $R_o$ equal $R$ with its value at $tau=bold(1)$ replaced by zero. If $abs(J without S)<=k/3$,
then for $j=1,2$
$
            -hat(R_o^j)(S) asymp 2^(-N) T_g^j . quad (19)
$
Indeed page eleven now gives the integral with $Psi_S-1$ in
place of $Psi_S$. Set $w=exp(-2x_min u)$ as there. For
$w>=n^(-2)$ we have $Psi_S<=exp(-k w/4)$ for large $n$.
In particular $1-Psi_S>=1/2$ throughout an interval from zero
to a fixed small multiple of $T_g$, since $x_min asymp 1/S_g$.
Moreover $eta T_g=o(1)$. At the other end, where $w<n^(-2)$,
$
             abs(Psi_S-1)<=C n exp(-2x_min u)
$
by expansion of the product. Its integral with weight $u^(j-1)$
in this tail is $O(T_g^j/n)$, by integrating the exponential
starting at $u=(log n)/x_min$. The region before the tail has
length comparable to $T_g$. This proves both bounds in (19).

For subsequent perturbation estimates, every integer $j>=1$
also satisfies
$
          abs(hat(R_o^j)(S))<=2^(-N) C n (2x_min)^(-j).
                                                         quad (20)
$
In fact $abs(Psi_S-1)<=C n exp(-2x_min u)$ everywhere.
When $n w>=1$ use $0<=Psi_S<=1$ there. For $n w<=1$ use the
product expansion. Integrate with $u^(j-1)/(j-1)!$.
Without the restriction on $S$ the bound $(2x_min)^(-j)$
follows from the definition of $R_o$.

#pagebreak()
= The favorable double inverse

For a high matching at planar data put $beta_g=Lambda^(m/2) alpha_g$.
Divide $F_M$ by $delta^(-d/2) beta_g$ to get
$v^(-m) chi P_(g)(v/sqrt(Lambda))$.
Order-two words still average to zero.

At the real word replace $G$ by $G-5$ *before* splitting the signs.
The subtracted integral is $5 chi [v^m]P_(g)(v/sqrt(Lambda))$
on either circle by holomorphy.
It averages to zero on the full cube by page fifteen.
Thus at the two all-equal signs we include the negative of
their subtracted terms. These and the original integrals there
cost $O(n^2 2^(-N))$ in the average by Cauchy on
$abs(v)=c n^(-1/2)$, page twenty-seven and $m<=4$.

The table on page fifteen now applies to each remaining sign
choice. Use $R_o$ for $R$ on page sixteen with these rescalings.
- Replace $A_j/A_1$ for $j=2,3,4$ by
  $A_j/(A_1 Lambda^(j/2))$. After removing $R$ and the power of
  $sigma_*$, the polynomial multipliers have bounded coefficient
  sums. For $j=2,4$ use (10) and $abs(b_l)<=C Lambda$.
  For $j=3$ use the absolute sum on page twenty-seven before
  squaring. The resulting coefficient sum is $O(n^4 gamma_g)$.
- Replace $J_g$ by $J_g/Lambda=O(n)$ by the product estimate
  on page twenty-seven.

Thus the one-inverse terms cost $O(n 2^(-N) T_g)$ by (19).
For $m=4$ the double inverse has a *positive* contribution
at least $c 2^(-N) T_g^2$. Indeed the multiplier of $R_o^2$
in the square before the negative sign has nonnegative
coefficients with sum bounded below by a positive constant.
Use $abs(b_l) asymp Lambda$ throughout $J$, (6) and page sixteen.
Apply (19) to each shifted coefficient. All bounds are uniform
over the matching and center.

#pagebreak()
= The cost of a damaged quartet

We make (15) explicit. Put $u=4-m$ so $r_g=u+j_g$ in the
notation of page seventeen. The cosine proof on page eighteen
gives
$
       abs(p^((l))(t_g))<=C k^(2l+1) M_p quad (0<=l<=5).
$
Indeed $l$ applications of $-(sin theta)^(-1)partial_theta$
multiply the term with $i$ derivatives in $theta$ by at most
$C k^(2l-i)$ at the nodes. This follows by induction since each
additional derivative of a reciprocal sine costs at most one
more inverse power of the sine. The $i$ derivatives of the
trigonometric polynomial cost $C k^(i+1) M_p$.

The factor $Y_(g_0)/Y_g$ costs at most $C n^(5+2/3)$.
The derivative of the monic Chebyshev polynomial contributes
the power five and the ratio of square roots of the $mu_g$
contributes at most $n^(2/3)$ times a constant.
Combine the last two pages of the product comparison with
$r=n^(-3)$, $sqrt(mu_g)<=C n^(-10)$ and
$Lambda^(-u/2)=n^(-13u)$. This yields
$
 frac(abs(beta_g),beta_(g_0))
    <= C n^(5+2/3+1+5r_g-10j_g-13u)
     = C n^(20/3-8u-5j_g).
$
If $m<4$ this is $O(n^(-4/3))$. Consequently the sum over all
such groups costs at most
$
 C n n^(-4/3) (n^2+n max_g T_g)
                   =o(T_(g_0)^2)
$
in units of $delta^(-d/2) beta_(g_0) 2^(-N)$ before restoring
the number of sign tuples. We used
$c n^4 log n<=T_g<=C n^6 log n$. All $m=4$ groups contribute
positively since $T_g^2$ dominates $n^2+n T_g$, including
the subtracted terms. Thus (16) holds on the larger contours
with the opposite sign and a possibly changed $C$.

#pagebreak()
= Stability at the second cutoff

Estimate the full $G$ here, without subtraction, for all signs.
For all-equal signs take $abs(v)=n^(-J_+)$ with $B>2 J_++10$.
The denominator has
a polynomial lower bound there by the expansion on page
twenty-six. These sign choices have probability $2^(-N)$,
so stability on inverse-power parameter disks follows from
the ordinary absolute estimates on page twenty-one.

For the remaining choices, use (17) in $v$ coordinates.
Explicitly, divide $cal(R)$ by
$-delta gamma_g v^5/Lambda$, then subtract $frac(A_(1)(u),a_*)$ as
before. The remainder can be made at most $x_min/2$ throughout
the enlarged sign polydisk. At planar data the estimate there
is $P abs(v)^2$ by (9), (10) and the polynomial analytic bounds.
Choose $J_+$ large, then restrict parameter perturbations.
Use (20) instead of (7) in the convolution proof on page
twenty-two, since the excluded point on the sign cube
now gives zero in this part. This costs at most an extra
polynomial, with geometric ratio $1/4$. Thus the sign-averaged
integrals divided by $delta^(-d/2) beta_g$ still have upper
bound $P 2^(-N)$ in modulus throughout a parameter disk of
inverse-power radius. The order-two words are unchanged and
include all signs.

By the explicit product comparison the high matching conclusion
persists under sufficiently small inverse-power perturbations.
The crude estimates for lower matchings and the summation on
page nineteen work with the new scale as well. In the crude
estimates one may absorb all powers of $Lambda$ into $n^(C n)$.
No bound by $eta^(-1)$ is needed for the second cutoff.

#pagebreak()
= Choosing both scales on one array

Here is the order of choices, to make the inverse-power
statements precise.
+ Fix the reference geometry conventions and $M_0$.
  Choose $D$ large enough for the two comparisons on page
  nineteen. The constants in exponents of $n^(C n)$ can
  be taken independent of $B$. Indeed on the inner contours
  the only extra factor needed in the crude planar coefficient
  estimate is at most $eta^(-2)$, incurred once per term.
  This is a single polynomial factor for any subsequently
  fixed $B$. The bounds before multiplying by $eta^(-2)$
  use only (9) and polynomially bounded coefficients independent
  of $B,D$.
+ Fix the rational planar geometry within the stated tolerance.
  Choose $J_+$ as on page thirty-one, using the polynomial chart
  bounds independently of $B$. Choose $K_+$ sufficiently large
  to put every lift below its cutoff inside these larger charts,
  by the exhaustion argument on page twenty-four.
+ Now choose $B$ sufficiently large for the first cutoff, with
  $B>2 J_++10$, and so that
  $C delta eta / Lambda < n^(-K_+)/2$ for the bound on the
  two added roots. All roots inside the larger contours thus
  pass that cutoff on the planar limit, counting zeros at zero.
  This persists on a sufficiently small inverse-power
  perturbation. Indeed beyond a sufficiently large multiple
  of $sqrt(eta)$ the all-equal radial function has modulus at
  least $abs(v)^7/P$ up to the larger contour by page twenty-six.
  The other words have the analogous lower bounds with orders
  five or two.
+ Choose the smaller contour and $K>K_+$ as on pages twenty
  through twenty-four. Perform the final rational perturbation
  and generic strength choice in the common allowed neighborhood.

This proves (18) and (1) on the same arrays. Neither inequality
controls the complete nonreal trace. The second cutoff displays
a concrete instance of the cancellation lost by stopping at
the first.
