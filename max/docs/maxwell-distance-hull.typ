#set document(title: "Separating physical equilibria by logarithms of distance")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let lg = link("maxwell-logarithmic-contacts.typ")[contact estimates]
#let surf = link("maxwell-contact-surface.typ")[interpolation theorem]
#let qc = link("maxwell-quartic-crossings.typ")[quartic crossings]
#let circ = link("maxwell-circles.typ")[circle theorem]
#let slots = link(pm+"Projective/Total.lean")[ordered count]
#let olive = link("https://arxiv.org/pdf/2609.00336#page=2")[Oliveira, Theorem 2]
#let av = math.op("Avg")
#let osc = math.op("osc")
#let dist = math.op("dist")
#let re = math.op("Re")
#let hull = math.op("conv")
#let ii = math.upright("i")

= Separating roots by logarithms of distance

Place nonzero signed charges $q_i$ at distinct sites
$p_i$ in $RR^3$. The physical roots are the off-site zeros of
$
             F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3) .
$
We bound the count by separating roots from a set of
vectors of logarithms. The vectors use complex positions
where at least four squared distances are small at once.
The separation concerns a convex hull and can use *different*
separating functionals at different roots. Neither contact
angles nor leading coefficients in the radial equation are
needed. Even five or more sites on one circle are allowed.

Here is one consequence on the parabola. Use $n>=5$ sites
$(t_i,t_i^2,0)$ with $t_i in [-1,1]$. For fixed $A>=1$ assume
$
     abs(t_i-t_j)>=n^(-A) quad (i!=j), quad
                    n^(-A)<=abs(q_i)<=1 .                    quad (1)
$
Let $h$ be the largest gap in the ordered list of
$arccos t_i$ including the endpoints $0,pi$.

*Theorem 1.* For $C_A h log n <= delta <= 1$ the number
of physical roots $x=(X,Y,Z)$ with
$
                  abs(X)>=delta (1+norm(x)^2)
$
is at most $n^(C_A/delta)$, for a constant $C_A$.
These roots are isolated even as complex lifts. The count
includes multiplicities there, and includes $Z=0$.

For instance if $h=O(1/n)$ there is a polynomial count
at fixed $delta>0$ and a subexponential count at
$delta=(log n)^3/n$. We also prove a quadratic bound
*on* $X=0$ for isolated roots without (1). The intervening
nonzero strip, including the region close to infinity
in this normalization, remains open. These are paper proofs.

#pagebreak()
= The set to separate

Take $n>=5$, $H>=log(n+2)$, $norm(p_i)<=2$ and
$
 e^(-H)<=abs(q_i)<=1.
$
Assume all pair distances and all double triangle areas
are at least $e^(-H)$. Complexify positions, using the
bilinear dot product and the Hermitian norm. Put
$
 Q_i (x)=(x-p_i) dot (x-p_i), quad S=norm((1,x,x dot x)), \
 g_i=Q_i/S, quad d=min_i abs(g_i), quad
                   l(x)=(log abs(g_i))_i .
$
Use $l$ only for $d>0$. With absolute constants
$B_0$ sufficiently large and $B$ sufficiently large
depending on $B_0$ set
$
             tau=e^(-B H), quad P_0=e^(B_0 H).
$
The outer region $E$ has $d>=tau/2$. The set $C subset E$
consists of *all complex positions* with
$
        tau/2<=d<=2 tau, quad
        abs(g_i)<=P_0 d " at four or more labels" .           quad (2)
$
These sets require no tests involving the field equations.

Take a cyclic ordering of the sites for which every
$ {i:abs(Q_i (x))<=v} $ has at most $kappa>=1$ crossings,
simultaneously for complex $x$ and $v>=0$. Each edge with
exactly one endpoint in the set counts once. The #ann
gives $kappa=O(n^(2/3))$ in general and one can use bounded
$kappa$ on a bounded number of rational curves of bounded
degree, by sorting in their parameters.

A functional $w in RR^n$ has $sum w_i=0$. Thus
$
     f_w (x)=w dot l(x)=sum_i w_i log abs(Q_i (x))
$
is harmonic along holomorphic disks avoiding all distance
zeros. No branch of the complex logarithm need be chosen.

#pagebreak()
= A count from a convex hull

For $C!=nothing$ put
$
 T(x)=sup_(w: osc_E f_w <=1)
             ( f_w (x) - sup_C f_w ) ,                       quad (3)
$
where the supremum uses the zero-sum functionals of
page two. The oscillation is the supremum minus the
infimum. Put $T=1$ if $C$ is empty. On $E$ we have
$0<=T<=1$, and for nonempty $C$ it vanishes on $C$.

*Theorem 2.* All physical roots are in $E$. For
$0<eta<=1$ the number of isolated physical roots with
$T(x)>=eta$ is at most
$
                         exp(O(kappa H/eta)) .                quad (4)
$
If the sites are not all on one circle, all physical
roots meeting this test are complex isolated on the
positive lift, and (4) counts their complex local
multiplicities too.

For a version without oscillations use
$
 L=overline(hull(l(C))) + RR bold(1), quad
                       rho(x)=dist_infinity (l(x),L) .
$
Here $bold(1)$ has all entries one. When $C!=nothing$
the set $L$ is closed since $l(C)$ is bounded. By convex
separation $rho$ is the supremum in (3) with
$sum abs(w_i)<=1$ in place of the oscillation constraint.
Indeed separate the open ball of radius $rho$ from $L$
if $rho>0$ and normalize the separating functional. It
kills the common translation direction. The reverse
inequality follows from the dual norm.

On $E$ each logarithm is in $[-O(H),O(1)]$. We obtain
$T>=rho/(C_1 H)$ with an absolute constant $C_1$.
In particular outside distance $r>0$ from this hull
the count is at most $exp(O(kappa H^2/r))$ for
$0<r<=C_1 H$. Keeping the actual oscillations will give
a stronger result for the parabola.

#pagebreak()
= Which positions can approach the boundary?

Let the strengths vary through complex values with
$
        1/(2n)<=abs(b_i/q_i)<=2n
$
and use all lifts
$
         r_i^2=Q_i != 0, quad sum_i frac(b_i (x-p_i),r_i^3)=0 .
                                                                    quad (5)
$
On lifts with $d<=2 tau$ at least four entries satisfy
$abs(g_i)<=P_0 d$. Physical roots have $d>2 tau$.
We recall the proof of the first part of the #lg, which
uses no five-site assumption.

Write $(a,y,v)=(1,x,x dot x)/S$, so $y dot y=a v$.
Put $V=(a,y)$ and $W_i=(1,p_i)$. The sum of $W_i$
with coefficients $b_i/(sqrt(a) r_i)^3$ is a multiple
of $V$. For each set of at most three sufficiently
small distance moduli, the corresponding $W_i$ together
with $V$ have least singular value at least $e^(-O(H))$.

Indeed if $a$ is sufficiently small, even one such
modulus gives $norm(y)>=c>0$ by the formula for $g_i$.
For two, $y$ is nearly orthogonal to the real difference
of the sites, by subtraction. Subtract $a W_i$ from
$V$ and $W_i$ from $W_j$ to see the independence with
the stated bound. For three, two such subtractions
and the area margin make $y$ close to the complex span
of a real unit normal, contradicting $abs(y dot y)<=a$.
In both estimates the errors are at most
$e^(O(H))(a+max abs(g_i))$ on the chosen labels.

Otherwise $a>=e^(-O(H))$. Eliminate $V$ to obtain
the vectors $x-p_i$. For two or three vectors use
the bilinear Gram matrix with entries
$(Q_i+Q_j-norm(p_i-p_j)^2)/2$. With all $Q_i$ zero
its determinant is bounded away from zero by $e^(-O(H))$
by separation. All entries are at most $e^(O(H))$.

#pagebreak()
= Comparing the lifts to the collar

For just one vector, (5) excludes a ball of radius
$e^(-O(H))$ about the site, since the magnitude of
its own term is at least $abs(b_i)/norm(x-p_i)^2$
and the remaining terms there are bounded by $e^(O(H))$.
All the small thresholds in the preceding argument can
be chosen as fixed $e^(-C H)$, first for $a$, then for
the distance moduli.

If fewer than four moduli are under the distance
threshold, apply the singular value estimate to the
ones that are. At $d<=2 tau$ one coefficient has
modulus at least $e^(-O(H)) d^(-3/2)$, contradicting the
upper bound $e^(O(H))$ on the sum from the remaining
labels. Otherwise apply the estimate to the smallest
three. The upper bound becomes $e^(O(H))$ times
the fourth modulus to power $-3/2$. This proves the
claim for $B_0$ large enough and then $B$ large enough.
At real positions even two such small moduli are
impossible by separation and the lower bound on $a$
in the presence of three. This proves the physical claim.

The supremum (3) is continuous on $E$. In fact the space
of zero-sum functionals is finite-dimensional. Its
oscillation seminorm has a kernel of functionals constant
on $l(E)$, which make no difference in (3). On a fixed
complement the unit ball is compact. Thus at any given
point a single functional attains (3), and (3) has
local harmonic supports from below along holomorphic disks
in the interior of $E$.

Write $i -> j$ for the edges of our cycle and set
$
                     Y=product_(i -> j) frac(1+r_i/r_j,2) .
$
At every positive lift $abs(Y)>=1$ by the arithmetic
and geometric means. On the entire outer region,
$log abs(Y)<=C_2 kappa H$ by integrating the crossing
bound on thresholds of $log abs(Q_i)$.

#pagebreak()
= A subharmonic test with a zero collar

For an absolute $K$ sufficiently large use on $d>=tau$
$
 U=(log abs(Y)+K kappa H (T-eta/2)/eta)_+ ,                 quad (6)
$
with value zero at zeros of $Y$. On $d<tau$ put $U=0$.
On every lift of (5) throughout $tau/2<=d<=2 tau$
this gives zero, since by page five these positions
belong to $C$. If $C$ is empty the collar contains no
lifts. Along local holomorphic branches $U$ is continuous
and subharmonic by the harmonic supports and the zero
collar. Every positive lift counted in (4) has $U>=2$.

On $d>=tau$ average over all independent signs of the
radicals. Their edge signs are uniform subject to one
product constraint. Hence
$
    av_sigma abs(Y(sigma r))^2
      <=2^(1-n) product_(i -> j) max(1,abs(Q_i/Q_j))
      <=2^(1-n) exp(O(kappa H)) .                            quad (7)
$
For the first inequality remove the constraint at a cost
of two and use $(1+abs(Q_i/Q_j))/4$ for each edge mean.
For the second note again that
$
   sum_(i -> j) abs(log abs(Q_i)-log abs(Q_j))<=O(kappa H)
$
by threshold integration. The same inequality proves
the bound at the end of page five.
Since $T<=1$ on $E$, (6) is at most
$exp(O(kappa H/eta)) abs(Y)^2$ there.

The contact correction here is local to one collar.
The test is identically zero at smaller scales. Condition (3) uses positions alone. In particular a contact
may be exactly resonant and its radial equation can even
vanish identically at the original strengths.

#pagebreak()
= Passing to one signing

For generic complex strengths all lifts are simple and
number at most $2^n n^(O(1))$. Indeed for affinely spanning
sites the three rows of (5) are independent on strengths.
If the sites lie in a plane, use the same argument off the
complexified plane. In the plane the two tangential rows
are independent. Their generic solutions there are simple
in the plane and avoid $sum b_i/r_i^3=0$, since adjoining
that third independent equation cuts the two-dimensional
base to an incidence of dimension at most $n-1$ in total.
The normal derivative is $sum b_i/r_i^3$ and the mixed
derivatives vanish there.

In each case simplicity follows by regular values of
the incidence projection, and constructibility gives
a nonempty Zariski open set with constant finite count.
The degree bound follows as on page three of the #ann
using the inverse radicals. Intersect this open set over
all sign changes. Let $b^0$ be good arbitrarily near $q$.
On $1/n<=abs(b_i/b_i^0)<=n$ all the preceding estimates
hold. On good inputs sum $U$ over the simple solutions.
The sum is nonnegative and separately subharmonic by
local continuation.

Changing signs of strengths and radicals together
permutes the lifts. Thus the mean of this sum over all
strength signs is at most $exp(O(kappa H/eta))$ by (7).
Remove these sign averages one at a time. The one-variable
#link(pm+"Annulus/Pair.lean")[pair comparison] of the
#ann on each normalized annulus costs at most
$1+4/(n+1)$. Indeed every coordinate line through a good
point has at most finitely many exceptional values, and
the same holds for each partial sign average. The whole
cost is at most $e^4$. We obtain the desired bound at
$b^0$.

We still have to check that the roots to be counted
survive in sufficient number at nearby good inputs.

#pagebreak()
= Isolation from the same collar

Suppose a selected physical lift lies on an algebraic
curve of solutions at $q$. Take an irreducible such curve
and the compact normalization of its projective closure.
The meromorphic functions $x,r$ recover the original
curve away from finitely many points. Near the selected
point we are in $d>2 tau$ with $U>=2$. If some ratio
$Q_i/Q_j$ is nonconstant it has a zero or pole on the
compact curve. Approaching this point through ordinary
lifts gives $d->0$ since all $abs(g_i)$ are bounded.

At fixed $q$ the function $U$ on the curve is bounded
above by (6) and the cycle estimate. It is subharmonic
by the same local formula, even at branches where the
lift is multiple as a solution at fixed strengths. Thus
it extends subharmonically over the finitely many missing
points. It is constant by compactness. This contradicts
the zero collar if any ratio varies.

If all ratios are constant then the radicals are
proportional to their original values with a common
scale on the curve. Subtracting the forces at two
different positions gives $sum_i q_i/r_i^3=0$ at the
selected lift, since rescaling the radicals only
multiplies the whole force by a scalar. There must be
different positions as the radical choices are finite.

Moreover the rows $(norm(p_i)^2,-2p_i,1)$ give linear
forms on $(1,x,x dot x)$ with all ratios fixed. These
rows have rank at least four unless the sites all lie on
one circle. Indeed rank three would require coplanarity
and that the squared norm be affine on the sites, giving
a circle by completing the square. At rank at least four
the projective position is constrained to a point or
a real projective line on which to impose $h b=y dot y$
in coordinates $[h:y:b]$. No real projective line
is contained in this quadric, by its real signature
$(1,4)$. Hence only finitely many positions are possible.

#pagebreak()
= Transferring the count

For the remaining case of sites on one circle, the
#circ bounds the isolated physical roots with
$sum_i q_i/r_i^3=0$ by $n$ after a similarity. Thus we
can discard them at that cost when counting isolated roots.

All other selected roots are isolated in the complex
system. Indeed a positive-dimensional algebraic locus
through a point contains an irreducible algebraic curve
through it, by local dimension and successive hyperplane
sections. Use conservation of number in disjoint small
neighborhoods of any finite selection of isolated
lifts. The equations are holomorphic with the radicals
as local functions of $x$. The nearby simple lifts at
$b^0$ account for the full local multiplicities and
contribute at least one each by continuity of $U$.
Page seven now proves Theorem 2.

*Comparison with earlier cuts.* In the #surf, many
polynomial sections are required to vanish exactly at
selected contact centers. The present criterion only
asks for a gap on one band of distance moduli. A common
rescaling has no effect on the gap. If a collar position
has the same distance ratios as a target, this criterion
cannot detect that target. A contact criterion from the
#qc instead uses relations among the labels and their
phases at selected contacts.

Here we asked for separation from the entire set (2).
One could use the smaller set of positions actually
reached by (5) in the collar with the same allowed range
of strengths. For the example on page one the larger
set will suffice. The useful functional is obtained
from the *cubic coefficient* of the quartic at a contact
by harmonic extension from an interval. This avoids
testing any one quartet separately.

#pagebreak()
= A first logarithmic moment

For any nonzero complex polynomial $Q$ of degree at most
four define
$
       I(Q)=frac(1,pi) integral_0^pi cos theta
                    log abs(Q(cos theta)) dif theta .
$
This ignores scaling. Let $z$ be a root and choose $w$
with $2z=w+1/w$ and $abs(w)<=1$. The contribution of
the factor $T-z$ to $I$ is $-re w$. Indeed
$
  cos theta - z = -frac(1,2w)
      (1-w e^(ii theta))(1-w e^(-ii theta)) .
$
For $abs(w)<1$ expand the logarithms. Only the first
cosine coefficient contributes. On the unit circle use
radial limits. For $1/2<=r<1$ we have
$abs(1-r e^(ii t))>=sqrt(r) abs(1-e^(ii t))$, giving
an integrable majorant for the absolute logarithm.
For $z in [-1,1]$ either choice gives $-z$.

Thus $abs(I(Q))<=4$, and at a monic quartic with its four
roots in $[-1,1]$ this moment is exactly its cubic
coefficient. It can differ substantially from that
coefficient at a polynomial positive on the real axis.

In fact take
$
       Q(T)=(T-X)^2+(T^2-Y)^2+Z^2
$
for a real position. With $D=X^2+Y^2+Z^2$ we have
$
                  abs(I(Q))>=c abs(X)/(1+D)                 quad (8)
$
for an absolute $c>0$. Pair $t=cos theta$ on $(0,pi/2)$
with $-t$. For positive $X$,
$Q(-t)-Q(t)=4t X$ and $Q(-t)<=C(1+D)$. Hence the
difference of logarithms has the indicated fixed sign
and modulus at least $4t X/(C(1+D))$ almost everywhere.
Integrate against $t$. Negative $X$ follows by reflection.

#pagebreak()
= Discretizing at the actual sites

Choose the spatial field of page one. The double area of
a triangle is the product of its three parameter gaps
in absolute value, by the Vandermonde determinant.
We can take $H=C_A' log n$ for a fixed sufficiently large
$C_A'$, increasing it when needed. In parameter order
$kappa=O(1)$ since $abs(Q(t))^2$ is a polynomial of
degree eight in real $t$.

Divide $[0,pi]$ into cells assigned to the nearest
$arccos t_i$. Use
$
              w_i=frac(1,pi) integral_("cell "i)
                                  cos theta dif theta .
$
These weights sum to zero. For every complex position
$x=(X,Y,Z)$ in $E$ we claim that
$
       abs(f_w (x)-I(Q))<=C_A'' h log n .                     quad (9)
$
Here $D=X^2+Y^2+Z^2$ and
$Q(T)=T^4+(1-2Y)T^2-2X T+D$ still use bilinear squares.

Indeed $Q/S$ has uniformly bounded coefficients and at
least one of modulus bounded below by an absolute
constant. The upper bound follows from the definition
of $S$. Conversely, if all coefficients are bounded by
$u$, then $1,abs(X),abs(Y),abs(D)<=O(u S)$, and
$abs(Z)^2<=abs(D)+abs(X)^2+abs(Y)^2$ gives
$abs(Z)<=O(u S)$ as well. Thus $u$ cannot be too small.

For $0<r<=1$ the angular measure of
$ {theta:abs(Q(cos theta))/S<=r} $ is at most $C r^(1/8)$.
Indeed if it has measure $l>0$, choose five angles in
it separated by $c l$, deleting intervals successively.
Their cosines are separated by $c' l^2$, by the cosine
difference formula. Interpolation bounds every coefficient
of $Q/S$ by $O(r l^(-8))$, proving the claim.

#pagebreak()
= How small the moment is on the collar

Replace $log abs(Q(cos theta)/S)$ by its maximum with
$log(tau/2)$. The logarithms at our samples are unchanged.
The change in the integral is $O(tau^(1/8))$ by integration
of the sublevel estimate. The clipped logarithm has
variation $O_A (log n)$ because the degree-eight squared
modulus has a bounded number of monotonicity intervals.
On each cell the quadrature error is bounded by its length
times its variation divided by $pi$. Each length is at
most $2h$, and $h>=pi/(n+1)$. This proves (9) with
$B$ large enough.

On $C$ fix four labels $J$ from (2). With
$Q_J=product_(i in J)(T-t_i)$, interpolate the cubic
$Q-Q_J$ at these four nodes to get
$
        norm(Q-Q_J)_infinity<=C n^(3A) P_0 tau S
$
in coefficient norm. The preceding coefficient lower
bound absorbs the term involving $S$ since $Q_J$ has
bounded coefficients. Thus $S=O(1)$ and we can ensure
$norm(Q-Q_J)_infinity<=n^(-40)$ by fixing $B$ large.
In particular the cubic coefficient $-sum_(i in J)t_i$
of $Q_J$ is at most $n^(-40)$ in absolute value.

To compare $I(Q)$ and $I(Q_J)$ clip the logarithms of
both unnormalized polynomials from below at $log(n^(-16))$.
They are monic with bounded coefficients, so the angular
sublevel estimate on page eleven bounds the error by $O(n^(-2))$.
The clipped logarithm of the modulus is Lipschitz with
constant $n^16$. Thus $abs(I(Q))=O(n^(-2))$ on $C$ by
the formula for $I(Q_J)$.

For $delta$ in Theorem 1 with a sufficiently large constant,
(8) and (9) give a gap of at least $c delta/2$ between
the value at the physical position of one of $f_w,-f_w$
and its supremum on $C$. On $E$ both have bounded
oscillation. Theorem 2 with $eta$ a small constant times
$delta$ now proves Theorem 1. Five parabolic sites cannot
lie on one circle by the quartic formula.

#pagebreak()
= On the symmetry plane

Here is a separate result, without size or separation
assumptions. It uses the #slots from the
#link("maxwell-projective-moments.typ")[projective argument].

*Theorem 3.* Take $n>=1$ distinct planar sites
$(a_i,u_i,0)$ with
$
 a_i^2=P(u_i)
$
for one real polynomial $P$ of degree at most two. The
charges are nonzero and otherwise arbitrary. Write $m$
for the number of distinct $u_i$. On $X=0,Z!=0$ there
are at most $m(m-1)$ isolated physical roots. The number
of isolated physical roots in the whole plane $X=0$ is
at most
$
                      m(m-1)+2n-1 .
$
In particular the bound on the parabola is at most
$n^2+n-1$, by taking $a_i=t_i$, $u_i=t_i^2$, $P(T)=T$.
No symmetry in the list of sites or in the charges is
assumed. #link(pm+"Parabola/Fold/Count.lean")[Lean checks]
the off-plane parabola bound $m(m-1)$, including the
scalar cancellation case.

For $Z=0$ this follows from #olive with exponent one
on the line $(0,Y,0)$. Combine identical distance
profiles. Each component is a linear combination of
the functions there, so a component with any nonzero
coefficient gives the bound $2n-1$ on its zeros.
If all three vanish identically there are no isolated
physical roots on this line.

For $Z!=0$ set
$
 R(T)=P(T)+(T-Y)^2+Z^2, quad
 b_u=sum_(i:u_i=u) q_i, quad c_u=sum_(i:u_i=u) q_i a_i .
$
The squared distance is $R(u_i)>0$. The equations are
$
  sum_u frac(b_u (1,u),R(u)^(3/2))=0, quad
                     sum_u frac(c_u,R(u)^(3/2))=0 .           quad (10)
$
Indeed the vertical component forces the zeroth moment.
The other two equations then follow directly.

#pagebreak()
= Two slots, allowing coincidences

If all $b_u=0$ the first two equations of (10) are
identities. Some $c_u$ is nonzero, since within a group
there are at most two sites and at distinct ones the
first coordinates are opposite and nonzero. An isolated
physical root must be an isolated zero of the remaining
equation on this plane. Its two first derivatives in
$Y,Z$ vanish, by the implicit function theorem. With
$Z!=0$ these derivatives give
$
                   sum_u frac(c_u (1,u),R(u)^(5/2))=0 .
$
Thus either way, after discarding zero coefficients we
have $k<=m$ active nodes with nonzero real $d_u$ and
$
    sum_u frac(d_u (1,u),R(u)^(1+lambda))=0, quad
                 lambda in {1/2,3/2} .
$
The choice of $d$ and $lambda$ is fixed for the array.

Factor $R$ up to scale as $L_1 L_2$ with two complex
affine forms, using constants for missing degrees.
Normalize both to one at the first active node. Then
$R(u)=r L_1 (u)L_2 (u)$ with $r>0$. Put
$
        W_u=d_u abs(L_1 (u))^(-lambda) abs(L_2 (u))^(-lambda) .
$
The moment equations imply for $j=1,2$
$
                          sum_u frac(W_u,L_j (u))=0 ,
$
where the denominator is the value of the form $L_j$.
Indeed up to a constant the summand is
$d_u L_(3-j)(u)/R(u)^(1+lambda)$.

These are the ordered equations with two equal exponents.
After translating the first active node to zero the
#slots bounds the number of ordered tuples by $(k-1)^2$,
including real slots, coincidences and constant forms.
The diagonal has at most $k-1$ by the one-slot result at
exponent $2 lambda$. Thus there are at most $k(k-1)/2$
unordered tuples.

#pagebreak()
= Recovering the physical points

If the coefficient of $T^2$ in $R$ is nonzero, it is
known in advance. It fixes the remaining scalar.
The linear coefficient then determines $Y$, and the
constant coefficient determines $Z^2$. Hence each tuple
gives at most two positions, proving the claimed bound.

If the quadratic coefficient is zero, no solution of
(10) with $Z!=0$ is an isolated physical root. Indeed
the remaining coefficients of $R$ can be varied freely
near their initial values by varying $Y,Z$, since
the linear coefficient has derivative $-2$ in $Y$ and
the constant coefficient has derivative $2Z$ in $Z$.
Multiplying $R$ by a nearby positive scalar preserves
(10), giving a curve of solutions. This finishes
Theorem 3.

== What an exponential family would require

Suppose the hypotheses (1) hold, $h=O(1/n)$, and a sequence
of these arrays has at least $exp(c n)$ isolated physical
roots for some fixed $c>0$. All but at most $exp(c n/2)$
of them must lie in
$
                0 < frac(abs(X),1+norm(x)^2)
                                     < K frac(log n,n)
$
for a sufficiently large constant $K$. This follows
from Theorem 1 at $delta=K(log n)/n$ and Theorem 3.
The assertion applies both to the original problem in
space and to any such sequence of off-plane roots alone.

The quantity $X/(1+norm(x)^2)$ is half a coordinate in
the usual inverse stereographic projection. Thus the
remaining problem includes roots close to the plane in
a bounded region and roots that approach it in this
compactification. The count in that nonzero strip
requires a further argument.
