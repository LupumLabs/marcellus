#set document(title: "A parabolic strip with two kinds of contact")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.73in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let hull = link("maxwell-distance-hull.typ")[distance hull estimate]
#let qc = link("maxwell-quartic-crossings.typ")[quartic crossing test]
#let masks = link("maxwell-contact-masks.typ")[integer masks]
#let av = math.op("Avg")
#let re = math.op("Re")
#let im = math.op("Im")
#let ii = math.upright("i")

= Two kinds of contact on a parabola

Take nonzero real charges $q_i$ at
$p_i=(t_i,t_i^2,0)$ with $t_i in [-1,1]$. We count
the physical equilibria, meaning all real positions
$x=(X,Y,Z)$ off the sites with
$
             sum_i q_i frac(x-p_i,norm(x-p_i)^3)=0 .
$

The #hull counts equilibria separated from the plane
$X=0$ in a compactification and also gives an estimate
on that plane. Here we treat a class of arrays for which
one can include the whole intervening strip, however
small the nonzero $X$ coordinate. We allow $Z=0$ and
count both signs of nonzero $Z$.

We impose conditions on quartets of nearly zero sum.
One test uses their angles on the unit circle. It can
be effective even when the quartet lies on an exact
circle in the site plane and the strengths satisfy the
leading resonance. The quartets missed by the angular
test must admit a pairing very close to reflection,
with a condition on the strengths of at least one pair.

Both types can be present at every site simultaneously.
An example at the end has a quadratic number of exact
circle contacts and either sign of charge in each
reflected pair, with the two signs in a pair equal.

This is a paper proof. The conditions on the second
kind of quartet are strong. The count on the strip
without these hypotheses remains open.

#pagebreak()
= A test on the input

Fix $A,B>=1$. For large $n$ suppose
$
   abs(t_i-t_j)>=n^(-A) quad (i!=j),
   quad n^(-A)<=abs(q_i)<=1 .                                 quad (1)
$
Write $h$ for the maximum gap of the ordered angles
$arccos t_i$, including the endpoints $0,pi$. For a
four-element set $I$ write
$
  g_I=min_(sigma in {plus.minus 1}^I)
       abs(sum_(i in I) sigma_i sqrt(1-t_i^2)).
$
Take a matching $cal(P)$ of $m$ disjoint pairs of labels,
possibly empty. Choose $0<delta<=1$. Use constants
$C,D_0$ sufficiently large depending on $A,B$, and put
$
     C h log n <= delta, quad
     H=frac(log n,delta)+m log log n, quad
     epsilon=exp(-D_0 H).                                     quad (2)
$
Each pair $a,b$ of the matching must satisfy
$
    abs(t_a+t_b)<=epsilon, quad
    abs(q_a+q_b)>= frac(max(abs(q_a),abs(q_b)),log n).         quad (3)
$

Test every quartet with $abs(sum_(i in I) t_i)<=n^(-B)$.
At least one of the following must hold.

+ *Angular separation.* $g_I>=delta$.
+ *Reflection.* Partition $I$ into two pairs, each
  satisfying $abs(t_a+t_b)<=epsilon$. At least one of
  these pairs belongs to $cal(P)$.

By (1) a node has at most one partner within this
reflection tolerance. No magnitude comparison between
members of distinct pairs is used beyond (1). The
second pair in a reflection quartet can have charges
summing to zero when it is outside the matching.

#pagebreak()
= Count and plan

*Theorem.* Under the hypotheses on page two every
physical equilibrium is isolated on the complex lift
with positive radicals. The count, including complex
local multiplicities, is at most
$
          exp(O_(A,B)(frac(n (log log n)^2,log n))).          quad (4)
$
When no reflection quartets are needed one can take
$cal(P)$ empty and obtain instead $n^(O_(A,B)(1/delta))$.

The angular test has a geometric interpretation.
If the quartet sum vanishes, $g_I=0$ means four unit
vectors with the four prescribed first coordinates
can sum to zero. This happens exactly for two pairs
of opposite vectors. Indeed for a prescribed nonzero
sum of two unit vectors the unordered pair is determined,
and for zero sum it is already opposite. Use also the
choice of signs on the second coordinates to get the
converse.

For the proof we use a holomorphic function of four
choices of inverse Joukowski coordinates, taking the
maximum of its modulus over the choices. An even
quartic always has a choice with sum zero. At a
physical quartic the sum for a suitable choice is real.
At a quartet with angular separation all choices give
sums close to the imaginary axis and away from zero.
A Chebyshev polynomial exploits this distinction.

Near reflection we use the inverse cubes in a pair
as in the triangle stacks of the #qc. At the interface
of these tests a lower bound is needed even on complex
lifts. To obtain one we allow the outer test to omit a
small set of edges. This is important because the
pair product can be exponentially small at the roots
to be counted.

#pagebreak()
= Two regions in the complex problem

Use complex positions, bilinear squares and Hermitian
norms. Write
$
 Q(T) &=T^4+(1-2Y)T^2-2X T+x dot x , \
 Q_i &= Q(t_i), quad
 S=norm((1,x,x dot x)), quad
 d=min_i abs(Q_i)/S, quad u=abs(X)/S .
$
As in the #hull work on all lifts
$
 r_i^2=Q_i!=0, quad sum_i frac(b_i (x-p_i),r_i^3)=0,
 quad frac(1,2 log n)<=abs(b_i/q_i)<=2 log n.                quad (5)
$
The normalized polynomial $Q/S$ has bounded coefficients
and at least one of modulus bounded below by an absolute
constant, as on page eleven there.

We use $P$ for bounds $n^(O_(A,B)(1))$ that can change
from line to line. First fix the constants in the
following geometry, independently of $C,D_0$ in (2).
Set
$
                         tau=n^(-F), quad eta=n^(-L)
$
for large constants chosen below. For $d<=2 tau$ there
are four labels $I$ with $abs(Q_i)<=P d S$. These moduli
are comparable up to $P$, and
$
     S<=P, quad Q=Q_I+O(P d),
     quad Q_I=product_(i in I)(T-t_i).                        quad (6)
$
Indeed the four small labels follow from pages four
and five of the #hull, by (1) and the Vandermonde
double areas. Interpolate the cubic $Q-Q_I$ at them.
Its coefficients are $O(P d S)$, so the coefficient
lower bound gives $S=O(1)$ for $F$ large. Every other
$abs(Q_j)/S$ is at least $1/P$ by (1). In particular
$I$ is unique. The powers here are independent of $F$.
All physical roots have $d>=1/P$ independently of $F$.

#pagebreak()
= Where the two regions can meet

We record a continuity fact also used later. For
polynomials of fixed degree $s$, viewed as homogeneous
forms on the projective line, assume the coefficient
norms lie between fixed positive constants. If their
coefficient distance is $v$ sufficiently small then
their roots with multiplicities can be matched within
chordal distance $O(v^(1/s))$.

Indeed factor into linear forms of norm one times a
scalar, whose modulus stays between fixed bounds by
compactness. The modulus of a normalized linear form
on a unit representative is the chordal distance to
its root. Outside the disks of radius $K v^(1/s)$
about the first roots the first polynomial dominates
the difference for large $K$. Along the linear homotopy
the number of roots in each connected component of
the union of these disks is therefore fixed. The
component diameters give the assertion.

Choose $L$ large, then $F$ sufficiently large compared
with $L$. For $d<=2 tau$, (6) gives
$abs(sum_(i in I)t_i)<=n^(-B)$ from the cubic coefficient.
If $u<=2eta$, the coefficients of $Q_I$ differ from
their even part by $O(eta+P tau)$. The roots of the
even part occur in opposite pairs, allowing two zeros.
By the continuity fact, the four nodes can be paired
with sums $O((eta+P tau)^(1/4))$. Taking opposite signs
within each pair gives
$
                 g_I<=O((eta+P tau)^(1/8))<delta .
$
Use $h>=pi/(n+1)$ here. Hence this is a reflection
quartet. Conversely for any reflection quartet (6)
gives $u<=P d+O(epsilon)$, by the linear coefficient.
Thus for $d<=2 tau$ only two cases occur.
$
  u < eta/2 quad "with reflection", quad
  u > 2 eta quad "with angular separation".                   quad (7)
$

#pagebreak()
= A common scale for the angular test

Divide $[0,pi]$ into cells of nearest sampled angle
and let $mu_i$ be their lengths divided by $pi$. Put
$
   R=product_i abs(Q_i)^(mu_i), quad
   R_*=exp(frac(1,pi) integral_0^pi
                        log abs(Q(cos theta)) dif theta).
$
Uniformly in position with $d>0$,
$
    abs(log(R/R_*))<= C_1 h (log n+log^+(1/d)),               quad (8)
$
where $log^+ v=max(0,log v)$. Indeed use the clipping
proof on pages eleven and twelve of the #hull with
the normalized polynomial $Q/S$ and clipping level
$min(n^(-16),d)$. The sampled logarithms are unchanged.
The integral error is $O(n^(-2))$ from the angular
sublevel measure $O(r^(1/8))$. The clipped function
has variation $O(log n+log^+(1/d))$ by the bounded
number of intervals of monotonicity. The cells have
length at most $2h$. Also $R_* /S$ stays between
absolute positive bounds by the same sublevel estimate
and the bounded coefficients.

For each of the four roots $z_i$ of $Q$, now numbered
locally, take either solution
$
               2 z_i=w_i+w_i^(-1) .
$
Call a choice inner when $abs(w_i)<=1$ for every $i$.
For any inner choice
$
                         16 R_*=product_i abs(w_i)^(-1).
$
This follows by the factorization on page ten of the
#hull and integration of the logarithm, whose constant
term from each factor is $-log(2abs(w_i))$. The unit
circle follows by the same integrable majorant there.

#pagebreak()
= The angular multiplier

For a large fixed $K$ put $k=ceil(frac(K log n,delta))$.
Let $T_k$ be the degree $k$ Chebyshev polynomial with
$T_k (cos theta)=cos(k theta)$. Set
$
       a(v)=frac(-2v^2-16-delta^2,16-delta^2), quad
       v=sum_(i=1)^4 w_i ,
$
and take the maximum over all choices, writing
$
    J=e^(-k delta/8) max
        frac(abs(T_k (a(v))), (16 R product_i abs(w_i))^(2k)).
                                                                    quad (9)
$
The expression is continuous, including at repeated
roots. It is a maximum of moduli on the finite cover
ordering roots and choosing the $w_i$, with the real
powers of nonzero moduli represented locally by
holomorphic powers. On any holomorphic disk the choices
become holomorphic locally after finite ramification.
Indeed away from a discrete set the distinct algebraic
branches can be continued, and the bounded roots
extend after killing the finite monodromy. This works
also for persistent coincidences by keeping each
distinct branch with its multiplicity. The maximum
therefore gives a subharmonic function on the original
disk by removability and continuity. We use the same
argument for products with other holomorphic moduli
and for positive powers before taking maxima.

For any choice,
$
 frac(1,16 R_* product_i abs(w_i)) =
               product_(abs(w_i)>1) abs(w_i)^(-2).
$
The growth of $T_k (a(v))$ is bounded by
$C_2^k max(1,max_i abs(w_i))^(2k)$ by the recurrence.
Consequently
$
                       J<=C_2^k (R_* /R)^(2k).                quad (10)
$
No bound on the position itself was used.

#pagebreak()
= Three bounds on the multiplier

Take $K$ sufficiently large after $L,F$. Then take $C$
in (2) sufficiently large. In particular $k<=n$ and
$k h$ can be made as small as needed. We have
$
  J &>= e^(k delta/8) quad "at physical positions with" d>=tau, \
  J &>= e^(k delta/8) quad "for" u<=2 eta, d>=tau, \
  J &<= e^(-k delta/16) quad "in" tau/2<=d<=2tau, u>2 eta
                                                        quad (11)
$
where the last assertion is on the lifts (5).
For $d>=tau/2$ the logarithmic loss $2k abs(log(R/R_*))$
is at most $k delta/100$ by (8).

At real positions $Q$ is nonnegative on the real
line. The nonreal roots come in conjugate pairs and
the real roots have even multiplicity. Take an inner
choice in conjugate pairs, so $v$ is real. Then
$
       a(v)<=a(0)=-frac(16+delta^2,16-delta^2).
$
At $a(0)$ the larger absolute inverse Joukowski
coordinate is $(4+delta)/(4-delta)$ with logarithm
at least $delta/2$. Use
$
      T_k ((w+w^(-1))/2)=(w^k+w^(-k))/2                       quad (12)
$
to obtain modulus at least $e^(k delta/2)/2$ here and
at every smaller real argument. This proves the first
bound, and works equally when $Z=0$.

We may assume $L$ as large as needed in the following
root comparisons. Their required powers are absolute
before the choice of $K$ since $k<=n$.

#pagebreak()
= Complex positions in the transition

For $u<=2 eta$, the even part of $Q/S$ differs by
$O(eta)$. Its four roots admit opposite pairs. Choose
inner inverse coordinates for the even part with
opposite values on each pair. By page five we can
match the roots of $Q$ to those of the even part to
$O(eta^(1/4))$ in chordal distance. The inverse
coordinates can then be matched to $O(eta^(1/8))$.

Indeed for a projective root $[z:b]$ the equation for
the inverse coordinates is
$
                       b w^2-2z w+b=0 .
$
Unit representatives of close points can be chosen
close up to phase. Apply the degree two case of the
same continuity fact. This argument applies uniformly
as roots approach infinity.

Taking the choices close to those prescribed above
gives $abs(v)=O(eta^(1/8))$ and every $abs(w_i)$ is
at most $1+O(eta^(1/8))$. Thus the loss from the
product on page seven, after powering, tends to zero
on the logarithmic scale. The inverse coordinates of
$a(v)$ are within $O(eta^(1/8))$ of those of $a(0)$,
by another application to the quadratic. By (12) the
modulus is at least $e^(k delta/2)/4$ for large $n$.
This proves the second bound of (11).

Finally on the last collar of (11), (6) matches the
roots with $t_i$ to $O((P tau)^(1/4))$. Every $v$ is
therefore within $O((P tau)^(1/8))$ of a purely
imaginary number of modulus in $[delta,4]$, by (7)
and the small cubic coefficient in (6). Its image
under $a$ is that close, up to a constant, to $[-1,1]$.
Both inverse coordinates have modulus at most
$1+O((P tau)^(1/16))$. Take $F$ large so (12) gives
modulus at most two. This proves (11).

#pagebreak()
= Pair sums in the inner region

Write $b$ for the varying strengths as in (5), and
order each matched pair as $a,c$. For $u<=2 eta$ set
$
 B_*=product_((a,c) in cal(P))
       frac(abs(b_a+b_c (r_a/r_c)^3),max(abs(q_a),abs(q_c))) .
$
Throughout this region we have
$
                  abs(Q_a-Q_c)<=O((u+epsilon) S)
$
by the site formula. For applying this estimate we
need a lower bound independent of the choice of $L$.
In fact if $d$ is below a sufficiently small fixed
inverse power of $n$, then (6) and the exterior
distance bound already hold, with powers independent
of $L,F$. We detail the cases below.

If $d$ is above that fixed cutoff, $Q_a/Q_c$ is
within $o(1/(log n))$ of one by choosing $L$ large.
This applies to all physical roots, so at $b=q$ on
positive lifts,
$
                   B_* >= (2 log n)^(-m)                     quad (13)
$
by (3). For $d$ below the cutoff the quartet in (6)
still has sum at most $n^(-B)$, and the argument of
page five gives reflection throughout $u<=2 eta$.
Indeed the fixed cutoff may be chosen small enough
for these conclusions, using $delta>=1/n$, before
choosing $L$.

A matched pair meeting this quartet must be one of
its two pairs by uniqueness of partners. For a pair
missing the quartet the same ratio estimate holds
using the exterior lower bound. At the incident
pairs the two small moduli are comparable up to $P$,
so each factor is at most $P$. There are at most
two such factors.

#pagebreak()
= Cancellation on a reflected quartet

We improve the bound for each incident pair. In
(6) with reflection, $Z$ stays away from zero. In fact
for two exact opposite pairs at parameters $s,t$ in
absolute value the limiting coefficients give
$
       X=0, quad Y=(1+s^2+t^2)/2, quad x dot x=s^2 t^2.
$
Hence $Z^2<=-1/4$ at this limit. Perturbing the
coefficients by $O(P d+epsilon)$ preserves the lower
bound on $abs(Z)$ up to a constant.

Consequently the force equation in (5) gives
$
           sum_j frac(b_j (1,t_j,t_j^2),r_j^3)=0 .
$
Divide by $b_a/r_a^3$. The exterior labels contribute
$O(P d^(3/2))$. Inverting the three remaining columns
of the quartet by (1) gives
$
        frac(b_c,r_c^3) frac(r_a^3,b_a)
              = frac((Q_I)'(t_a),(Q_I)'(t_c)) + O(P d^(3/2)).
$
Indeed the exact relation has coefficients
$frac(1,(Q_I)'(t_i))$ by interpolation. On the matched pair
the displayed derivative ratio is $-1+O(P epsilon)$
by reflection of both pairs and the gap bound.

We have proved, for an absolute $C_3$ sufficiently
large and $E=exp(-C_3 m log log n)$,
$
   E B_*^4 &<=P quad (u<=2 eta), \
   E B_*^4 &<=P(d+epsilon)^4 quad (u<=2 eta, d<=2tau).       quad (14)
$
The exterior factors cost at most $O(log n)$ each.
At least one incident pair supplies the improvement.
The estimates are invariant under simultaneous
independent sign changes of $b_i,r_i$.

#pagebreak()
= Two edge products

Use the cycle of the nodes in increasing parameter
order. For its directed edges $e=(i,j)$ put
$
   Y_e=abs((1+r_i/r_j)/2), quad
   Y_0=product_e Y_e, quad
   Y_*=max_(abs(M)<=M_0) product_(e in.not M) Y_e ,
$
where $M$ ranges over omitted sets of edges and
$
             M_0=ceil(frac(C_4 n log log n,log n))
$
for a sufficiently large constant. At positive lifts
$Y_*>=Y_0>=1$ by the arithmetic and geometric means.
At $d>=tau$ every one of the products is at most
$P$ by bounded variation of the logarithms, as on
page five of the #hull. More generally
$
                       Y_*<=P max(1,d^(-2))                   quad (15)
$
on all lifts. Indeed below $tau$ remove for this
estimate the edges incident to the quartet. Among
the removed edges at most four enter from outside
and these cost at most $P d^(-1/2)$ each. All other
removed edges cost at most $P$ by comparability.
On the retained labels integrate the crossing bound
for the modulus above their inverse polynomial lower
bound to get the same variation estimate.

For later use, outside the incident edges if $d<tau$,
and on all edges otherwise,
$
  sum_((i,j)) (abs(log abs(Q_i/Q_j))+abs(arg(Q_i/Q_j)))
                    <= O_(A,B)(log n).                       quad (16)
$
Here $arg$ is principal. For the angles, the inverse
image of any angular interval on the nonzero values of
a complex quartic on the real line has a bounded number
of interval components, allowing singleton intervals.
Cut at zeros and at intersections with the boundary
rays, using a real polynomial sign test also if the
image lies on a line. Integrate the crossings of the
principal argument thresholds.

#pagebreak()
= Recovering a lower bound at the interface

An edge in (16) is called short when its summand is
at most $n^(-1/3)$. On a short edge write
$
           r_i/r_j=plus.minus exp(z_e/2), quad
           z_e=log abs(Q_i/Q_j)+ii arg(Q_i/Q_j).
$
For the minus sign $Y_e<=O(n^(-1/3))$. For the plus
sign $abs(log Y_e)<=O(abs(z_e))$.

Fix any large constant $C_5$. For $d>=tau$ we have
$
   Y_0 >= exp(-C_5 n log log n) quad ==> quad Y_*>=1/P       quad (17)
$
by choosing $C_4$ large depending on $C_5$. Indeed
all products of subsets of edges cost at most $P$,
so at most $O(frac(C_5 n log log n,log n))$ short edges
can have the minus sign. There are only
$O(n^(1/3) log n)$ other edges besides the short
ones. Omit these and all the short minus signs.
For the remaining product the logarithmic lower
bound follows from (16). The power in this lower
bound is independent of $C_4,C_5$.

The point of (17) is that a product used in the
inner region may tolerate a loss of order
$n log log n$ in its logarithm, while the outer
product needs a lower bound on the scale $-O(log n)$.
Nothing here restricts the complex phases of the
position or the strengths.

We next give the test on each lift. The small power
used in it will reduce the loss from the pair product.
All subtractions of constants are made *after* taking
that power.

#pagebreak()
= The two cutoffs

Let
$
    G=frac(abs(X),R), quad p=frac(24 log log n,log n),
    quad c_0=exp(-C_6 p (m log log n+log n)).
$
Use $C_6$ sufficiently large compared with $C_3$.
Where used, the two functions are
$
        U_1 &= ((Y_* G^4 J)^p-1)_+ , \
        U_2 &= ((Y_0 E B_*^4)^p-c_0)_+ .                    quad (18)
$
Both are continuous and subharmonic along holomorphic
disks of lifts by the local moduli argument for (9).

For $u>=eta$ take $U=U_1$ at $d>=tau$ and zero below.
In the collar $tau/2<=d<=2tau$ we have $u>2eta$ on
these lifts, by (7). Here $Y_* G^4<=P$ by (15) and
$R>=d S$. Hence $U_1=0$ by (11), for $K$ sufficiently
large. This justifies the first cutoff.

For $u<=eta$ use $U=max(U_1,U_2)$ at $d>=tau_*$ and
zero below, with
$
                       tau_*=exp(-D_0 H/2).
$
Take $D_0$ sufficiently large at the end, so
$tau_*<tau/4$ and $epsilon=tau_*^2$. We verify this
deeper cutoff next. It requires only very small
displacements, with no lower bound at all on their
nonzero sizes.

At a physical root with $u>=eta$ we have
$G>=eta/O(1)$ by the bounded coefficients, and
$Y_*>=1$. Thus $U_1>=2$ by (11) for large $K$.
When $u<=eta$, (13) gives $U_2>=2c_0$ at $b=q$ on
the positive lift, by the choice of $C_6$.

#pagebreak()
= Robustness at the deeper cutoff

By (8), (10) and the bounds for $R_* /S$, for all $d>0$,
$
        G^4 J<=P exp(C_7 k) u^4 max(1,d^(-1/2)).             quad (19)
$
Indeed the power cost from (8) is $(4+2k) C_1 h$
on $log^+ (1/d)$, at most $1/2$ by increasing $C$ in (2)
after fixing $K$. Its cost on $log n$ is polynomial.

For $u<=eta$ and $tau_* /2<=d<=2tau$ the quartet has
reflection by (7). Consequently $u<=P(d+epsilon)<=P d$.
Using (14), (15) and (19) gives
$
    Y_* G^4 J &<=P exp(C_7 k) d^(3/2), \
    Y_0 E B_*^4 &<=P d^2 .                                    quad (20)
$
Since $k<=O(K H)$ and $m log log n+log n<=H$, choose
$D_0$ sufficiently large that both functions in (18)
vanish throughout $tau_* /2<=d<=2tau_*$ in this region.
This proves continuity and subharmonicity across the
second cutoff.

We will also use uniform bounds for the factors left
after the edge products. At $d>=tau$, (19) gives
$G^4 J<=P exp(C_7 k)$, with the power cost of $tau$
absorbed. At smaller $d$ where $U_1$ is used, $u<=P d$
as above. Thus the same bound holds. Similarly
$E B_*^4<=P$ wherever used. When estimating averages
at $d<tau$ we can pay for *all* the incident edges by
the extra $d$ powers as in (20), leaving the same bounds
on the remaining multipliers.

#pagebreak()
= Gluing at complex positions

It remains to check the formulas agree across $u=eta$.
Throughout $eta/2<=u<=2 eta$ one has $d>2tau$ by (7).
Suppose $U_2>0$ there. From (14) and (18) we get
$
              Y_0>=c_0^(1/p)/P >=exp(-C_5 n log log n)
$
for a sufficiently large $C_5$. Use (17). Now
$G>=eta/O(1)$ and $J>=e^(k delta/8)$ by the second
bound in (11), also for nonreal $X$. Hence
$
           U_1>U_2
$
for sufficiently large $K$. In detail $Y_* G^4>=1/P$
independently of $K$, and $Y_0 E B_*^4<=P$ individually
on the interface. Since $k delta>=K log n$ and
$p log n$ tends to infinity, the first expression in
(18) dominates the second.

If $U_2=0$ there is nothing to check. The two
prescriptions for $U$ therefore coincide on the
whole transition region. All cutoffs and the choice
of formula use the normalized quantities $d,u$ only
as tests for the region. No assertion of
subharmonicity for those quantities is needed.

To summarize the choices, the initial fixed distance
cutoff of page ten, $L$ and then $F$ depend only on
$A,B$. The constants in the pair and omission bounds
can be fixed before $K$. Take $K$ large enough for both
interfaces and the physical bounds, $C$ large enough
for the angular estimates, and finally $D_0$ large
enough for the deeper cutoff. Increasing $D_0$ only
improves the estimates on pair errors.

#pagebreak()
= Averaging independent signs

Write $N_*=n(log log n)^2/(log n)$. Give the signs
$sigma_i=plus.minus 1$ equal independent probabilities.
They act simultaneously on the strengths and radicals.
All the multipliers in (18) other than the edge products
are unchanged. We claim on the lifts (5) that
$
           av_sigma U(sigma b,x,sigma r)
                <=2^(-n) exp(O_(A,B)(N_*)) .                  quad (21)
$

For a fixed omitted set $M$, discard also the at most
eight incident edges when $d<tau$, at the cost already
allowed on page fifteen. The relative signs on edges
are independent up to one product constraint. Remove
that constraint at a cost of two. On a short retained
edge the average of the $p$-th powers is at most
$
  frac(1,2) exp(p abs(re z_e)/2) (1+(log n)^(-6)).
$
Indeed the larger value before taking powers is at
most $exp(abs(re z_e)/2)$ and the smaller is at most
$O(n^(-1/3))$. On the other retained edges pay just
$exp(p abs(log abs(Q_i/Q_j))/2)$. Use (16) and pay a
factor two per omitted or nonshort edge against the
desired halving. This proves (21) for each product,
since $M_0=O(N_*)$, $p k=O(N_*)$, and the remaining
multipliers cost at most $(P exp(C_7 k))^p$.

For the maximum bound by the sum. The extra factor
is at most
$
         sum_(j<=M_0) binom(n,j)
              <=exp(O(M_0 log(e n/M_0)))=exp(O(N_*)),
$
where $e$ inside the logarithm is Euler's number. This
also allows adding the term with no edges omitted.

#pagebreak()
= Passing to a single input

Use pages seven through nine of the #hull. For clarity,
take generic strengths $b^0$ arbitrarily near $q$, good
also under all independent sign changes. There are
at most $2^n n^(O(1))$ simple lifts at good inputs.
Sum $U$ over the lifts on the good set of the product
annulus of radii $1/(log n),log n$ about these
multiplicative coordinates. This gives a nonnegative
separately subharmonic function there by local
continuation, since the annulus stays within (5).

By (21) the average over strength signs is at most
$exp(O_(A,B)(N_*))$. Use the one-variable comparison
of the #ann on each coordinate in turn, at a total cost
at most $exp(4 n/(log n))$. As in the cited argument,
the excluded inputs on each of the coordinate lines
through good inputs are finite. The sums remain locally
bounded above by the uniform test bounds and the
degree bound. This gives the same estimate with a
different implied constant for the sum at $b^0$.

At $b=q$ a curve through a positive lift is impossible.
On its compact normalization the bounded subharmonic
test extends at the finitely many punctures and must
be constant. It is positive at the selected point.
But some ratio of squared distances is nonconstant
since five distinct sites of the parabola cannot lie
on one circle. Indeed the ratios recover the projective
quartic by interpolation, hence $X,Y,x dot x$ by
monicity, leaving only finitely many lifts. A zero
or pole of a nonconstant ratio forces $d$ to tend to
zero. Both cutoffs give zero there, a contradiction.

Conservation of number now applies in disjoint
neighborhoods of any finite selection of physical
roots. There $U>=c_0$ on nearby lifts by continuity.
As $1/c_0<=exp(O(N_*))$, this proves (4) with
multiplicities.

#pagebreak()
= Angular separation alone

If all tested quartets have $g_I>=delta$, omit the
matching. In this case the angular estimate on the
collar of (11) applies everywhere on $tau/2<=d<=2tau$.
One can use just
$
             ((Y_0 J)^2-1)_+
$
at $d>=tau$ and zero below. The same argument as on
page fourteen gives gluing, and every positive lift
has test value at least two.

On the edges use the exact second moment in place
of the short edge estimate. The two signs average
to $(1+abs(Q_i/Q_j))/4$ for $Y_e^2$. Thus (16)
and the one parity constraint give at most
$2^(1-n) P$ for the average of $Y_0^2$. Now (10)
costs at most $P exp(O(k))$ on this region by (8).
Use the larger annuli of the #hull, allowing
$1/(2n)<=abs(b_i/q_i)<=2n$ in (5) from the outset.
Its geometric estimates already allow that range
and the full annulus comparison costs at most $e^4$.
This proves the second assertion on page three.

In particular at a fixed angular gap on dense
arrays the count is polynomial. The angular proof
has no sign or resonance restrictions on the
strengths apart from (1). For reflection quartets
one cannot rely on this estimate. At exact reflection
one choice of signs makes the angular sum zero.
The pair test then uses the actual force relation
and the strength condition (3).

#pagebreak()
= Both contacts at every label

Here is an example for $n=8l$. First work with exact
reflection. In each of $l$ blocks take four numbers
$
                       a,b,c,d=-a-b-c
$
and their four negatives. We can arrange the following
properties for fixed positive constants.

+ All nodes are distinct with polynomial inverse gaps,
  and $h=O(1/n)$.
+ The designated four in each block and their negatives
  have $g_I$ bounded below by a common constant.
+ The only zero sums of four distinct labels are those
  designated quartets and two opposite pairs. Every
  other sum is bounded away from zero by an inverse
  polynomial.

To see this, take targets for $a$ at the cosines
of the midpoints of equal angular intervals in
$[0,pi/2]$. For every target value in $[0,1]$ choose
$b,c$ in the interior of $[-1,1]$ so $d$ is also in
the interior, all three are nonzero, their absolute
values are distinct and none equals the absolute
value of the target. Indeed the open region for the
two free choices is nonempty, and the exclusions are
finitely many lines. The designated quartet then
has positive $g_I$ by page three. By continuity and
compactness take uniform margins for that inequality,
the three interior constraints and the differences
of absolute values, allowing small changes in the
three free variables.

In each block vary $a$ within $n^(-4)$ of its target,
and $b,c$ in sufficiently small fixed intervals. This
keeps $a$ in $(0,1)$ for large $n$ and preserves the
angular mesh bound, since inverse cosine is Hölder
of exponent $1/2$.

#pagebreak()
= Choosing the grid and strengths

Make all free choices on a grid of spacing $n^(-12)$,
independently. Each unwanted coincidence or quartet
sum has some nonzero coefficient on a free variable.
Indeed in a block a relation with signed indicators
on its four numbers forces all four indicators equal,
by eliminating $d$. Equal zero indicators use only
opposite pairs and equal nonzero ones use all four
labels of one designated quartet. A coincidence of
two distinct labels is never an identity. Since each
variable has at least a constant times $n^8$ choices,
conditioning and a union bound give the assertions
on page twenty.

For each designated quartet $I$ put
$
                 abs(q_i)=c_* /abs((Q_I)'(t_i)), quad i in I ,
$
using one common positive normalization to make the
largest magnitude one. Reflected labels have equal
magnitudes. Take the same sign within each reflected
pair and, for example, alternate signs between pairs.
Equation (1) holds for a fixed $A$. With $B$ sufficiently
large the only quartets tested on page two are those
listed on page twenty. A matching of all reflected
pairs works with a fixed small $delta$.

One may perturb every node independently within
$epsilon/4$ after fixing the constants in the theorem.
Use slack in the fixed gap and separation bounds.
The intended pairs still satisfy (3), and the angular
separations on designated quartets persist. No new
quartet can enter the tested set. Thus even a range
of arbitrarily small positive reflection errors is
allowed. No claim about the number of real equilibria
of these particular arrays is needed.

#pagebreak()
= Comparison with the quartet tests

In the exact example the leading resonance occurs at
every listed quartet. To see this use the notation of
pages two and three of the #qc, with cubic cut zero.
At a quartet take $xi_i=frac(1,(Q_I)'(t_i))$ and a reference
label $j$. The real cube roots
$
                w_i^3=frac(q_i xi_j,q_j xi_i)
$
give $sum_(i in I) xi_i w_i^2=0$. At a designated
quartet all $w_i^2=1$, and the sum of the $xi_i$ is
zero by interpolation. At two opposite pairs the
$xi_i$ are opposite within each pair while $w_i^2$
are equal within each pair.

In particular every pair of reflected pairs must
be in the exceptional list for the leading test.
A zero-sum vector nonnegative on all these quartets
has zero sum on each, by summing the inequalities.
Likewise every row neutral on all such quartets
has zero sum on each pair, since any two pair sums
add to zero and there are at least three pairs.
At a reflection contact the exterior evaluations
are equal within each reflected pair. Thus the
neutral monomial supported off the quartet in that
crossing test always has value one. It cannot supply
the required negative value.

For the corresponding equal-load condition of the
#masks, differences of masks modulo two lie in a
subspace of dimension at most $n/2+1$, since all
pair sums are then equal in the two-element field.
So this condition on the full leading-resonance list
cannot retain $n-o(n)$ independent signs.

These comparisons concern the stated leading tests.
They do not rule out higher-coefficient tests or
other uses of the same geometries.
