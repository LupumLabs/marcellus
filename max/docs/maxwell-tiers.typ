#set document(title: "Changing the active charges in a Coulomb count")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let green = link("maxwell-green-corridor.typ")[Green corridor]
#let pr = link("maxwell-profile.typ")[profile argument]
#let jets = link("maxwell-weighted-jets.typ")[weighted jet argument]
#let cp = link("maxwell-complex-planes.typ")[complex plane estimate]
#let dep = link("maxwell-depth.typ")[depth cuts]
#let rank = link("maxwell-weighted-rank.typ")[weighted rank argument]
#let pp = "../proofs/Max/Hypotheses/PolyMax/"
#let reg = link(pp+"Splitting/Strength.lean")[#raw("Strength.regularize_in")]
#let dist = link(pp+"Annulus/Distance.lean")[complex distance estimate]
#let tr = math.op("Tr")
#let ord = math.op("ord")
#let grad = math.nabla
#let re = math.op("Re")
#let im = math.op("Im")
#let pol = math.op("poly")

= Changing the active charges in a Coulomb count

Let $n>=4$, $L>=log n$. Take real sites $p_i$ in the unit
ball in three dimensions. Assume that every four distinct
columns among
$
                   (1,p_i,norm(p_i)^2), quad (0,0,1)
$
give a matrix of least singular value at least $exp(-L)$.
Order the signed real strengths by nonincreasing absolute
value. Normalize $abs(q_1)=1$ and write
$
           D_i=log(1/abs(q_i)), quad D_(n+1)=infinity
$
with infinite depth at zero strength. Count the isolated
zeros off the sites of
$
                 sum_i q_i frac(x-p_i,norm(x-p_i)^3) .
$

*Theorem.* There are absolute polynomials $P_0,P$ with
positive coefficients and an absolute constant $C$ such
that for any $1<=k<=n$ satisfying
$
                       D_(k+1)>=C(k+1)L,                quad (1)
$
the count is at most
$
   exp(P(k) sqrt(n) m^(1/3) L), quad
                      m=sharp {i:D_i<=P_(0)(k)L}.          quad (2)
$
There is no other requirement on the strengths or the roots.
The appendix replaces (1) by a sum over the first $k$ changes of depth.

In particular if $L=O(log n)$ and $k=n^(o(1))$, the bound
is $exp(n^(5/6+o(1)))$ at worst. There is also an absolute
$c>0$ giving a subexponential bound for $k<=n^c$.
This is a paper result, using the #pr, the #jets and
the #cp. We give the parameter choices and changes to the
analytic argument below.

#pagebreak()
= Why change the set of charges?

In the terminology of the #dep, only the first cut now
remains. For instance, take $D_1=0$, then
$D_i=(2 C+i)L$ for $i>=2$, with $k=1$. We get
$exp(O(sqrt(n)L))$ although the sum of $L/(L+D_i)$
is unbounded. Arbitrary further decreases in these
strengths are allowed. There can also be linearly many
labels just at the threshold of (1), at the cost of
the factor $m^(1/3)$.

The issue is that if we use all charges above some
threshold, even the last of those charges can have a
very small denominator at a complex solution. Analytic
estimates near this denominator can cost more than the
smallness of the entire omitted tail. We make three changes.

+ Use four nested sets of active charges. At every actual
  complex solution one of them gives enough clearance.
  The unused charges are small enough for the estimates
  at that scale, including the treatment of weak contacts.
+ When the active denominators become too small, start
  again. To pay for these changes we use a bounded convex
  function of the logarithmic depths of denominators.
  We impose its affine approximation *inside* the auxiliary
  curve construction. This avoids multiplying a subharmonic
  test by an unrelated weight.
+ The set of strengths held fixed is the largest active
  set, even when only a few of those labels are active.
  Record sign choices for all labels at each change.
  A cycle of ratios with rotated phases can be chosen
  afresh on the next active set. The final sign estimate
  uses a finite list of such cycles on the entire fixed set.

#pagebreak()
= Actual solutions

Initially assume affinely spanning sites, nonzero strengths
and generic data as on page three of the #ann. In a complex
parameter box
$
                1/(2n)<abs(a_i/q_i)<2n
$
use all lifts
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
                    sum_i a_i frac(x-p_i,r_i^3)=0.
$
Dot products are bilinear and norms Hermitian. Write
$
 z=(x-p_1)/r_1^2, quad v_i=r_i/r_1, quad b_i=p_i-p_1, \
 G_i=v_i^2=1-2 b_i dot z+norm(b_i)^2 z dot z, \
 d_i=z-(z dot z)b_i, quad C_i=(d_i,z times b_i).
$
Then $v_1=1$ and $sum_i a_i C_i/v_i^3=0$ by the field
equation and its cross product with $z$.
Use the denominator depths
$
                  t_i=-frac(log abs(G_i),L) .
$
There are absolute constants $C_1,C_2$ and $R=exp(C_1 L)$
such that at every actual lift
$
     norm(z)<=R/10^6, quad t_i<=C_2 (1+D_i/L).            quad (3)
$
Indeed the #dist at label one gives the first bound
as on page thirty of the #pr. At each label it gives
$abs(r_1/r_i)<=exp(C(L+D_i))$, as on page four of the
#link("maxwell-diffuse.typ")[averaged denominator argument].

Throughout $norm(z)<=3R$ at most three of the $t_i$
exceed a fixed integer $g-1>=1$, allowing infinite depths
on the quadrics. This is the four-column bound on page
four of the #jets. In particular at most three satisfy $t_i>=g$.
The same margin separates distinct sites by $exp(-O(L))$.

#pagebreak()
= Four tiers

Write $pol(k)$ for varying upper bounds by absolute
polynomials with positive coefficients. We specify a
polynomially bounded integer $A=A(k)>=1$ below. It measures
the strength loss we require from the inactive labels.
Choose integers
$
 H_0>=10^30 (g+C_2+1), quad
 H_(l+1)=ceil(100(C_2+1) A H_l) quad (0<=l<3),
$
taking the first a fixed absolute constant. Put
$
          S_l={i:D_i<=A H_l L}, quad S=S_3 .
$
These are nested initial segments containing label one.
Take $A$ large enough that $A H_0>C(k+1)$.
We freeze $a_i=q_i$ for $i in S$ throughout the construction
of the test. Denote $m_*=abs(S)$ and set
$
             B=m_*^(2/3)L, quad E_*=sqrt(n L B).
$
Thus $L<=B<=E_*$. We aim for costs $exp(pol(k) E_*)$.
Variation of these frozen strengths will occur only in
the separate trace bound for sign detectors.

At every actual solution some tier $l in {0,1,2,3}$
satisfies
$
                 t_i<=H_l quad (i in S_l).              quad (4)
$
Indeed a failure requires a label with $t_i>g$. No
such witness at one tier can witness failure at a later
tier, by (3) and the recursion. There are at most three
witnesses. We can thus start with (4) and work on a
larger open set. On this tier the labels in $S_l$ are
active. Every inactive label has
$
                     abs(a_i)<=2n exp(-A H_l L),         quad (5)
$
whether its strength varies or is frozen.

#pagebreak()
= A bounded potential

Let $j(i)$ be the first tier containing $i in S$.
Take $M_0$ an integer upper bound for all $t_i$ on $S$
from (3), at least $10H_3$ and polynomial in $k$.
Take $Lambda=10^4 M_0^2$, $c_l=Lambda^(3-l)$ and put
$
            Psi=sum_(i in S)c_(j(i))(t_i-g)_+^2 .
$
Here and below a subscript $+$ means positive part.
On actual lifts $0<=Psi<=3 c_0 M_0^2$. The contribution
of labels outside $S_l$ is at most $c_l/1000$ at any
actual point, even when some inactive denominators become
much smaller.

At a start satisfying (4), round each $(t_i-g)_+$
on the active set down to a multiple $b_i'$ of $1/M$,
where $M$ is an integer at least $10^6 c_0 M_0$ and
polynomial in $k$. There are at most three positive
entries. For this fixed choice set
$
 J=sum_(i in S_l)c_(j(i))(b_i')^2, \
 Theta=sum_(i in S_l)2c_(j(i)) b_i'(t_i-g-b_i').
$
Using the rounded coordinates of this start, at every
other point we have
$
 Psi >= J+Theta +
     sum_(i in S_l)c_(j(i))((t_i-g)_+-b_i')^2 .          quad (6)
$
For $t_i>=g$ this is the square identity. Below $g$
the linear term can only decrease the right side.
At the initial point
$
      0<=Theta<=1/1000, quad Psi<=J+c_l/100 .             quad (7)
$
Indeed the active part there is $J+Theta$ plus at most
$3 c_0/M^2$, and the inactive part has the bound above.

#pagebreak()
= A holomorphic cutoff

Take the active graph with coordinates $z,v_i$ for
$i in S_l$, $v_i^2=G_i!=0$, $v_1=1$. On this graph the function
$
 Y=exp(-M^2 L(c_l+sum_(i in S_l)
                    2c_(j(i)) b_i' (g+b_i')))
        product_(i in S_l) G_i^(-2M^2 c_(j(i)) b_i')
$
is holomorphic and never zero. Its exponents are integers.
Set
$
     A_0=(z/R,(exp(-2H_l L)/G_i)_(i in S_l),Y) .
$
We have $log abs(Y)=M^2 L(Theta-c_l)$. At every assigned
start $norm(A_0)<1/1000$ by (4), (7) and $n<=exp(L)$.
Use the open part $norm(A_0)<1/100$ of actual solutions.

*Exit estimate.* At an actual point with
$1/200<=norm(A_0)<=1/100$ assume
$
                         Theta>=-10^24 c_l .             quad (8)
$
Then $Psi$ exceeds its value at every assigned start
of these data by at least $1/3$.
Indeed, by (3), either $abs(Y)>=1/1000$, giving
$Theta>=c_l/2$, or some active
$t_i>=2H_l-20$. In the second case a summand in the
remainder of (6) is at least
$c_l (H_l-g-20)^2$ by (4). In either case apply (6) and (7).

The size of the integer exponents does not require
a larger $A$. On $norm(A_0)<=3$, logarithmic derivatives
of $Y$ through order two cost at most $exp(C(H_l L+log A))$.
Indeed their formulas use at most three active $G_i$,
$abs(G_i)>=exp(-2H_l L)/3$ and polynomial factors
in $A,k$. We give the order of choices below.

#pagebreak()
= Rotated cycles

For an initial segment $I=S_l$ or $S$, take its cyclic
order from page four of the #rank. With unit complex
numbers $alpha_i$ and $i'$ the successor put
$
        W=product_(i in I)
          (abs((1+frac(alpha_i v_i,alpha_(i') v_(i')))/2)^2
                       +n^(-4))^(1/2) .
$
The following estimates hold for active labels on
$norm(A_0)<=3$, and for $S$ on all actual lifts in
the parameter box, even with varying strengths there.
With a polynomially bounded $B_0=C_(3)(k)B$, independent
of the phases, we have
$
                  log W<=B_0, quad
             sum_("signs of " I) W^2<=exp(B_0).          quad (9)
$
Indeed $log abs(v_i)$ has variation $O(abs(I)^(2/3)L)$
after truncating the depths at $g$. Each of the at most
three remaining labels adds $O(M_0 L)$ by (3) or the active
cutoff. After cutting one edge the relative signs are
independent and each relative list costs at most two
choices. For ratio $w$ the two squared factors sum to
$(1+abs(w)^2)/2+2 n^(-4)$. This proves (9) also when
the anchor sign changes, since a common sign has no effect.

As on page five of the #jets, $log W$ and $W^2$ are
plurisubharmonic by the holomorphic tensor product formula.
On active charts the real derivatives of $log W$ of
orders one and two are bounded by $exp(C H_l L)$ using
the floor $n^(-4)$. All phases in any one such function
will be fixed constants.

#pagebreak()
= Packets of signs

We use the following specifications, called packets.
Initially we ask for all ratios $v_i$ positive real.
Thereafter we prescribe disks
$
             abs(v_i-u_i)<=abs(u_i)/8, quad u_i!=0
$
at all indices except at most $D_0=ceil(C_(4)(k) E_*)$
free indices, for a sufficiently large polynomial $C_4$.
A packet can have no constrained indices. For a fixed
actual lift varying only signs of $v_i$ outside $S$,
it contains at most $2^(D_0)$ sign choices.

For each packet there is a list of at most $exp(pol(k) E_*)$
sets of phases on $S$ such that for every actual lift in
the packet, *one* choice gives $W>=1/2$ on $S$ and on
every $S_l$ with the corresponding phases. To see this,
take a mesh of diameter $exp(-C M_0 L)$ on $norm(z)<=R$,
with $C$ sufficiently large. By (3) on the fixed set,
values of each $G_i$ there in an occupied box differ
relatively by at most $n^(-3)/100$. Local square roots
therefore differ relatively by at most $n^(-3)$ on the
same signs. Each prescribed disk selects at most one
sign within the box. At the free labels in $S$ split
into at most $2^(D_0)$ lists.

For each occupied group rotate the ratios at a representative
to the positive axis. Elsewhere in it, the angle in
each edge ratio has absolute value at most $4n^(-3)$.
The modulus of the half-sum is at least the geometric
mean of the two moduli times the cosine of half the
angle, by squaring. The geometric means telescope and
the product of cosines exceeds $1/2$. Initially the
unrotated detector suffices by the same calculation.

#pagebreak()
= What we need locally

Fix the tier, rounded depths and one input packet.
We construct a continuous nonnegative function on the
actual solutions in $norm(A_0)<1/100$. It is subharmonic
on holomorphic solution branches in the unfrozen strengths
and satisfies the following.

+ It is at least one on the assigned starts (4) with the
  given rounding and packet. These may be complex solutions
  with arbitrary signs.
+ It is at most $exp(pol(k) E_*)$, and its positive set is
  covered by at most that many packets, including conditions
  on active labels. The free allowance $D_0$ does not grow.
+ Its positive set satisfies (8).

Once these claims hold we can change tiers on a raised
level of $Psi$. The input packets of the new constructions
will be the output packets of the old one. The phase list
of page eight is used separately at each such start.
In particular we need no lower bound for a *prescribed*
rotated detector on an enlarged set of active labels.

We next prove the local claims. Use one construction for
each phase choice on page eight at the given input,
requiring initially $W>=1/2$ for the cycle of $S_l$.
Use this same active $W$ throughout its local construction.
The number of these choices is included in the stated
bounds. For clarity put
$
                    H=H_l L, quad
          F=sum_(i in S_l) q_i C_i/v_i^3
$
with $f$ its first three components. On $norm(A_0)<=3$
the active branches have charts of radius $exp(-C H)$.
Indeed all the reciprocal bounds there follow from $A_0$.
In these charts the components of $F$ have size at most
$exp(C H)$, so Taylor coefficients of degree $j$ cost
at most $exp(C(j+1)H)$.

#pagebreak()
= Jets at complex starts

Use one of these lists $u$ of at most six scalar functions,
with distinct inactive indices where indicated,
$
     F, quad (G_i,d_i times f), quad (G_i,G_j) .           quad (10)
$
The second and third lists are for one and two contacts.
There are $K=pol(k)$ and $Q=10^6 (K+2)^2$ such that for
the appropriate list at a start, in some orthonormal real
frame with coordinates $(y_1,y_2,t)$, the Taylor matrix of
$
             w^beta u_(a)(y+w,t), quad abs(beta)<=Q
$
through degree $Q$ in the two variables $w$ has a minor
$chi$ of size $N_Q-K$, $N_Q=binom(Q+2,2)$, with
$
                       abs(chi)>=exp(-pol(k) H).
$
For the last two choices we require the indicated $G_i$
to have modulus at most $exp(-C_(5)(k) H)$ for a sufficiently
large polynomial $C_5$. No other condition is imposed.
Here $t$ is the curve coordinate, unrelated to the depths
$t_i$.

For the first list use pages twenty-seven and twenty-eight
of the #cp, taking the geometric parameter a large absolute
multiple of $L$ and the chart parameter the corresponding
multiple of $H$. Take $C$ in (1) sufficiently large before
using this result. If fewer than $k$ labels are active
use all of them as large. For the last two lists use
pages eleven to thirteen of the #jets. That interpolation
requires only the anchor strength from below, (1) for
terms after $k$, and the active chart bound, as detailed
on page six of the #dep.

#pagebreak()
= Sizes and choices

For a common order in (10) take the contact argument’s
order parameter $a=(C(k+5))^49$ for a sufficiently large
absolute integer $C$, and set $K=binom(2a+6,2)$ for all
three lists. The contact
interpolation still uses only the first $k$ labels and
at most three more, so its strength threshold is unchanged.
The construction of the minors with this larger parameter
costs $pol(k) H$ in the negative logarithm. For the first
list take a smaller subminor if necessary. Expanding
by the desired rows costs $exp(pol(k) H)$ by the chart
bounds. A polynomial-size net of frames suffices by
page twenty-six of the #cp. All frame, index, minor and
row choices together cost $exp(pol(k)L)$.

Use three successive parameters $T_j=Z_(j)(k)H$, $j=0,1,2$.
Take the polynomial $Z_0$ large enough for the jet and translation estimates
below, and $Z_(j+1)$ sufficiently large compared with
$Q Z_j$. Then choose the polynomially bounded integer $A$
large compared with $Q Z_2$ for (5) and the contact arguments
below.

There is no feedback through the chart bounds. For example
one can take the $Z_j$ to be successively large fixed
powers of $C(k+2)$, then $A$ a fixed large multiple of
$(k+2)Q Z_2$. Then $M_0,Lambda,M$ are bounded by fixed
powers of $A$ times absolute constants. Their logarithms
in derivative estimates are absorbed by an absolute
multiple of $L+log A$, negligible compared to $T_0$.
Only $log A$ enters these extra estimates. One can
increase the first power and the common base, taking
the other powers in a fixed progression.

#pagebreak()
= Adding the tangent to the profile

At stage $j$ use $T=T_j$. Take the minor and up to two
extra factors $F_a$ specified below, coordinates of
exterior products of $F$ with at most two inactive
columns $C_i$. Use
$
 gamma=abs(c chi product_a F_a)
       (W exp(-B_0))^(T/(R_j B_0))
       (abs(Y)/3)^(T/(R_j M^2 c_l L)),                 quad (11) \
               R_j=10^(6(j+1)).
$
Choose $c>0$ so the first factor is at most one,
$abs(chi)$ and every $abs(F_a)$, with Lipschitz constant
at most one on local charts, at cost $abs(log c)<=pol(k)H$.
All three factors are at most one on $norm(A_0)<=3$.
The logarithm of $gamma$ is plurisubharmonic with value
minus infinity allowed at zeros. At $gamma>=exp(-T)$,
$
     W>=exp(-R_j B_0), quad
            Theta>=-(R_j+1)c_l .                        quad (12)
$
In particular (8) holds with room to spare. At an original
start the two extra powers cost at most $4T/R_j$ in the
negative logarithm by (7) and $W>=1/2$. At a later start
satisfying (12) from the preceding stage they cost at
most $5(R_(j-1)+1) T/R_j$. Both are less than $T/10^4$.

Only the modulus of $Y$ is raised to a real power. Its
logarithmic derivatives are controlled on the entire
region by the formula on page six. In particular the last
two factors and their first two derivatives on smaller
charts cost at most $exp(O(H+log A+log T))$, using (9),
the floor in the cycle and $abs(Y)<=3$.
The product has the Lipschitz bound of this order up to
absolute constants in the exponent.

#pagebreak()
= A stage on a restricted domain

Work on an open part of the actual solutions inside
$norm(A_0)<1/100$ such that
$
                  norm(u)<=exp(-Q T)
                    quad "when" gamma>=exp(-T).         quad (13)
$
Given one packet, cover its starts in that open part
with $gamma>=exp(-T/1000)$. We detail why the construction
on pages sixteen to thirty-four of the #jets works with
the present parameters. A direct mesh will suffice for
area and for launches, since $T<=pol(k)L$.

Recall the two scalar certificates. For $i=1,2$ use
$N<=8 N_Q$ unknown coefficients of a degree $K$ polynomial
$p$ in $w_i$ alone and degree $Q$ multipliers $a_s$ in
both variables. Use identity rows and the rows
$
 exp((Q/2-abs(alpha))T)[w^alpha]
       (p-sum_s a_s u_(s)(y+w,t)), quad abs(alpha)<=Q .
$
Take $H_(i,j,I)$ to be the determinant on $N-1$ selected
rows $I$ followed by extraction of coefficient $p_j$.
Use
$
 B_j=1000(K+1-j)^2 T, quad
    P_i^*=max_(0<=j<=K,I) exp(B_j) abs(H_(i,j,I)), \
 C_0=1000 N Q, quad D=10^4 C_0, quad
             Phi=log(P_1^* P_2^* gamma^D).
$
These $B_j$ are separate from the sign bounds.
We have $1<=P_i^*<=exp(C_0 T)$. At $gamma>=exp(-T)$
a maximizing index is positive, by pages seven and eight
of the #pr. Indeed the image of the jet matrix has
codimension at most $K$, with coefficient inverse cost
at most $exp(2T)$ on the selected columns by the minor.
Use (13) in its constant row.

#pagebreak()
= Candidates

Use bands $b<=Phi<b+T$, $b in T bb(Z)$, $b>=-D T/100$.
These include all assigned starts. Fix choices attaining
the maxima, with indices $j_i,I_i$. Put
$
 h_i=exp(B_(j_i)) H_(i,j_i,I_i), quad
 g_i=exp(B_(j_i)) H_(i,j_i-1,I_i), \
 sigma_i=exp(B_(j_i+1)-B_(j_i)-20T), quad
 Xi=abs(h_1 h_2) gamma^D, \
               d=det frac(partial(g_1,g_2),partial(y_1,y_2)).
$
On the smooth curve $g_1=g_2=0$, $d!=0$ there is a launch
$P$ over the same $t$ on the same local active branches
with
$
  abs(Delta y_i)<=exp(-10T)sigma_i, quad
       Xi>=exp(b-T/4), quad abs(d)>=exp(-D T).           quad (14)
$
A candidate on this curve satisfies $norm(A_0)<=2$ and
$Xi>=exp(b-T)/2$. At any actual solution in the open part
with $Phi<b+4T$ at most one such candidate lies over its
$t$ on the same local branches within $abs(Delta y_i)<=sigma_i$.
Then both differences are below $exp(-5T)sigma_i$ and
$Phi>=b-2T$ at the solution.

These are the translation and contraction estimates on pages
nine to twelve of the #pr. The ordinary coefficient log
bounds on the double polydisks are at most $pol(k)H$ before
forming the weighted rows, with higher Taylor coefficients
of order $s$ costing $O((s+1)H)$. Take $T_0$ to absorb
$10^6 N_Q^3$ times the finite bounds. The only comparison
needed for (11) is across these polydisks with
$gamma>=exp(-T/10)$ at a band point or a candidate.
Its relative variation is below $exp(-500T)$ by page
twelve and $sigma_i<=exp(-1000T)$.

#pagebreak()
= The auxiliary surface

As on pages eighteen to twenty-two of the #jets, use
$E=P'(k)T$ with a sufficiently large polynomial multiplier.
On the curve take the component $Omega$ through $P$ of
$
 V+frac(alpha re t+beta im t,100 R)<b_0, \
 V=norm(A_0)^2+exp(2b-T)/Xi^2+exp(-2 E)/abs(d)^2 ,
$
for suitably chosen real $abs(alpha),abs(beta)<=1$,
$1.2<b_0<1.8$. This has compact closure in the candidate
region by the denominator bounds, and has smooth real
analytic boundary. There is a disk of radius $exp(-pol(k)L)$
in $t$ at $P$ with $V<=1/16$ by (14) and local inversion.
At (14) we used the same active $Y$, whose value changes
by less than $1/1000$ under the displacement since
$norm(A_0)<1/100$ at the actual start.

Harmonic measure at $P$ of $norm(A_0)>=1/2$ on the
boundary is at least $p_0=1/(1000 D)$. Indeed
$log Xi$ is subharmonic and at most $2 C_0 T$ there.
By (14) at least $4p_0$ of the measure has
$log Xi>b-T/3$. By the mean for $log abs(d)$, less
than $p_0$ has $log abs(d)< -E/2$ after choosing the
multiplier in $E$, since the upper bound for $log abs(d)$
is $pol(k) T$ independently of this choice. On the rest
of the good part the last two terms in $V$ are tiny.

Let $G$ be the positive Green function on $Omega$ at $P$.
Take $eta=exp(-C_(6)(k)B)$ for a sufficiently large
polynomial $C_6$.

#pagebreak()
= A boundary and area estimate

At $V<=3$ all curve charts in $t$ have radii at least
$exp(-pol(k)L)$, with uniqueness up to a distance of
this order on one active branch. Moreover $V$, $A_0$ and
the inverse charts have derivative bounds through order
two of $exp(pol(k)L)$. These follow from the cofactors
using $abs(d)>=exp(-E)/2$ and from the lower bound on
$Xi$. For the latter use the individual lower bounds
$exp(-pol(k)L)$ on $abs(h_i)$, the minor and the extra
exterior products. For the two real powers use their
logarithmic derivatives on page twelve. No such lower
bound on the unraised $W$ is required.

Over a box in $z$ of diameter $exp(-pol(k)L)$ with
sufficiently large polynomial, all active branches used
there continue across the box. By (12) at the candidates
and the derivative estimate for $log W$, these branches
have $W>=exp(-pol(k)B)$ at the box center. Thus by (9)
there are at most $exp(pol(k)B)$ such branches. The
same reasoning applies throughout $V<=3$ since the
needed candidate bounds hold there. One chart per used
branch and box covers that part by uniqueness.
Conformal invariance of energy gives
$
               integral_Omega norm(grad A_0)^2<=exp(pol(k)B).
                                                        quad (15)
$
The bound is chosen before $C_6$.

The same chart count permits choosing the boundary tilt
with gradient at least $exp(-pol(k)B)$ in the parameter
$t$. Indeed at a point the chance that both derivatives
and the function minus $b_0$ are smaller than $2 delta$
is $O(R^2 delta^3)$ for independent uniform parameters.
Use a mesh in each chart of step $delta exp(-pol(k)L)$
and then take $delta=exp(-pol(k)B)$ with a sufficiently
large polynomial, exactly as on page twenty of the #jets.

#pagebreak()
= Green critical points and the strip

Consequently
$
              sum_(G>=eta/4) G ord(partial G)<=pol(k) B. quad (16)
$
Indeed the exterior tangent disks at the boundary have
radius at least $exp(-pol(k)B)$ by the gradient and
second derivative bounds. The annulus comparison on
page twenty-one of the #jets gives disks in $t$ inside
$Omega$ disjoint from $P$, of radius $exp(-pol(k)B)$,
at heights $eta/16<=G<=eta/8$. Its hypotheses use only
the chart bounds, the disk at $P$ and
$G<=log(exp(pol(k)L)/norm(Z-Z(P)))$ for the active
coordinates $Z=(z,(v_i)_(i in S_l))$, by disk comparison.
Apply Jensen to $log abs(2 partial G(X))-G$ on a regular
level in that band, with $X$ the holomorphic tangent of
signed derivative minors so $X t=d$. The upper bound
there is $pol(k)B$ by harmonic derivative estimates.
The lower bound at $P$ after removal is $-pol(k)L$
by (14) and comparison to a disk in $t$. This gives (16).

Drop at the launch the inactive labels with
$abs(G_(i)(P))<exp(-g L)$, at most three. For each other
inactive label put $u_i=log(exp(C L)/abs(G_i))$ positive.
Then
$
 sum_Omega G ord(G_i)<=C L, quad
 integral_(T/8<u_i<T/4) G norm(grad u_i)^2<=C T L.
                                                        quad (17)
$
These are the Jensen and energy estimates of page
twenty-five of the #jets. They use $u_(i)(P)<=C L$.
Include those zeros and the critical points of $G$ as
forbidden points. Their total Green-weighted multiplicity
above $eta/4$ is $O(n L)+pol(k)B$.

#pagebreak()
= Selecting the trajectory

Use the flat coordinate $s=G$ and a conjugate of $-G$ as
angle, as in the #green. For the trajectory $X_s$ from
$P$ at a uniform angle use width
$
 w(s)=frac(1,100)min(1,s,"flat distance to forbidden points").
$
With $s_0$ a regular level between $eta$ and $2eta$ and
$S_*=C L$ sufficiently large, we can select the angle so
$
 norm(A_(0)(X_(s_0)))>=1/3, quad
       integral_(s_0)^(S_*+2) frac(dif s,w(s))<=pol(k)E_* .
                                                        quad (18)
$
Indeed by (15) the expected squared motion of $A_0$ from
the boundary to $s_0$ costs at most $2eta exp(pol(k)B)$.
Thus the first event has probability at least $p_0/2$.
The expected integral is $pol(k)E_*$ by (16), (17) and
the flat area estimate on page seventeen of the #pr.
Sum $O(1+r+sqrt(r N_r))$ over $pol(k)B$ dyadic bands at
height $r$, where $N_r$ counts forbidden multiplicities
between heights $r/2$ and $3r$. Use Cauchy–Schwarz.

Drop also each remaining inactive index reaching
$u_i>=T/4$ anywhere on this trajectory segment.
At most three already exceed $T/8$ at its upper end.
For others charge $8/T$ times the variation inside
the band in (17). As on page twenty-six of the #jets,
the expected number dropped is at most
$
                6+pol(k) sqrt(n L B/T).
$
Indeed the derivative factor squared in Cauchy–Schwarz
is $O(n T L)$, and the second integral costs
$3 integral_(s_0)^(S_*+2) dif s/s<=pol(k)B$ since at most
three labels occupy the band at any point. This uses
$T>=C(g+1)L$.

#pagebreak()
= Signs on a curve

Exclude trajectories meeting level circles shorter than
$exp(-pol(k)B)$, taking the polynomial large after
$C_6$. The same flat estimate gives cost at most $p_0/8$
in probability by (16). Markov with failure probability
$p_0/8$ each for the two expected costs gives (18)
and the single allowance $D_0$ for all launches and stages.

Apply the harmonic construction on pages seventeen to
twenty-one and thirty-five of the #pr. In detail the
tested inactive $G_i$ on the strip of width comparable
to $w$ have modulus at least $exp(-T/2)$ by Harnack on
developed disks. On $G>=S_*$ the values differ relatively
from their launch values by less than $1/100$ since
$norm(z-z(P))<=4 R exp(-G)$ by disk comparison. Start
the tested square roots there on the specified signs.
At the lower end $norm(A_0)>=1/5$ by (18) and Harnack.
Thus the terminal harmonic weight, summed over matching
strip copies and joined by maximum to its harmonic
extension from a short arc on the upper part, gives
a continuous nonnegative subharmonic function on
$norm(A_0)<1/6$ on the curve with tested signs adjoined.
Use zero off the selected region there.

The strip loss in the negative logarithm is $pol(k)E_*$
by (18). The circle, multiplicity and upper arc costs
are $pol(k)B$. This gives value at least $exp(-pol(k)E_*)$
on the initial signs on an inverse disk of radius
$exp(-pol(k)L)$ in $t$ about $P$. Indeed the disk at $P$
and Green comparison put a disk of this size inside
$G>S_*+1$, and Harnack on it suffices. The supremum is
at most $exp(pol(k) B)$ by strip multiplicity.

#pagebreak()
= Transferring the packets

The positive set on the curve for the tested inactive
signs fits $exp(pol(k)B)$ disk specifications with relative
radii $1/20$. Indeed on each of the developed strip
disks the logarithmic derivative bound is $O(T/w)$
on the portion needed, by Harnack and the positive
harmonic derivative bound. Subdivision costs $O(T^2)$
per disk, and the upper part costs one specification.
This is the packet estimate on page twenty-eight of
the #jets. The omitted inactive labels are free.

One needs only $exp(pol(k)E_*)$ representatives for
all launches of a fixed band and choices with one input
packet. Use the mesh of page sixteen, shrinking with a
larger polynomial so that launches in one occupied box
and active branch lie in the initial inverse disk for
*any* such representative. The local uniqueness radius
gives this assertion in the same branch. The branch
count uses (12) and (9). For inactive labels take the union
of the tested lists in that group. Any label tested
somewhere has modulus of $G_i$ at least $exp(-g L)$ there,
so its relative variation in the group is below $1/100$.
This also holds for the displacements in (14).
The input packet therefore admits at most $2^(D_0)$
sign lists on that union after transport to the box
center. Split by those lists, choosing one representative
per occupied list. Its own tested signs cover the
corresponding launches.

As on page thirty-three of the #jets, on $Phi<b+4T$
transfer each representative's test by the unique nearby
candidate on page fourteen, taking zero when absent.
Use the square root near one of the ratio of squared
distances for transport of tested signs. The lower
bound $exp(-T/2)$ dominates displacements and changes
in the squared distances. This leaves packet radii
at most $1/8$.

#pagebreak()
= The local test at a stage

The strict margins at (14) and in the overlap assertion
on page fourteen persist at limits of contributing points.
The projection to $t$ has nonzero derivative, so the
contributing candidate moves holomorphically in the actual
solution coordinates. Its $A_0$ has norm below $1/6$,
using the active displacement and the open part.
Compactness, uniqueness and zero extension therefore
give continuity and subharmonicity on the actual branches.
Here all the active strengths are fixed, and every
candidate uses those same strengths. No variation of
inactive strengths is needed for these assertions.

All positive contributions retain $gamma>=exp(-T)$
at the actual point by the band estimates. Consequently
they satisfy (12). In particular their *active* signs,
too, are covered by $exp(pol(k)B)$ disk lists.
Indeed use the mesh and the active branch count on page
sixteen at the actual lifts with (12), with the same
derivative bounds, taking disks of relative radius
$1/8$. Appending those lists to the inactive packets
retains at most $D_0$ free indices in each output packet.
This step permits moving a previously active label to
the inactive set at the next change.

Sum over representatives and choices and normalize to
at least one on the input packet in the entire band.
Here we use all actual band points, including those
below the original starting threshold for $gamma$.
The supremum and the number of output packets are
at most $M_1=exp(pol(k) E_*)$. Glue the bands by descending
induction as on page twenty-seven of the #pr. Use twice
$M_1$ times the sum of higher tests for the next two
bands on all output packets as background. This dominates
in $b+T<=Phi<b+3T$. Take the maximum below $b+2T$
and use the background alone above. At a zero of $gamma$
the current weight vanishes locally. There are $pol(k)$
bands, with a cost factor at most $1+4 M_1^2$ per step.
This gives the same form of bound throughout the stage,
still requiring (12) on its positive set.

#pagebreak()
= Inactive contacts

It remains to arrange (13) and the starts for these stages.
We spell out this step for an arbitrary complex restart.
Let $J'$ be the inactive indices with $t_i>=g$, at most
three. Write
$
 epsilon=exp(-A H), quad lambda_i=a_i/v_i^3, \
 W_I=(and.big_(i in I) C_i) and F, quad W_emptyset=F ,
$
with a fixed order of exterior products, unrelated to
the phase detector $W$. By (5) and the actual equations,
$
               F=-sum_(i in J') lambda_i C_i
                               +O(exp(C L)epsilon).
$
If $abs(J')>=2$ these columns have least singular value
at least $exp(-C L)$, by pages thirty-seven and
thirty-eight of the #pr. This uses the geometry, with
$g$ sufficiently large, and the actual bound on $z$.
As a result, for $I subset.eq J'$,
$
  abs(lambda_i)<=exp(C L)(norm(W_I)+epsilon)
                    quad (i in J' without I)             quad (15)
$
when $abs(J')>=2$. We make no lower bound on a single
column near its vertex.

For a set $I$ of $j<=2$ inactive labels, take
$T=T_j$, $delta_j=exp(-2Q T_j)$. In addition to the open
restriction on $A_0$, use
$
      t_i>g quad (i in I), quad norm(W_I)<2delta_j .
$
Use the corresponding list in (10) and in (11) take one
coordinate of each $W_(I without {i})$, $i in I$, allowing
all choices. For $j=0$ there are no extra factors.
Whenever $gamma>=exp(-T)$, every such omitted product
has norm at least $exp(-T)$.

#pagebreak()
= Passing from one stage to another

Thus on this part of the stage we have
$
     abs(lambda_i)>=exp(-2T), quad
     abs(G_i)<=(2n epsilon exp(2T))^(2/3) quad (i in I).
                                                        quad (16)
$
Indeed all the terms from $J' without I$ in the omitted
products are negligible by (15), or absent in the
singleton case. The other columns have norm at most
$exp(C L)$. With $A$ large, (16) gives (13), since the
cross product coordinates of the one-contact list are
among the exterior product coordinates up to sign.
Also (16) prevents a positive contribution reaching
$t_i=g$ on the boundary for $i in I$.

At every assigned start with $norm(F)<delta_0$ the
first jet estimate and pages eleven and twelve give
$gamma>=exp(-T_0/1000)$ for some choice. On an exit
$delta_j<=norm(W_I)<2delta_j$ with positive contribution,
some new label in $J' without I$ satisfies
$abs(lambda_i)>=exp(-3Q T_j)$ by the expansion on page
twenty-two. This holds also at an assigned start with
$norm(F)>=delta_0$, beginning with the empty set.
Adjoin that index and repeat at the next threshold if
necessary. At a later stage $j'<=2$ reached with new
$norm(W_(I'))<delta_(j')$ we thus have
$
    norm(W_(I' without {i}))>=exp(-4Q T_(j'-1))
                                      quad (i in I') .
$
Use (15) for the omitted products, or the exit inequality
for a singleton. The strengths of all the retained terms
satisfy the required bounds by (16) or the preceding
selection. In particular the newly activated contacts
satisfy the precision on page ten since $A$ was chosen
large compared with $Q Z_2$ and the jet constants.

#pagebreak()
= Completing a local construction

Choose the largest coordinates of the omitted products.
Their costs fit $T_(j')/10^4$ by the successive choice
of scales. The minor and normalization costs likewise
fit by construction. Use (12) from the exit stage or
the original start estimates in (11). We get
$gamma>=exp(-T_(j')/1000)$ as required for a new start,
including after a skipped stage.

The other possibility is three distinct inactive contacts
with $abs(lambda_i)>=exp(-3Q T_2)$. Use the terminal
balls on pages forty-three and forty-four of the #pr.
The bilinear Gram determinant of the three gradients
bounds inverse costs by $exp(C L)$. There are at most
eight regular centers per triple. On a ball of radius
$exp(-C' Q T_2)$ about such a center meeting the starts,
with the remaining branches fixed, the three omitted
products retain lower bounds $exp(-5Q T_2)$ using
(15) at the start. Here take $C'$ large before choosing
$A$. All other denominators stay bounded below by
$exp(-C L)$. Thus the three moduli $abs(lambda_i)$
remain at least $exp(-6Q T_2)$ at actual solutions by
the expansion of those products. By (5) and inversion
at the center the starts and all such solutions lie in
the inner half. No solution on these branches meets
the boundary.

Use the locally constant indicator as there. Across the
ball $W$ retains the preceding lower bound with a factor
two loss by its logarithmic derivatives, and $Theta$
retains (8) by (12) and its derivatives. For original
starts use (7) and $W>=1/2$. Hence (9) gives at most
$exp(pol(k) B)$ active lists per center. The other
branches outside the triple cost at most $2^(D_0)$ per
input packet by small relative variation. Output packets
can fix every label except the three contacts.

#pagebreak()
= Restarting the construction

Join the stages in reverse order on $norm(A_0)<1/100$.
As on page forty-five of the #pr, use a background of
twice the stage bound times the sum of later weights for
the possible larger sets and all output packets. These
later tests include every start described on the preceding
two pages with the inherited (12) on $W,Theta$ or
the original start bounds. Hence the background dominates
the current test throughout the exit band. Take the maximum
inside and the background alone outside, using (16) on
the other faces. The local assertions on page nine now
follow after summing the initial phase choices. Only
three stage changes are possible.

We finish with a separate induction in $Psi$.
For each prescribed input packet and each integer
$0<=h<=ceil(30 c_0 M_0^2)$ construct a *global* continuous
nonnegative test, subharmonic on local solution branches
in the unfrozen strengths. Require it to be at least
one on that packet when
$
                           Psi>=h/10 .
$
At higher levels beyond this range use zero.
Suppose the result available at $h+1$. For the assigned
starts at level $h$ include all choices of tier satisfying
(4) and all roundings realized there. This needs at most
$exp(pol(k)L)$ choices, since at most three entries are
positive. For each choice having such starts use the local
test on page nine.

Take $M_2=exp(pol(k) E_*)$ bounding all its values and
output packet counts. Form a background of twice $M_2$
times the sum of the global tests at $h+1$ for its output
packets. By (8) and the exit estimate the background
dominates the local test whenever
$1/200<=norm(A_0)<1/100$. This uses the value of the
same global $Psi$ at every lift, including terms for
the currently inactive frozen labels.

#pagebreak()
= A finite family of final detectors

Use the maximum with the background inside the open part,
and the background alone outside. This is continuous and
subharmonic on local branches by agreement in the overlap.
Sum over all the choices. If values and packet counts at
$h+1$ cost $M'$, the new bounds are at most
$
              exp(pol(k)L)(M_2+2 M_2^2 M') .
$
All tests used at a new level are built for a *fixed*
input packet. This induction has only $pol(k)$ levels,
so starting at zero with the positive packet gives
a test $U$ of supremum at most $exp(pol(k) E_*)$ with
positive set covered by that many packets. There is no
requirement that the tier increases between levels.

Apply page eight to those final packets, obtaining a list
$cal(W)$ of at most $exp(pol(k)E_*)$ detectors on $S$.
The choices are fixed throughout the parameter box of
unfrozen strengths. At any actual lift with the frozen
strengths held fixed, change signs of both $a_i,v_i$ at
the unfrozen indices in all ways. Then
$
   sum_("unfrozen signs") U
      <= exp(pol(k) E_*) sum_(W in cal(W)) W^2 .          quad (17)
$
Indeed each output packet admits at most $2^(D_0)$
choices, the value is bounded and a positive contribution
implies some $W>=1/2$. The right side is independent of
the signs changed. The subharmonicity of $U$ was required
only with the frozen strengths held fixed. In particular
a detector at a leaf of this construction need not have
been used to launch that leaf, or any earlier stage.

#pagebreak()
= From signs to isolated equilibria

On the sign-invariant generic open of the #ann there are
at most $C n^3 2^n$ simple lifts, locally holomorphic.
For each fixed final detector the trace bound on page
five of the #jets and (9) give
$
                tr W^2<=2^(n-m_*) exp(pol(k) B)
$
at the frozen strengths and any generic choice of the
others in the box. Indeed use the independent sign average
over the frozen indices, then the right half-annulus
comparison in those strengths between radii $1/n$ and $n$
relative to their original values. The cost is at most
$exp(4)$. The trace is bounded and subharmonic on the
generic part of each slice, with at most finitely many
punctures on slices through generic points.

Now apply (17) on the generic part of the unfrozen box.
The average of the trace over these signs is bounded by
$exp(pol(k) E_*)$ after division by $2^(n-m_*)$.
The same comparison in the unfrozen strengths gives
this bound for the trace at the original strengths.
Every physical root contributes at least one. If all
strengths are frozen the single unrotated detector
already suffices by (9) and the first comparison.

For arbitrary arrays with (1) start with any finite
selection of isolated zeros. Apply #reg for a small
strength perturbation giving at least that many regular
zeros at the same sites. The column bound implies
injectivity and noncollinearity by using the last column
with any three sites. Only one initially nonzero strength
is required, so this includes zero strengths.
A further small perturbation gives affine span and
generic strengths while preserving the regular roots
by local continuation. Here the nonempty Zariski open
meets every open set of real parameters for each such
spanning choice of sites.

#pagebreak()
= Quantifiers and scope

For this passage allow twice $L$ for the geometric and
analytic estimates, sites of norm at most two, and an
initial absolute constant in (1) four times the required
one. Then the column inequalities and (1) persist with
room. Renormalize and reorder after the perturbation.
The ordered absolute strengths vary continuously
under these operations. Choose the polynomial $P_0$ in
(2) larger than $4 A H_3$ for all $k$, using the
polynomial majorants in the construction. Labels outside
that original threshold remain outside the frozen set
at the enlarged parameter, also when their original
strengths vanish. Thus $m_*<=m$ for the perturbed arrays.
The selection was arbitrary, proving (2).

The use of the geometry is substantive. It bounds the
number of exceptional denominators, supplies the complex
jet estimates for every restart and gives the estimates
at three simultaneous contacts. No spacing among
equilibria enters the construction. Condition (1) lets one
recover a Taylor coefficient using few substantial
strengths. It does not require a jump
between the last retained strength and the next one.
For example, with consecutive depths
$D_i=2 C(i-1)L$ one may use $k=1$ even though the
successive *positive depths* have ratios tending to one.
The bound also allows a long intermediate group just
beyond (1), with no restriction on how its magnitudes
are distributed.

The theorem leaves open the polynomial bound and the
unrestricted subexponential question. Arrays with many
substantial strengths can still have very weak labels
below all four tiers. The jet rank at the corresponding
complex restarts is then an additional quantitative
problem. Enlarging $k$ to include all substantial
strengths can lose the saving through $P(k)$, even when
the geometry has a polynomial margin.

#pagebreak()
= Appendix. A weighted depth criterion

With the same conventions as on page one, put
$
  B_k=frac(D_(k+1),k)+sum_(h=1)^(k-1) frac(D_(h+1),h(h+1)),
                  quad 1<=k<=n .
$
Use zero for the empty sum and infinity for $B_k$ if
$D_(k+1)=infinity$. Since $D_1=0$, for finite depths
summation by parts gives
$
             B_k=sum_(h=1)^k frac(D_(h+1)-D_h,h).
$
In particular $B_1=D_2$.

*Extension.* Bound (2) holds under the single condition
$
                        B_k >= C' L                     quad (19)
$
for an absolute constant $C'$, allowing larger absolute
polynomials. The first summand in $B_k$ retains a single
cut as on page one. The rest can add many smaller changes,
even when there is no large jump. For instance if
$
               D_(h+1)>=epsilon frac(h L,log(h+1))
                      quad (1<=h<n)
$
for fixed $epsilon>0$, some bounded $k$ suffices by
divergence of the sum of $1/((h+1)log(h+1))$. In this
example even $m$ in (2) is bounded in terms of $epsilon$.
The corresponding conclusion for $D_(h+1)>=epsilon h L$
also allows arbitrarily small fixed $epsilon$.

We prove the extension by changing the interpolation
step in the jet estimates on page ten. The active set
can contain an arbitrary initial segment of the charges,
including fewer than $k$. All estimates have to hold on
each required complex direction separately.

#pagebreak()
= A scalar selection lemma

From any subset of the labels take complex numbers
$c_i$ in $exp(-F_0 L)<=abs(c_i)<=exp(F_0 L)$ for an
absolute $F_0>=1$. They need not be distinct.
Set
$
       rho=exp(-(F_0+5)L), quad
               d_(i j)=max(rho,abs(c_i-c_j)).
$
Fix any absolute $A_1>=1$. If $C'$ in (19) is sufficiently
large in terms of $F_0,A_1$, we can select at most $k$
of these labels, forming $J_0$, so that
$
       product_(j in J_0) frac(d_(i j),abs(c_j))
            <=exp(D_i/2-A_1 L) quad (i "unselected").     quad (20)
$
This means every unselected label in the given subset.
We need only prove the lemma for finite depths. The
value $D_(n+1)$ may still be infinite.

If there are at most $k$ labels take all of them.
Otherwise put $N=k+1<=n$, and among subsets $R'$ of
size $N$ maximize the positive product
$
       product_(i in R') exp(-D_i/2)
                  product_(i<j, i comma j in R') d_(i j).
$
Use a maximizing $R'$. To prove (20) it suffices to
find $i in R'$ with
$
 V_i=product_(j in R' without {i}) frac(d_(i j),abs(c_j))
                        <=exp(D_i/2-A_1 L).
$
Indeed remove $i$. Comparing with the maximum after
exchanging $i$ for any label outside $R'$ proves all
other required inequalities. We show that failure for
every $i in R'$ imposes an upper bound on $B_k$.

#pagebreak()
= A disk bound from a connected component

Form the polynomial $P(X)=product_(j in R')(1-X/c_j)$.
For $t>0$ let $Omega_t$ be the component containing
zero of $abs(P)<exp(t)$. Suppose $i in R'$ and $c_i in Omega_t$.
Then
$
 frac(rho,abs(c_i)) V_i
       <=max_(abs(X-c_i)<=rho) abs(P(X))<=2 exp(t).     quad (21)
$
For the first inequality take the mean of $log abs(P)$
on the circle. The mean of the logarithm of the distance
to $c_j$ is $log d_(i j)$ even for repeated points,
by the logarithmic mean formula on a circle.

For the second inequality choose $N+1$ points $w_h$
of this connected component with $w_0=c_i$ and
$
        abs(w_h-c_i)=r_h=abs(c_i)h^2/N^2
                        quad (0<=h<=N).
$
All radii occur since zero is also in the component.
In Lagrange interpolation the term indexed by zero
vanishes. The modulus of the basis polynomial for $h>=1$
on the disk in (21) is at most
$
 frac(rho,r_h)
  product_(1<=j<=N,j!=h) frac(r_j+rho,abs(r_h-r_j))
        <= frac(2rho,r_h) exp(2 rho N^2/abs(c_i)).
$
Indeed the product with numerators $r_j$ equals
$2(N!)^2/((N-h)!(N+h)!)<=2$. Also
$sum_(j=1)^N 1/r_j<=2 N^2/abs(c_i)$.
Since $rho N^2/abs(c_i)<=n^(-3)$, summing gives (21).
Thus under failure of the exchange test,
$
               c_i in Omega_t ==> D_i<=2t+C_7 L         quad (22)
$
for an absolute constant depending on $F_0,A_1$.

#pagebreak()
= Area of the polynomial sublevel sets

Write $a(t)$ for the area of $Omega_t$ and $N(t)$ for
the number of its zeros of $P$, with multiplicity. At
each regular level of $u=log abs(P)$, coarea and the
Laplacian of $u$ give
$
 a'(t)=integral_(partial Omega_t) frac(1,norm(grad u)),
 quad integral_(partial Omega_t) norm(grad u)=2 pi N(t).
$
Here the integrals use arc length. The sublevel sets
are bounded, and near any regular level the components
move smoothly by the normalized gradient flow. The
second formula follows also by removing small circular
disks about the zeros and taking the flux there.
In particular $N(t)>0$. Cauchy–Schwarz and the planar
isoperimetric inequality give
$
                        frac(a'(t),a(t))>=frac(2,N(t)).
$
There are only finitely many critical levels since
$P'$ is a nonzero polynomial. The areas are nondecreasing,
so component mergers only help the integrated inequality.

Let $N_(D)(t)$ be the number among all $n$ labels with
$D_i<=2t+C_7 L$. By (22), $N(t)<=N_(D)(t)$, counting
repeated slopes once per label. Thus for $T>1$,
$
  integral_1^T frac(dif t,N_(D)(t))
       <= frac(1,2) log frac(a(T),a(1))
       <= C_8 L+T/N.                                   quad (23)
$
Indeed $Omega_1$ contains the disk of radius
$exp(-F_0 L)/(2N)$ about zero by the product formula.
The entire sublevel at $T$ lies in the disk of radius
$3 exp(F_0 L+T/N)$. This absorbs $log N<=L$.

#pagebreak()
= Summing the depth changes

Each $V_i$ is at most $exp((2F_0+1) N L)$ by construction.
Under failure for all $i in R'$, all $N$ of their
depths are therefore at most $2T$ with
$T=(A_1+2F_0+2)N L$. In particular $D_(k+1)<=2T$.
Put $b=2+C_7 L$. Then
$
 B_k &<= b+sum_(h=1)^k
        frac((D_(h+1)-b)_+-(D_h-b)_+,h) \
     &<= b+2 integral_1^T frac(dif t,N_(D)(t)) <= C_9 L.
$
Indeed the discarded increments total at most $b$,
and in the remaining ranges where
$D_h<2t+C_7 L<D_(h+1)$ the denominator is $h$.
Ties contribute zero to the sum. This contradicts (19)
when $C'>C_9$. It proves (20).

The use of the component containing zero is important.
A root of the polynomial inside a separate small
component need not satisfy (21) with any useful disk
radius. A count of all roots in the entire sublevel
would give no information in (23).

This proof accounts for factors from *all* retained
labels at every omitted point, including factors from
larger slopes of comparable modulus. In particular it
does not assign the cost of a factor solely to previously
processed labels. An additive depth loss $O(h)$ at rank
$h$ would itself cost $O(1+log(k+1))=O(L)$ under the
weights $1/(h(h+1))$. A loss $O(k)$ at every such rank
would not have that property. We use (20) directly.

#pagebreak()
= The interpolation polynomial

Apply the lemma to the active slopes on a complex null
line from pages five to eight of the #cp. Use its notation
locally, in particular
$
 G_(i)(z+t v)=G_(i)(z)(1+c_i t), quad c_1=0, \
 y_i=q_i/v_i^3, quad
 A_i=(z-(z dot z)b_i,z times b_i), \
             B_i=(v-2(z dot v)b_i,v times b_i)
$
for a unit null vector $v$. The slope estimates on those
pages use $norm(z)<=3R$, so at most two indices other
than the anchor have $abs(c_i)<=exp(-a_0 L)$, with
$a_0$ a sufficiently large absolute constant. Among
$a=a_0,4a_0,16a_0$ choose one such that, for
$tau=exp(-a L)$,
$
               abs(c_i)<=tau^4 quad "or" quad abs(c_i)>tau
$
for all active labels. The three excluded half-open bands
are disjoint. Denote the inner class by $I$.

From outside $I$ set aside the at most three labels with
$abs(G_i)<exp(-g L)$. Apply (20) to all other outer
labels. Its hypothesis on the slopes holds for an
absolute $F_0$ using the lower bound $tau$ and the
formula for $c_i$. Let $J$ be $J_0$ together with those
set aside. Take
$
 U(X)=(1+2X sum_(j in J) 1/c_j)
                        product_(j in J)(1-X/c_j)^2 .
$
This has $U(0)=1$, $U'(0)=0$, with degree at most
$2(k+3)+1$ and coefficient sum in absolute value at
most $exp(C(k+1)L)$. Very large slopes among those set
aside cause no difficulty.

#pagebreak()
= Recovering the anchor

For $V=U,X U$ consider the two vector sums
$
 sum_i y_i ((V(c_i)+2c_i V'(c_i))A_i-2 V'(c_i)B_i) .
$
These are the coefficient combinations on page seven of
the #cp, using the coefficients of $V$ on the sequence
of line coefficients divided by $binom(-1/2,j)$ at order $j$.
Every term in $J$ vanishes exactly.

At an outer label omitted by (20), both $abs(V(c_i))$
and $abs(V'(c_i))$ cost at most
$
                     exp(C_(10)L+D_i-2A_1 L).
$
Indeed the product over $J_0$ is bounded by the square
of (20). Differentiating one factor costs at most
$1/rho$ relative to its inflated bound, even at a zero.
The extra linear factor, the three possible extra labels
and their derivatives cost $exp(C L)$ by $abs(c_j)>tau$
and $abs(c_i)<=exp(F_0 L)$. All constants here are
independent of $A_1$. Since $abs(y_i)<=exp(C L-D_i)$
for these omitted terms, their sum can be made smaller
than $exp(-C_(11)L)$ for any desired absolute $C_(11)$
by taking $A_1$ large enough.

On $abs(X)<=tau^4$ we have
$
                abs(U(X)-1)+abs(U'(X))<=C n^2 tau^2 .
$
Indeed the linear coefficient vanishes and the coefficient
of degree $j$ has modulus at most $(4n/tau)^j$ from the
linear factors. Hence on $I$ the two sums differ from
$sum_(i in I)y_i A_i$ and $-2 sum_(i in I)y_i B_i$
respectively by at most
$exp(C L) tau^2 max_(i in I) abs(y_i)$ with $C$
independent of $a_0$.

#pagebreak()
= The resulting jet bounds

The marked class estimate (6) on page six of the #cp
bounds the larger of those reference sums from below by
$exp(-C L) max_(i in I) abs(y_i)$, with $abs(y_1)=1$.
Choose $a_0$ first, then $F_0$, then $A_1$ sufficiently
large for the preceding errors. Thus some Taylor
coefficient of the active six-component list along each
null line through order $2k+8$ has modulus at least
$exp(-C(k+1)L)$. We used the coefficient sum bound
for $V$ and $abs(binom(-1/2,j))>=2^(-j)$.
This gives exactly the input (7) of the #cp with
$k+5$ in place of the number of labels, throughout the
same neighborhoods. The rest of its appendix applies.

For the contact interpolation on pages eleven and twelve
of the #jets use the slopes $beta_i$ there. The inner
class now has at most two labels and its vector columns
are quantitatively independent. Outside this class set
aside the at most three small active denominators and
apply (20) as before. Use just
$product_(j in J)(1-X/beta_j)$, of degree at most $k+3$,
whose value at zero is one. The entire inner sum retains
a lower bound $exp(-C L)$ by the anchor and independence,
regardless of the value at the second label. The omitted
terms cost at most $exp(C L-D_i/2-A_1 L)$ each by (20)
and the contact coefficient bounds there. This supplies
the same required line coefficient. The two-distance
estimate is unchanged.

These are the only uses of the smallness assumption (1).
The interpolation choices prove bounds on the original
jets, with no new choices needed in the sign tests.
Finally (19) has slack in the perturbation argument
after increasing its constant. All finite ordered depths
are continuous there, and a relevant infinite one stays
arbitrarily large. This proves the extension.
