#set document(title: "Depth cuts for signed Coulomb equilibria")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let ag = link("maxwell-annulus.typ")[the annulus comparison]
#let jet = link("maxwell-weighted-jets.typ")[the weighted jet argument]
#let profile = link("maxwell-profile.typ")[the profile construction]
#let green = link("maxwell-green-corridor.typ")[the Green corridor]
#let plane = link("maxwell-complex-planes.typ")[the complex plane estimate]
#let pp = "../proofs/Max/Hypotheses/PolyMax/"
#let reg = link(pp+"Splitting/Strength.lean")[#raw("Strength.regularize_in")]
#let dist = link(pp+"Annulus/Distance.lean")[complex distance bound]
#let tr = math.op("Tr")
#let ord = math.op("ord")
#let grad = math.nabla
#let zz = math.bb("Z")

= A depth sum for signed Coulomb equilibria

Let $n>=4$ and take real sites $p_i$ in the unit ball
of $RR^3$ with arbitrary signed real strengths $q_i$,
not all zero. We count isolated zeros off the sites of
$
                    sum_i q_i frac(x-p_i,norm(x-p_i)^3).
$
Fix $L>=log n$. Assume every four distinct columns among
$
                (1,p_i,norm(p_i)^2), quad (0,0,1)
$
give a matrix of least singular value at least $exp(-L)$.
Write the logarithmic depths and define the statistic $U$ by
$
      D_j=log frac(max_i abs(q_i),abs(q_j)), quad
              U=sum_j frac(L,L+D_j).
$
A zero strength has infinite depth and contributes zero to $U$.

*Theorem.* For every fixed $B>=1$ there is a constant
$C_B$ such that for $U<=B$ the count is at most
$
                           exp(C_B sqrt(n) L). quad (1)
$
In particular this is subexponential for $L=O(log n)$.
For example (1) allows $D_j=(j-1)^2 L$ after ordering,
with successive positive depths having ratios tending
to one. It also allows an arbitrary bounded set of
additional large strengths.

This is a paper result. We use #profile, the jet bounds and
joint energy estimate of #jet and #ag. The main change
is how one treats denominators for a set of retained labels.
Their strengths need no lower bound except at one label.

#pagebreak()
= Two cuts without a consecutive gap

Order the strengths by nonincreasing absolute value, so
$D_1=0$. Write $D_(n+1)=infinity$.

*Two-cut theorem.* There are an absolute constant $C$ and
constants $C_k$ depending only on $k$ with the following
property. For $1<=k<=m<=n$ suppose
$
       D_(k+1)>=C (k+1)L, quad D_(m+1)>=C_k m L . quad (2)
$
Then the count is at most
$
                      exp(C_k sqrt(n m) L). quad (3)
$
No upper bound on $D_m$ is required. In particular, with
$k$ fixed and $L=O(log n)$ this is subexponential whenever
$m=o(frac(n,log^2 n))$. The constants will not be optimized.

To deduce (1), take $K_B$ so large that
$
                   sum_(j=1)^(K_B) frac(1,1+C(j+1))>B.
$
If $n<=K_B$ the first cut is available at $n$.
Otherwise some $k<=K_B$ must satisfy the first inequality
of (2), since each failure at $j$ gives a contribution
exceeding $1/(1+C(j+1))$ at label $j+1$. For each such
$k$ choose $M_(B k)>=k$ with
$
               sum_(j=k)^(M_(B k)) frac(1,1+C_k j)>B.
$
The same argument gives the second cut at an index
$m<=M_(B k)$. Formula (3) implies (1), with constants
depending only on $B$.

The second harmonic sum uses the *linear* dependence on
$m$ in (2). A polynomial of higher degree there would
not suffice. The constructions below keep that distinction
throughout.

#pagebreak()
= Outline of the proof

Freeze at most $m$ labels, called strong. All others are
called weak and their strengths vary on complex annuli.
We need a test on the complex solutions subharmonic on
local solution branches in the weak variables. It must
retain the physical signs at small cost in the sum over
weak signs. We will pay for all strong signs directly.

+ A scalar determinant profile near the strong equations
  leads to an auxiliary complex curve. Two transverse
  equations on it describe the actual solutions to a
  specified precision. The size of the jet matrix in
  this construction depends only on $k$.
+ A high power of a product of strong squared distances
  keeps the whole useful part of the profile away from
  bad denominators, even if some strong charges are
  extremely small. At a real start at most one of those
  factors can be unusually small. In that case we move
  its label to the weak set.
+ The Green argument on the curve selects signs and
  transfers its tests to the actual solutions. We can
  afford to cover strong charts by a direct mesh of
  logarithmic cost $O_(k)(m L)$.
+ As in #profile, extra stages cover visits to weak
  denominator zeros. We check that each new stage inherits
  enough clearance of the *strong* denominators, even
  though we impose no global lower bound on them.

Throughout, bare constants in $O_k$ and constants with
subscript $k$ may depend on $k$ alone and may change
between occurrences. We use $C$ also for varying absolute
constants. The lower bound required in the first cut
will be fixed by the jet input alone. We choose the
constant for the second cut last.

#pagebreak()
= The coordinates and the averaging problem

First assume nonzero strengths and affinely spanning
sites, and use generic strengths as on page twenty-eight
of #profile. Normalize $abs(q_1)=1$. Fix a strong set
$S subset.eq {1,...,m}$ containing label one. Set
$a_i=q_i$ there, and allow
$
             1/(2n)<abs(a_i/q_i)<2n quad (i in.not S).
$
Use all complex lifts
$
  r_i^2=(x-p_i) dot (x-p_i)!=0, quad sum_i a_(i)(x-p_i)/r_i^3=0 .
$
Here dot products are bilinear and norms Hermitian.
In the coordinates of #profile put
$
 b_i=p_i-p_1, quad z=(x-p_1)/r_1^2, quad v_i=r_i/r_1, \
 u_0=z dot z, quad G_i=1-2 b_i dot z+norm(b_i)^2 u_0=v_i^2, \
 d_i=z-u_0 b_i, quad C_i=(d_i,z times b_i), \
 F=sum_(i in S) q_i C_i/v_i^3=-sum_(j in.not S) a_j C_j/v_j^3 .
                                                        quad (4)
$
The first block uses the field equation and the second
its cross product with $z$, since $u_0!=0$ on lifts.
Write $f$ for the first block of $F$.

There is a fixed $R=exp(C L)$ such that
$
                      norm(z)<=R/100
$
on every actual solution. Indeed apply the #dist at
label one as on page thirty of #profile. On the strong
graph $v_i^2=G_i!=0$ for $i in S$, $v_1=1$, we use
$z$ as local coordinates and *only* $A_0=z/R$ for the
spatial cutoff. All functions in (4) on the strong side
make sense also at $u_0=0$. We ask for no other estimate
on actual solutions outside the support of our tests.

#pagebreak()
= Starts and the jet input

Throughout $norm(z)<=3R$ at most three $G_i$ have
modulus below $tau=exp(-C_5 L)$, for a sufficiently large
fixed constant. Use the null projection estimate with
the four-column assumption as in #profile. The sites
are separated by $exp(-C L)$ using this same margin.

Suppose for the moment $abs(G_i)>=exp(-H)$ on $S$,
where $H>=L$. In real orthonormal coordinates $(y_1,y_2,t)$
use Taylor coefficients in the two $y$ variables with
$t$ fixed. There are $K=K(k)$ and
$
              Q=10^6 (K+2)^2, quad N_Q=binom(Q+2,2)
$
for which the matrix with rows through degree $Q$ and
columns the Taylor expansions of
$
      w^alpha u_(l)(y+w,t), quad abs(alpha)<=Q ,
$
has an $(N_Q-K)$-row minor $chi$ of modulus at least
$exp(-C_k H)$ for some frame, in the following cases.

+ At a real positive start, meaning the ordinary positive
  distance ratios, use $u=f$.
+ At a complex point over any strong signs, if a weak
  label $i$ satisfies $abs(G_i)<=exp(-C'_k H)$, use
  $u=(G_i,d_i times f)$. If two weak labels $i,j$ satisfy
  that bound, use $u=(G_i,G_j)$.

These are pages six to thirteen of #jet. To specify the
input, take its order parameter $4(k+10)$ and
$K=binom(8(k+10)+6,2)$. The frame choices can be restricted
to a finite list depending only on $k$ at cost two in
the lower bound by the rotation argument there. We
explain why the hypotheses used there are available.

#pagebreak()
= No strong lower bound is needed for these jets

At a real start choose a complex null direction retaining
all projected site differences as on page six of #jet.
On that line write $G_(i)(s)=G_(i)(0)(1+c_i s)$. For $i!=1$
one can achieve $abs(c_i)>=exp(-C L)$. In the interpolation
polynomial
$
                   X product_(i in I without {1})(1-X/c_i)^2
$
retain the strong labels among the first $k$ and the
at most one extra label with $abs(G_i)<tau$. This
isolates the contribution of the first label, of magnitude
bounded below by a constant. All omitted contributions
together cost at most $exp(C(k+1)L)$ times the largest
omitted strength, using $n<=exp(L)$. Thus the first
cut in (2) suffices. In the subsequent real rescaling,
$H$ is needed only for lower bounds on $abs(G_i)$,
hence for analytic and chart bounds.

At a complex contact one instead works on a null generator
of $G_j=0$ for a weak label $j$. Retain up to three extra
strong labels with small $abs(G_i)$ as on page twelve of
#jet. The class of slopes near zero includes the first
label and contains at most two, with their two vector
coefficients quantitatively independent when both occur.
Only $abs(q_1)=1$ is used from below. The other contributions
are again killed by interpolation or absorbed by the first
cut. Thus the contact minors there use $H$ in the same
way, and the two-distance minor uses no strengths.
In particular the constants do not depend on $m$, even
after removing a label among the first $k$ other than
the first. Equivalently use fewer retained labels in the
same interpolations.

For the ordinary start one can also allow arbitrary complex
points by using all six components and the larger order
on pages twenty-seven and twenty-eight of #plane. We
will use just the stated jet input.

#pagebreak()
= Strong clearance inside one profile

For $i in S$ fix $C_6$ absolute such that on
$norm(z)<=3R$ the quantities $exp(-C_6 L) abs(G_i)$
are at most $1/2$. Set
$
      P=product_(i in S) (exp(-C_6 L) G_i), quad
                      s=-log abs(P).
$
Thus $s>=0$ and
$
             abs(G_i)>=exp(-s) quad (i in S).
$
Use a stage with scale $T>=C_k m L$, a fixed frame,
one of the lists on page five and a minor $chi$. Take up to
two additional holomorphic factors $F_l$, each a component
of an exterior product of $F$ with at most two weak
columns $C_i$. Set
$
              gamma=exp(-C'_k m L) P^a chi product_l F_l
                                                        quad (5)
$
with $a$ a positive integer depending only on $k$.

We give estimates uniform in all these choices. The local
strong branches extend on a ball of radius $exp(-C(L+s))$
since $abs(G_i)>=exp(-s)$ and the quadratic coefficients
are bounded. Cauchy gives bounds $exp(C_(k) (L+s))$ for the
functions of the list, for their Taylor coefficients through
order $Q+3$, and for the factors in (5) and their first two
derivatives, before multiplying by $P^a$. Taking $a$ large
and then $C'_k$ large gives
$
    abs(gamma)<=min(1,abs(chi),min_l abs(F_l)) exp(-a s/2),
           quad norm(D gamma)<=1 . quad (6)
$
Omit the last minimum if empty. Indeed logarithmic
derivatives of $P$ cost at most $exp(C(L+s))$ by summing
the individual bounds. We can enlarge $a$ as required
below, then fix $C'_k$ for that choice.

#pagebreak()
= The cut applies to the whole superlevel

Use the row determinants on pages seven and eight of
#profile, with this $Q$ and $T$. To recall them, for
$i=1,2$ take a polynomial $p$ of degree at most $K$ in
$w_i$ alone and polynomials $a_l$ of degree at most $Q$
in $w$. On these $N<=8 N_Q$ unknown coefficients take
identity rows and the rows
$
    exp((Q/2-abs(alpha)) T) [w^alpha]
     (p-sum_l a_l u_(l)(y+w,t)), quad abs(alpha)<=Q .
$
Use the determinant $H_(i j I)$ of $N-1$ chosen rows $I$
followed by extraction of the coefficient $p_j$. Write
$
 B_j=1000(K+1-j)^2 T, quad
 P_i^*=max_(j,I) exp(B_j) abs(H_(i j I)), \
 Phi=log(P_1^* P_2^* abs(gamma)^D),
    quad C_0=1000 N Q, quad D=10^4 C_0 .
$
Take $0<=j<=K$ and allow minus infinity at zeros.
These maxima are at least one. On $norm(z)<=3R$,
$
    log P_i^* <= C_0 T/2+C_(k) (L+s)
$
by the entry bounds, since $N$ includes all multiplier
coefficients and the weights contribute at most
$1000(K+1)^2 T$. The constant multiplying $s$ is independent
of $a$. By (6), choosing $a$ sufficiently large, we get
$
              Phi<=2 C_0 T-D a s/4 .
$
Consequently where $Phi>=-D T/20$,
$
             s<=T/a, quad abs(gamma)>=exp(-T/10). quad (7)
$
For the last bound use $log P_i^*<=C_0 T$ there, by taking
$a$ and the lower multiplier in $T>=C_k m L$ sufficiently
large. All estimates here precede any residual assumption.

#pagebreak()
= Curves for a band

On an open part of the actual solutions suppose
$
    norm(u)<=exp(-Q T) quad "whenever" abs(gamma)>=exp(-T).
                                                        quad (8)
$
Consider one band $b<=Phi<b+T$ with $b in T zz$ and
$b>=-D T/100$ and a choice of maximizing indices
$j_i,I_i$. Put
$
   h_i=exp(B_(j_i)) H_(i j_i I_i), quad
   g_i=exp(B_(j_i)) H_(i,j_i-1,I_i), \
   sigma_i=exp(B_(j_i+1)-B_(j_i)-20T), quad
   Xi=h_1 h_2 gamma^D, quad
             d=det frac(partial(g_1,g_2),partial(y_1,y_2)).
$
As on pages seven to twelve of #profile, $j_i>0$ and
on the smooth curve
$
                          g_1=g_2=0, quad d!=0
$
there is a launch point $P_0$ over the same $t$ on the
same local strong branches with
$
     abs(Delta y_i)<=exp(-10T)sigma_i, quad
               abs(Xi)>=exp(b-T/4), quad abs(d)>=exp(-D T).
                                                        quad (9)
$
Call a point of this curve with $norm(z)<=2R$ and
$abs(Xi)>=exp(b-T)/2$ a candidate.

Also, for any actual solution in the open part with
$Phi<b+4T$, there is at most one candidate at that same
$t$ on the same local strong branches within
$abs(Delta y_i)<=sigma_i$. If one exists both distances
are below $exp(-5T)sigma_i$ and $Phi>=b-2T$ at the actual
point. The candidate is defined by the previously fixed
indices, even when they no longer maximize the profile
at the actual point.

#pagebreak()
= Checking the local hypotheses

Here are details verifying that those applications of
#profile only use local bounds.

+ At the band point and every candidate (7) holds, since
  $Phi>=log abs(Xi)$ in the latter case. The branch extends
  over the required double polydisks. On them
  $s<=2T/a$ by the logarithmic derivative bound on a
  smaller chart, since $sigma_i<=exp(-1000 T)$.
  This works also for any actual point near a candidate,
  starting at the candidate. The comparison of branches
  is by this extension.
+ The logarithms of all required coefficient and chart
  costs there are at most $C_(k) (L+2T/a)$ before forming
  the weighted determinant rows. Take $a$, and the
  multiplier of $m L$ for $T$, sufficiently large that
  $10^6 N_Q^3$ times these bounds are smaller than $T$.
  Higher Taylor coefficients of degree $j$ cost at most
  $exp(C(j+1)(L+2T/a))$, by the same Cauchy bound on a
  chart of radius $exp(-C(L+2T/a))$.
+ In particular (6), (7) give a minor of modulus at least
  $exp(-T/10)$ at each band point. The coefficient-space
  argument on page eight there uses this minor and (8)
  to rule out a maximizing constant term. The translation
  estimates on pages nine and ten there now apply throughout
  the indicated displacements. For $gamma$ only its lower
  bound at one end and the derivative bound (6) are used.
  Thus contraction gives (9) and the stated uniqueness
  with strict margins as on pages eleven and twelve.

This is the reason for using a high power in (5). Using
only a cutoff saying $abs(G_i)>=exp(-T)$ would not give
the needed small constant in the logarithmic costs.

#pagebreak()
= The surface and the probability of escape

We describe the Green argument with the new scales. All
parameters $T$ used below lie between two sufficiently large
fixed multiples of $m L$ depending only on $k$. On the curve from page nine take the component
containing $P_0$ of
$
           norm((z/R, exp(b-T/2)/Xi, exp(-D_1 T)/d))<b_0,
$
where $D_1$ depends only on $k$ and is sufficiently large.
Use a regular $1<b_0<2$ and call the component $Omega$.
Its closure is compact inside the curve. Indeed it consists
of candidates, hence (7) excludes zeros of the strong
denominators, and $d,Xi$ stay away from zero.
All entries of the defining vector are holomorphic here.
The domain has smooth real analytic boundary.

On a neighborhood of this closure all local chart, function
and first two derivative costs for $g_i,h_i,Xi,d$ are at
most $exp(C_k T)$, by the determinant formulas and (7).
On the part meeting the closure the inverse derivative
for the two equations in $y$ also costs at most $exp(C_k T)$.
As a result at every such point we have a chart in the
parameter $t$ of radius $exp(-C_k T)$, with local uniqueness
in ambient strong coordinates up to this radius after
enlarging the constant. This follows by contraction using
the indicated first and second derivative bounds.
At $P_0$ the defining norm is less than $1/8$ by (9), so
a disk of the same order can be taken inside $Omega$.

The harmonic measure at $P_0$ of $norm(z)>=R/2$ on the
boundary is at least $p_0=1/(1000D)$. Indeed
$log abs(Xi)<=2 C_0 T$ there and its initial value is at
least $b-T/4$. Thus at least $4p_0$ of the measure has
$log abs(Xi)>b-T/3$, by the mean identity. Similarly
$log abs(d)<=C_k T$, with the constant here independent
of $D_1$, and its initial value is at least $-D T$.
The part with $log abs(d)<-D_1 T/2$ therefore costs at
most $p_0$. On the remaining good part the last two
entries are tiny, proving the claim.

#pagebreak()
= The Green estimates

Write $g$ for the positive Green function of $Omega$ at
$P_0$. Take $eta=exp(-C_7 m L)$ with $C_7$ sufficiently
large depending on $k$. We will use
$
 integral_Omega norm(grad(z/R))^2 &<=exp(C_k m L), \
 sum_(g>=eta/4) g ord(partial g) &<=C_k m L. quad (10)
$
The first constant is fixed before $C_7$. In fact a mesh
of size $exp(-C_k T)$ covers $norm(z)<=2R$ with
$exp(C_k m L)$ boxes. Over a used box the strong choices
extend with at most $2^m$ sign lists, by (7) at one point
and the geometric derivative bounds for $G_i$. In each
box and list a single inverse chart from page eleven,
centered at one point of the part used there, covers that
part by local uniqueness. Use boxes sufficiently smaller
than the chart radius. The charts give the first estimate
by the derivative bounds and conformal invariance of energy.

For the second apply page fifteen of #profile with the
defining vector of page eleven here. In detail, use
the holomorphic tangent field $X$ given by signed derivative
minors so $X t=d$. The subharmonic function
$
                       log abs(2 partial g(X))-g
$
extends at the pole with value at least $-C_k T$, by (9)
and $g<=log(4R/abs(t-t(P_0)))$ using disk comparison.
On $eta/16<=g<=eta/8$ the defining vector has margin
at least $c eta$ in its ball by comparison with scalar
disk Green functions on all unit linear projections.
Thus the inverse charts give $t$ disks of radius
$exp(-C_k m L)$ inside $Omega$ at these points. They
can avoid $P_0$ by shrinking the constant radius, by
the initial disk and comparison with its Green function.
The harmonic derivative estimate there bounds the display
above by $C_k m L$. Jensen on a regular level in the
same band gives the second part of (10).

#pagebreak()
= A strip at the required cost

At $P_0$ drop any weak labels with $abs(G_j)<tau$, at most
three. For each remaining weak label put
$
                  u_j=log frac(exp(C L),abs(G_j))
$
with $C$ large, positive on $Omega$ with possible infinite
values, and $u_(j)(P_0)<=C' L$. We have
$
     sum_Omega g ord(G_j)<=C L, quad
     integral_(T/8<u_j<T/4) g norm(grad u_j)^2<=C T L .
                                                        quad (11)
$
These are the Jensen and energy estimates on page
twenty-five of #jet. The second follows by applying
Green's formula to the convex function of $u_j$ with
second derivative the indicator of $[T/8,T/4]$, zero
below the interval. Its growth is bounded by $T u_j$.
Its negative point masses are bounded by $2pi T$
times the corresponding orders in the first estimate.

Use the Green coordinates $(s',theta)$ of #green,
with $s'=g$ and $theta$ a local harmonic conjugate of
$-g$. On the central trajectory $X_(s')$ issued at
uniform angle from the pole take
$
  w(s')=frac(1,100) min(1,s',
      "flat distance to the forbidden set"),
$
for $s_0<=s'<=S_*+2$, with regular $eta<s_0<2eta$ and
$S_*=C_8 L$ a sufficiently large absolute multiple of $L$.
The forbidden set consists of critical points of $g$ and
zeros in (11). A choice of trajectory exists with
$
  norm(z(X_(s_0)))>=R/3, quad
   integral_(s_0)^(S_*+2) frac(dif s',w(s'))
                     <= C_k sqrt(n m) L. quad (12)
$
We detail the costs, including the number of weak signs
that will be dropped.

#pagebreak()
= The joint energy saving

As on pages sixteen and seventeen of #profile, flat length
divided by $2pi$ is the law at each regular level. At the
boundary the law is harmonic measure. The expected squared
change of $z/R$ from the boundary to $s_0$ is at most
$2eta exp(C_k m L)$ by (10) and Cauchy–Schwarz.
The first event in (12) has probability at least $p_0/2$.

By (10) and (11) the Green-weighted forbidden multiplicity
above $eta/4$ is $O_(k)(n L)$. The flat cone estimate on
page seventeen there gives expected integral in (12) at
most $C_k sqrt(n m) L$. Indeed sum the contributions
$O(1+r+sqrt(r N_r))$ on $O_(k)(m L)$ dyadic bands at
height $r$, where $N_r$ counts forbidden multiplicities
between $r/2$ and $3r$, using Cauchy–Schwarz. The same
proof excludes level circles shorter than $exp(-C_k m L)$
at a further cost in probability of at most $p_0/8$,
since the number of level families split at critical
heights is at most $exp(C_k m L)$.

Now drop any further weak label with $u_j>=T/4$ somewhere
on this trajectory. As on page twenty-six of #jet,
at most three start above $T/8$. For the rest charge
each crossing $8/T$ times the integral of $abs(partial_(s') u_j)$
through this band. Cauchy–Schwarz jointly in the label,
uniform angle and height bounds the expected number
dropped, including the initial omissions, by
$
        6+frac(C,T) sqrt(n T L) sqrt(C_k m L)
                              <=C'_k (1+sqrt(n L)).
$
The first square root uses (11). For the second the
integral of $dif s'/s'$ costs $O_(k)(m L)$ since at most
three labels are in the band at a point. Almost every
trajectory misses all forbidden points. Markov at cost
$p_0/8$ each gives (12) and a common omission allowance
$D_0=ceil(C_(k) (1+sqrt(n L)))$.

#pagebreak()
= Harmonic weights and packets

A packet of weak signs specifies disks
$
                  abs(v_j-c_j)<=abs(c_j)/8
$
with $c_j!=0$ except at up to $D_0$ labels left free.
We also allow the initial positive real ratios.

Use pages seventeen to twenty-one and thirty-five of
#profile on the chosen strip. We recall the conclusions
and their scales. On the strip of width comparable to
$w$ about the trajectory the tested $G_j$ have modulus
at least $exp(-T/2)$ by Harnack on the developed disks
of radius $50w$. On $g>=S_*$ they differ from their
launch values by relative error less than $1/100$ since
$norm(z-z(P_0))<=4R exp(-g)$ by disk comparison. Use
the weak signs near the actual launch ratios on this
upper region, continuing to the strip through a short
arc there.

The harmonic terminal weight on the strip, summed over
matching copies and joined with its harmonic test from
that arc by a maximum, is continuous and subharmonic on
the curve with the tested signs adjoined, for
$norm(z)<R/6$. It is zero outside the used part of
$Omega$ there. Indeed the terminal side lies outside
$norm(z)<=R/5$ by (12) and Harnack. The strip cost in
the negative logarithm is $O_(k)(sqrt(n m)L)$ by (12).
The circle cutoff costs $O_(k)(m L)$ for multiplicity
and length of the upper arc. Thus on the initial signs
and the inverse disk of radius $exp(-C_k m L)$ about
$P_0$ the weight is at least
$
                          exp(-C'_k sqrt(n m)L)
$
by comparison with the initial disk Green function and
Harnack. The sign sum at a candidate costs at most
$2^(D_0) exp(C_k m L)$. The positive set is covered
by $exp(C_k m L)$ packets even with radii $abs(c_j)/20$
on the specified labels. Here each developed disk costs
$O(T^2)$ cells by the logarithmic derivative estimate
there, and the upper region needs just one packet.

#pagebreak()
= Transfer with a direct mesh

Fix one input packet, band and determinant choices.
Use the mesh argument of page twelve also for the launch
points, taking the mesh sufficiently fine that each group
lies in the initial disk used on page fifteen for *any*
representative in the group. This costs $exp(C_k m L)$
groups, including strong signs. A label tested at some
launch has $abs(G_j)>=tau$ there. Its values across that
group differ by relative error below $1/100$ by the
derivative bounds and the mesh size. The same holds
for displacement from the actual solution to its launch
by (9). Thus the union of the tested labels in a group
has at most $2^(D_0)$ sign lists after transport to the
box center, by the packet condition. One representative
per such list suffices, as on page thirty-six of #profile.

Transfer a representative's weight to an actual solution
on $Phi<b+4T$ at the nearby candidate of page nine, or
take zero if absent. The tested signs pass from the
solution to the candidate by the near-one square root
of the ratio of their $G_j$ values. Indeed $exp(-T/2)$
dominates the possible variation on the strict margins
of page nine. The uniqueness there and $d!=0$ give
holomorphic motion of contributing candidates and their
signs. The same strict margins hold at limits. There
are no other entrances into the support by compactness
and zero extension, as on pages twenty-five and
twenty-six there. This gives continuity and subharmonicity
on the local solution graphs. The transported packet
radii are within the allowed eighth.

Sum these weights and normalize to be at least one on
the prescribed packet in its band, allowing all choices
of maximizing indices. The sum over weak signs, changing
the corresponding strengths by the same signs, and the
number of output packets both cost at most
$
                        M_*=exp(C_k sqrt(n m)L) . quad (13)
$
Here $m<=n$, and we used $D_0<=C_(k) (1+sqrt(n L))$.
The positive support has $abs(gamma)>=exp(-T)$ by
the candidate comparison, also in the limit.

#pagebreak()
= Joining bands and detecting weak contacts

For the same profile one joins the bands by descending
induction as on page twenty-seven of #profile. For a
prescribed input packet at a band use the weight just
constructed. At each of the next two higher bands take
the already global weights for all its output packets.
Twice $M_*$ times their sum dominates it throughout
$b+T<=Phi<b+3T$. Take the maximum below $b+2T$ and
use this background alone above. This preserves the
support restriction in (6) and subharmonicity on the
open part. There are $O_(k)(1)$ bands. Summing over all
bands and data, the sign sum and packet count therefore
still satisfy (13) with an enlarged constant. This
covers every start with $abs(gamma)>=exp(-T/1000)$,
since $P_i^*>=1$. It also gives the product bound
$
                 a s<=2T quad "on positive support" . quad (14)
$

It remains to specify the open parts where (8) holds.
Use the three stages of pages thirty-seven to forty-five
of #profile. Write $J$ for the weak labels with
$abs(G_i)<=tau$, and put
$
 W_I=(and.big_(i in I) C_i) and F, quad
 lambda_i=a_i/v_i^3, quad epsilon=max_(i in.not S) abs(q_i)
$
using exterior products in fixed order and zero for an
empty maximum. Thus $W_emptyset=F$. We have
$
    F=-sum_(j in J) lambda_j C_j+O(exp(C L)epsilon).
$
If $abs(J)>=2$, the columns of $J$ have least singular
value at least $exp(-C L)$, as proved on pages thirty-seven
and thirty-eight there, using only the column hypothesis
and the $z$ bound. Thus for $I subset.eq J$,
$
 abs(lambda_j)<= exp(C L)(norm(W_I)+epsilon)
                     quad (j in J without I). quad (15)
$
No estimate with a single column near its own vertex
is assumed.

#pagebreak()
= Stage parameters

Assume first there is an assigned set of positive physical
starts for which
$
     s<=S_0 m L, quad epsilon<=exp(-S_1 m L), quad S_0>=1 ,
                                                        quad (16)
$
where $S_0$ depends only on $k$ and $S_1$ is sufficiently
large depending on $S_0,k$. We arrange this below.
Use $T_0,T_1,T_2$ successively sufficiently large multiples
of $m L$, depending only on $k$ and $S_0$, before choosing
$S_1$. Take $T_0$ sufficiently large compared with
$S_0 m L$ and each $T_j$ sufficiently large compared
with $T_(j-1)$. Put
$
                        delta_j=exp(-2Q T_j).
$
For $I$ of size $j<=2$ use the open part
$
        abs(G_i)<tau quad (i in I), quad norm(W_I)<2delta_j .
$
Take as extra factors of (5) one coordinate of each
$W_(I without {i})$ for $i in I$, using all such choices
separately. Use $T=T_j$ and take respectively the lists
$f$, $(G_i,d_i times f)$ and the pair of distances on
page five.

Where $abs(gamma)>=exp(-T)$, each omitted product has
norm at least $exp(-T)$ by (6). This forces
$
   abs(lambda_i)>=exp(-2T), quad
        abs(G_i)<=(2n epsilon exp(2T))^(2/3) quad (i in I).
                                                        quad (17)
$
Indeed in its expansion the other terms from $J without I$
are negligible by (15), or absent for a singleton $J$.
The coefficient of $lambda_i$ has norm at most $exp(C L)$.
Thus (8) holds, since the cross product coordinates
are among those of $W_({i})$ up to sign. Also (17)
keeps positive support away from $abs(G_i)=tau$.

#pagebreak()
= Clearance at the next start

Stage zero covers the starts in its domain by (16) and
page five. Indeed $abs(G_i)>=exp(-s)$ on $S$, so take
$H=L+s$ there. Then a suitable minor and (5) give
$abs(gamma)>=exp(-T_0/1000)$ by choice of $T_0$.

Consider a positive contribution on the band of exit
$delta_j<=norm(W_I)<2delta_j$ from stage $j$. We also
allow a physical start with $norm(F)>=delta_0$, taking
$I$ empty. Some additional label in $J without I$ has
$abs(lambda_i)>=exp(-3Q T_j)$ by the expansion on page
seventeen. Adjoin it. If the new set $I'$ of size
$j'=j+1<=2$ satisfies $norm(W_(I'))<delta_(j')$ we have
$
       norm(W_(I' without {i}))>=exp(-4Q T_j) quad(i in I').
                                                        quad (18)
$
Indeed (17) covered all previous coefficients. Apply
(15) to the omitted products or use the known lower
bound on $norm(F)$ in the singleton case. If instead
$norm(W_(I'))>=delta_(j')$, adjoin another label in the
same way. Every retained coefficient bound in this
induction suffices at the subsequent scale. This gives
(18) at some later stage or reaches all three contacts.
For a skipped stage use $j=j'-1$ in (18) and below.

At (18), $a s<=2T_j$ by (14) at the exit, also after
skipping stages, or by (16) at the initial point. Now
(17) follows for $I'$ directly from (18) and the upper
bound on its product. This supplies the contact precision
on page five with $H=L+s$ after the final choice of
$S_1$. Thus some minor has modulus at least
$exp(-C_(k) (L+s))$. Choose the largest coordinates in (18).
By (5) the total log loss is at most
$
         C'_k m L+a s+C_(k) (L+s)+8Q T_j+O(1) .
$
This is at most $T_(j')/1000$ by construction, proving
the required start condition without any global lower
bound on strong denominators.

#pagebreak()
= The last stage and the trace

At a triple all three coefficients have modulus at least
$exp(-3Q T_2)$. All other distances are automatically
bounded below by $tau$. Thus the terminal argument on
pages forty-three and forty-four of #profile applies
unchanged. The point lies within
$exp(C L)(2n epsilon exp(3Q T_2))^(2/3)$ of a common
exact zero of the three squared distances. This follows
by inverting their derivatives using the bilinear Gram
matrix. There are at most eight regular centers per triple.
In a ball of radius $exp(-C Q T_2)$ there with fixed
remaining branches, the three omitted products stay
large enough to force the three distances so small
that no actual solution reaches the boundary. Here choose
$C$ sufficiently large before increasing $S_1$. The
indicator on those branches is locally constant. It
costs at most $2^(D_0)$ lists per packet per center and
strong branch, by relative variation of the remaining
distances. The triple choices and strong signs still
fit (13).

Join the stages backwards as on page forty-five there.
For each input packet use as background twice the
bound (13) times the sum of later tests for all possible
larger sets and output packets. This dominates the current
weight in the exit band by page nineteen. For these later
tests include the starts satisfying the clearance estimate
of that page. By (17) no other boundary is reached by
positive support. Taking the maximum inside the open part
and the background outside gives a continuous weight
subharmonic on local solution graphs. There are at most
three transitions. Thus (13) remains valid. Include the
positive packet also for initial points skipping stages.

The average trace over weak signs is therefore bounded by
$
                    C n^3 2^(abs(S)) M_* ,
$
since the total number of lifts at generic strengths
is at most $C n^3 2^n$. Apply #ag separately on the weak
annuli of radii $1/n,n$, exactly as on page twenty-eight
of #profile. The comparison costs at most $exp(4)$ and
proves (3) for the assigned starts.

#pagebreak()
= The one possible exceptional label

We finish by arranging (16). At a physical point the
$G_i$ are real and nonnegative. At most one among the
first $m$ can be below $tau$ by separation of the sites
$b_i/norm(b_i)^2$ for $i!=1$. Equivalently, use
$G_i=norm(x-p_i)^2/norm(x-p_1)^2$ and the bounded support.
When $G_i<tau$, the point $x$ is bounded, close to $p_i$
and a distance at least $exp(-C L)$ from every other site.
The equilibrium equation gives
$
                   abs(q_i)<=exp(C L) G_i . quad (19)
$
Indeed the force of each other label has norm at most
$exp(C L)$, and $n<=exp(L)$.

First plan tests for the case where the exceptional
label $i$ is removed from the first $m$. Use one test
per possible $i!=1$. For the remaining strong set the
bound $s<=S_0 m L$ in (16) follows with an absolute
$S_0$, since $abs(G_j)>=tau$ there. Fix the corresponding
$S_1$ as on page eighteen. Choose $E_k$ large enough that
$
                     G_i<exp(-E_k m L)
$
implies $abs(q_i)<=exp(-S_1 m L)$ by (19). At every
such start remove that label, including when it is
one of the first $k$. If there are no such starts the
associated test is unnecessary.

In the remaining case keep all the first $m$ labels.
Now $s<=S'_0 m L$ with $S'_0=C_6+C_5+E_k$. Choose
the new $S'_1$ as in (16). Take the constant in the
second cut larger than both $S_1$ and $S'_1$. This
finishes (16) in both cases without any circular choice.
Each test freezes its own labels and applies its own
trace comparison at the given strengths. Adding the
resulting bounds costs at most $m+1$. If $m=n$, (3)
already follows from the ordinary complex count at
generic strengths.

#pagebreak()
= Singular zeros and the range of the result

To pass to arbitrary strengths and sites satisfying the
assumptions, begin with any finite selection of isolated
physical roots. Noncollinearity and injectivity follow
from the four-column hypothesis. By #reg a perturbation
of strengths supplies at least this many regular roots
at the same sites, with all strengths nonzero. This
requires only one initially nonzero strength. A subsequent
small perturbation gives affine span and generic data
while keeping the regular roots by local continuation.
For genericity at spanning sites use the nonempty
sign-invariant Zariski open of #ag, which meets every
open set of real strength parameters.

For this passage first allow twice the geometric parameter
$L$, so the singular value inequalities have slack.
One may allow sites of norm at most two throughout the
argument, changing only absolute constants. Increase the
two constants in the hypotheses of (2) before the
perturbation, for instance by a factor of four, so that
both depth cuts persist with the parameters needed for
the proof. The sorted magnitudes are continuous, and the
upper bounds for the small magnitudes are strictly
positive, even at originally zero strengths. Rescale the
strengths by their new maximum. The count holds for
the initial selection and hence for all isolated roots.
If one separately allows the identically zero array,
there are no isolated roots and the depth sum is undefined.

The theorem covers integer data with a polynomial margin
after normalization whenever the indicated cuts hold.
It does not require a bound on the largest integer
strength or a power-law distribution of sites beyond
the four-column margin. For example, one can realize
the example on page one with integer magnitudes by
using a dyadic base for $exp(L)$ and clearing a common
denominator. The method does not cover arbitrary signed
data at this margin. In particular $D_j$ proportional
to $(j-1)L$ can give an unbounded depth sum, and the
large constants needed in (2) need not be available.
