#set document(title: "Coulomb counts from transverse jets of a weighted subsystem")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.35pt, lang: "en")
#set par(leading: 0.74em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let green = link("maxwell-green-corridor.typ")[Green corridor argument]
#let prof = link("maxwell-profile.typ")[jet profile estimate]
#let plane = link("maxwell-harmonic-planes.typ")[transverse plane estimate]
#let rank = link("maxwell-weighted-rank.typ")[weighted rank estimate]
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let split = link("../proofs/Max/Hypotheses/PolyMax/Splitting/Strength.lean")[strength regularization]
#let grad = math.nabla
#let ord = math.op("ord")
#let tr = math.op("Tr")
#let dis = math.op("dist")
#let re = math.op("Re")
#let im = math.op("Im")

= A count from a small set of large charges

Let $n>=4$ sites $p_i$ in the real unit ball in three
dimensions have nonzero signed real strengths $q_i$.
Normalize $abs(q_1)=max_i abs(q_i)=1$. Require least singular
value $>=exp(-L)$ for the matrix of every four distinct
columns among
$
              (1,p_i,norm(p_i)^2), quad (0,0,1), quad L>=log n .
$
We count isolated zeros off the sites of the full field
$
                 sum_i q_i (x-p_i)/norm(x-p_i)^3 .
$

*Theorem A.* Let $1<=k<=m<=n$, $h=k+10$, $L<=H<=n L$.
Put $B=m^(2/3)L+H$. There are absolute constants $C$ such
that if
$
  abs(q_s) &>= exp(-H) & quad (s<=m), \
   abs(q_s) &<= exp(-C h L) & quad (k<s<=m), \
   abs(q_j) &<= exp(-C h^56 H) & quad (j>m),
                                                        quad (1)
$
the count is at most
$
                 exp(C h^24 sqrt((n L+h^76 H) B)). quad (2)
$
The powers are convenient upper bounds. There is no
derivative assumption at the zeros. There is no bound
on the spread within the last group.

For instance take $L=A log n$ for fixed $A$, up to
$n^(1/200)$ large charges, intermediate charges of log
depth between $n^(1/100)$ and $n^(1/4)$, and the rest
of log depth at least $n^(3/5)$. Here depth is
$log(1/abs(q_i))$. Both latter groups can have positive
density. We have $h^76 H=O(n^0.63)$ and (2) is
$exp(O(n^(5/6+0.12) log n))$, subexponential.

#pagebreak()
= A conditional result with no small middle group

For a second statement keep $k,m,h,B$ and the geometric
hypotheses above. Use $L<=H<=U<=n L$. Write
$
 b_i=p_i-p_1, quad z=(x-p_1)/norm(x-p_1)^2, \
  G_(i)(z)=1-2 b_i dot z+norm(b_i)^2 z dot z, \
  d_(i)(z)=z-(z dot z)b_i, quad
 f(z)=sum_(s<=m) q_s frac(d_(s)(z),G_(s)(z)^(3/2)).
$
Here $f$ is the normalized field from the first $m$
labels. Use positive real distances. In a Taylor series
use ordinary monomial coefficients including degree zero.

*Theorem B.* Assume only the first line of (1) on these
$m$ strengths. Suppose
$
               abs(q_j)<=exp(-C h^48 n L) quad (j>m).
                                                        quad (3)
$
Count only isolated zeros where some coefficient through
order $k$ of some component of $f$ at $z$ has modulus at
least $exp(-U)$. This count is at most
$
                      exp(C h^58 sqrt(n L B)).         quad (4)
$
In particular, the exponent is sublinear for
$L=O(log n)$, $H<=n^(2/3)$ and $k<=n^(1/400)$.
The test can accept $U=n L$, and requires no lower bound
on any specific derivative. It is a test on the first
$m$ charges at the point of the full equilibrium. It need
not follow from a lower bound for a derivative of the full
field near a very weak pole.

Both statements are paper proofs. We use the earlier
#prof, #plane and #rank. Below we specify the modifications
to those arguments and give the estimates responsible for
the new parameter dependence.

#pagebreak()
= Why two sizes enter

Call the first $m$ labels strong and the rest weak.
The word strong is relative to the cut after $m$.
The parameter $k$ will control a transverse order.
In Theorem A the indices $s<=k$ need include only those
strong strengths which exceed the second threshold of (1).

The #prof controls arbitrary orders by a polynomial in
$m$. We want the main polynomial loss to be in $k$, even
for $m$ proportional to $n$. There are four issues.

+ At physical points, enough derivatives can be recovered
  from a few strengths by interpolation along a complex
  line. For Theorem A we also prove a related bound on the
  complex cone of one extra site.
+ The #rank uses a sign weight on the strong labels. For
  jets it is useful to smooth the weight and use a real
  power inside the profile. We justify a Green function
  estimate even with the resulting nonholomorphic cutoff.
+ The auxiliary curves may have exponential degree in $m$.
  We replace their global degree by Taylor polynomials on
  individual sheets, both for area and for covering the
  starting points of holomorphic continuations.
+ To obtain (1) instead of a gap proportional to $n L$,
  we may have to discard some weak signs. We estimate the
  number discarded by an energy bound summed jointly over
  all labels, using that at most three can be near their
  branch points at a time.

We use $C,c$ for positive absolute constants, possibly
different at each occurrence. The lower thresholds on log
depth in the statements may use any sufficiently large
absolute constants. We first prove both estimates on
generic strengths and spanning sites. The transfer to the
stated data is at the end.

#pagebreak()
= Coordinates and strong signs

On complex solutions use the bilinear dot product and
Hermitian norms. With strengths $a$ use the lift
$
    r_i^2=(x-p_i) dot (x-p_i)!=0, quad
             sum_i a_i (x-p_i)/r_i^3=0 .
$
Set $z=(x-p_1)/r_1^2$, $v_i=r_i/r_1$, so $G_i=v_i^2$.
First allow $1/(2n)<abs(a_i/q_i)<2n$ at all labels.
As on page thirty of the #prof, with suitable
$R_0=exp(C L)$ and $R_1=exp(C' H)$ we have
$
 A_0=(z/R_0,(1/(R_1 G_s))_(s<=m)), quad norm(A_0)<=1/100
                                                        quad (5)
$
on every actual lift. Use the strong graph
$Z=(z,v_2,...,v_m)$ with $v_1=1$ and $v_s^2=G_s!=0$.
On $norm(A_0)<=3$ all $abs(G_i)<=exp(C L)$, and at most
three are below $exp(-C' L)$ by the four-column bound.
Strong branches continue on $z$ balls of radius $exp(-C H)$.
Use $v_s^3$ as denominator in $f$.

Take the cyclic order of the strong labels on page four
of the #rank and put
$
 D_s=frac(1+v_s/v_(s'),2), quad
       W=product_(s<=m) (abs(D_s)^2+n^(-4))^(1/2)
$
with $s'$ the successor. On positive lifts $W>=1$ by the
arithmetic-geometric mean inequality. On the indicated
part of the strong graph,
$
      log W <= C B, quad
      sum_("strong signs") W^2 <= exp(C B) .             quad (6)
$
Indeed the variation of $log abs(v_s)$ around this cycle
is $O(B)$ by (4) there. Cut one edge. On the path each
relative sign list occurs once. The two squared factors
for ratio $v_s/v_(s')=w$ sum to
$(1+abs(w)^2)/2+2n^(-4)$, at most
$(1+2n^(-4))max(1,abs(w)^2)$.

#pagebreak()
= Averaging at the end

The functions $log W$ and $W^2$ are plurisubharmonic,
since $W$ is the norm of the tensor product of the vectors
$(D_s,n^(-2))$. On each strong chart the real derivatives
of $log W$ through order two, excluding order zero, are
bounded by $exp(C H)$. Indeed the derivative estimates for
$v_s$ and their reciprocals cost $exp(C H)$, and the floor
$n^(-4)$ controls each denominator. We also have
$abs(log W)<=C n L$ there on the graph.

By (6) we may use exactly the trace bound of page five
of the #rank. At generic strengths in the box,
$
                   tr W^2 <= 2^(n-m) exp(C B) .          quad (7)
$
The trace sums over all lifts, of which there are at most
$C n^3 2^n$. Sign averaging on the strong variables uses
(6) on each lift. Changing the anchor sign just changes
the common choice for all ratios. The right half-annulus
estimate of the #ann costs at most $exp(4)$, since the
trace is separately subharmonic with bounded removals.

From now on freeze $a_s=q_s$ for $s<=m$. It therefore
suffices to find a continuous nonnegative weight on the
actual lifts, subharmonic on local holomorphic solutions
over the weak box, at least one on selected positive lifts,
such that
$
              sum_("weak signs") "weight" <= M W^2 .     quad (8)
$
Change both $v_j$ and $a_j$ with each weak sign, holding
the strong graph point fixed. Indeed the average trace
over weak signs is then at most $M exp(C B)$ by (7).
The same annulus estimate gives that bound, changing $C$,
at the original strengths. The argument uses a sign-invariant
generic set as in the #ann. This also takes care of $m=n$
directly, by (7). We assume henceforth $m<n$.

#pagebreak()
= Interpolation at a real start

For Theorem A we claim that some Taylor coefficient of
$f$ through order $2k+1$ at any positive physical start
is at least $exp(-C h L)$ in modulus.

Choose $w$ with real and imaginary parts orthogonal of
length one, so $w dot w=0$. On $z+t w$ write
$
   G_(s)(t)=G_(s)(0)(1+t c_s), quad d_(s)(t)=A_s+t B_s .
$
Here the argument zero refers to $t$. For $s!=1$ put
$z_s=b_s/norm(b_s)^2$. Then
$
      c_s=2 w dot (z-z_s)/norm(z-z_s)^2 .
$
By (5) and separation, $norm(z-z_s)<=exp(C L)$. We can
choose $w$ so that all $abs(c_s)>=exp(-C L)$ for $s!=1$.
Indeed a random real two-plane retains at least a fraction
$c/n$ of each of these vectors under projection with
positive probability, by the spherical cap bound and
summation. For $s=1$, $c_1=0$ and $B_1=w$.

Retain $s<=k$, and also one possible strong label with
$G_(s)(0)<exp(-C' L)$, choosing $C'$ large. There is at most
one such label at a real point by separation of the $z_s$
and the lower bound on $norm(b_s)$. For this retained
set $I$ put
$
                      P(X)=X product_(s in I without {1})
                                         (1-X/c_s)^2 .
$
Its coefficient sum is at most $exp(C h L)$ and its
degree is at most $2k+1$. In particular a very large
$abs(c_s)$ for the extra label causes no loss.

#pagebreak()
= Recovering the anchor term

Divide coefficient $j$ of the restricted series of $f$
by $binom(-1/2,j)$. The result is
$
  sum_(s<=m) frac(q_s,v_s^3)
     ((2j+1)c_s^j A_s-2j c_s^(j-1) B_s),
$
where the second summand is zero for $j=0$. This follows
by expanding $(1+t c_s)^(-3/2)$. Thus the combination
with the coefficients of $P$ is
$
 sum_(s<=m) frac(q_s,v_s^3)
   ((P(c_s)+2c_s P'(c_s))A_s - 2P'(c_s) B_s).
$
The retained terms other than the anchor vanish. The
anchor gives $-2 q_1 w$. For all unretained terms
$abs(c_s),abs(v_s)^(-1),norm(A_s),norm(B_s)$ are at most
$exp(C L)$. Their sum has norm at most
$
                  exp(C h L) max_(s in.not I, s<=m) abs(q_s)
$
with zero for an empty maximum. It is smaller than one
by the second line of (1). This proves the claim on page
six since $abs(binom(-1/2,j))>=2^(-j)$, and restricting a
Taylor term to the line costs at most $exp(C(j+1))$.

For unified notation we now take
$
   U=H quad "in Theorem A", quad a=4h .
$
In both theorems we have at real starts of interest
$
         max_(abs(alpha)<=a) norm([w^alpha]f(z+w))
                                    >=exp(-C h U). quad (9)
$
The maximum in (9) now uses three independent variables.
We will use derivatives of orders bounded in terms of
$a$, allowing the number $m$ of strong labels to be
much larger.

#pagebreak()
= The real transverse matrix

Set
$
   K=binom(2a+6,2), quad Q=10^6(K+2)^2, quad
                 N_Q=binom(Q+2,2) .
$
For a list $u$ of functions use the matrix of page two
of the #plane. Its columns are the Taylor coefficients
through order $Q$ in two plane variables $y$ of
$y^beta u_(l)(z+E y)$, $abs(beta)<=Q$, with $E$ a real
orthonormal frame. For the three components of $f$ we
claim there is a frame with a minor $chi$ of size $N_Q-K$
satisfying
$
                       abs(chi)>=exp(-C h^32 U). quad (10)
$
For Theorem B allow the alternative list
$
                 G_i^2 f, quad d_i times f
$
at a weak label $i$ if $G_i<=exp(-C' h^32 U)$ for a
sufficiently large absolute $C'$. Here and below $times$
denotes the cross product.

We explain how pages ten to eighteen of the #plane give
this with (9) replacing the Vandermonde step. In a ball
of radius $exp(-C H)$ the jets of $f$ at any start
through order $a+1$ cost at most $exp(C h H)$, by (5)
and Cauchy. At zero use the harmonic potential
$
                   V(z)=sum_(s<=m) q_s/sqrt(G_(s)(z)) ,
$
related to $f$ by
$
            f=z(V+2z dot grad V)-(z dot z) grad V.
$
If the start lies within $exp(-C_1 h^9 U)$ of zero,
(9) transfers to zero after adjusting its constant.
Some term of $V$ of degree zero through $a-1$ then has
supremum at least $exp(-C h U)$ on the real unit sphere,
using the coefficient bound on page three there.

#pagebreak()
= Keeping the cost in the jet order

Use the scale selection on page fifteen of the #plane
with $a$ in place of the site count and a large constant
times $U$ as its parameter $A$. The required input (9)
there holds since the coefficients just found suffice
and the upper bounds follow by Cauchy. The homogeneous
approximation and rescaling of pages ten to sixteen
therefore hold with log costs $O(h^9 U)$. The approximation
persists for the indicated displacement after choosing
$C_1$ large. The same reasoning at an extra site $z_i$
uses the ordinary potential at $p_i$ and page eighteen
there. Indeed the distance to that center is at most
$exp(C L) sqrt(G_i)$, and inversion, its inverse and
their derivative estimates there cost $exp(C L)$ on fixed
orders. As detailed below, (9) supplies the ordinary
potential coefficient also at that center.

For the ordinary case outside the ball about zero we have
$norm(z)>=exp(-C_1 h^9 U)$. Put $x_0=p_1+z/(z dot z)$.
The strong physical distances and their reciprocals are
at most $exp(C h^9 U)$ by (5). Now
$
     f(z)=-frac(1,sqrt(z dot z)) grad U_(s)(x_0), quad
                 U_(s)(x)=sum_(j<=m) q_j/norm(x-p_j).
$
Thus some term of $U_s$ of degree one through $a$
has sphere norm at least $exp(-C h^10 U)$.
Indeed express the coefficients through degree $a-1$ on
the left by Taylor substitution, using (9) already through
order $a-1$. Each substitution of
a monomial of degree at most $a$ costs $exp(C h^10 U)$
by Cauchy on a ball of radius $exp(-C h^9 U)$ for the
rational inversion and square root factor, and by the
same coefficient bound for forms. At $z_i$ the same
argument costs $exp(C h L)$ after transferring (9) there
by the strong derivative bounds.

#pagebreak()
= From rescaling to the minor

In these last two applications, use the scale selection
with $a$ as the order bound and $A=C h^10 U$ in the
ordinary case, $A=C U$ at $z_i$. The upper estimates on
higher terms follow by Cauchy, absorbing $m<=n<=exp(L)$.
The range for the ordinary harmonic potential excludes
the constant. It gives a degree $d<=a$ and the
rescaling errors on pages fifteen to eighteen there with
absolute log costs at most $C h^19 U$, or $C h^9 U$ at
$z_i$. The latter costs allow the displacement at the
extra site on page eight. For the ordinary gradient list
the homogeneous degree is $d-1<=a$. At the extra site
the middle homogeneous list on page ten there has degree
$d+3$.

More explicitly, at the extra site (9) holds through order
$2k+1$ in Theorem A and $k$ in Theorem B. The transfer and
substitution above only need those orders. Hence $d<=2k+2$
at the extra site and $2(d+3)-1<=2a+5$ already. We use
$K$ unchanged throughout. The rows of degrees $2a+5$
through $Q$ number $N_Q-K$, and the homogeneous lists
on page ten there generate those rows with the required
right inverse. The approximation and determinant estimate
on page twelve there applies. In undoing rescaling the
logarithmic loss is at most
$
                    C (2Q+1) N_Q h^19 U<=C' h^31 U .
$
This proves (10), with room to spare. The argument
only uses the number of strong labels in the Cauchy
bounds. It is absorbed by $exp(C L)$ there.

#pagebreak()
= Complex contacts with many strong labels

For Theorem A we need the following at a complex point
of the strong graph with $norm(A_0)<=1/100$, on any
choice of signs. Use
$
                       delta=exp(-C h^40 H).
$
For one weak label $i$ with $abs(G_i)<=delta$, take
$u=(G_i,d_i times f)$. For two such weak labels use
$u=(G_i,G_j)$. In both cases a frame gives a minor of
the same size with $abs(chi)>=delta$.

For two contacts page twenty-five of the #plane gives
this directly, using $a$ for the order parameter.
For one we adapt its appendix. First put $G_i=0$ and
permit the bounds (5) with fixed larger constants.
Write $z=z_i+t_0 v$ with $v dot v=0$, $norm(v)=1$.
At the vertex take any such vector. Pages twenty and
twenty-one there give on the line $z_i+t v$,
$t=t_0+u$,
$
 d_i times f &= t(1+nu t) S(u), \
       S(u) &= sum_(s<=m) a_s (N times C_s)(1+beta_s u)^(-3/2),
$
where in this paragraph
$
 N=v-2 (b_i dot v)b_i/norm(b_i)^2, quad nu=2 b_i dot v , \
  B_s=b_i-b_s, quad C_s=B_s/norm(B_s)^2, \
  a_s=q_s norm(B_s)^2/(norm(b_i)^2 v_s^3), quad
          beta_s=frac(partial_v G_(s)(z),G_(s)(z)).
$
Here $a_s$ denotes a line coefficient only. We have
$beta_1=0$, $abs(a_1)=1$, and all
$abs(beta_s),abs(a_s)<=exp(C H)$. If
$abs(G_s)>=exp(-C' L)$ the bounds improve to
$exp(C L)$ for $abs(beta_s)$ and $exp(C L) abs(q_s)$
for $abs(a_s)$.

#pagebreak()
= Interpolation on the contact cone

Put $I={s<=m:abs(beta_s)<=exp(-C_* L)}$ for a sufficiently
large fixed constant. Then $abs(I)<=2$, and the columns
$N times C_s$ in $I$ have least singular value at least
$exp(-C L)$. Indeed page twenty-one of the #plane uses
only the geometry and upper bounds here. In detail,
$beta_s=c_s/(1+t_0 c_s)$ with
$c_s=nu+2norm(b_i)^2 N dot C_s$. The denominator has
modulus at most $exp(C L)$. Thus the differences $C_s-C_1$
for $s in I$ have very small pairing with $N$. The
four-column assumption after inversion at $i$ bounds
the area of any triangle of these inverted sites from
below. Since the real and imaginary parts of $N$ are
orthogonal with equal norms, at most two sites occur.
For two, $N$ has substantial component normal to their
linear span, giving the singular value bound there.

Retain $s<=k$ and the at most three strong indices with
$abs(G_s)<exp(-C' L)$ for the cutoff on page four.
Over retained indices outside $I$ take
$
                       P(X)=product_s (1-X/beta_s).
$
Its degree is at most $k+3$ and its coefficient sum is
at most $exp(C h L)$. In
$
                      sum_(s<=m) a_s (N times C_s) P(beta_s)
$
the terms in $I$ have sum of norm at least $exp(-C L)$,
using the anchor and $P(0)=1$. The remaining sum has norm
at most $exp(C h L) max_(k<s<=m) abs(q_s)$ by page eleven.
This is negligible by (1). Some coefficient of $S$
through order $k+3$ therefore has norm at least
$exp(-C h L)$, using $abs(binom(-3/2,j))>=1$.

#pagebreak()
= Contact minors and frames

Apply pages twenty-two through twenty-four of the #plane
with $a$ in place of the order bound and a large multiple
of $H$ as the input scale. The argument for (11) there
uses just the lower coefficient proved on page twelve,
upper coefficient bounds $exp(C(j+1)H)$ by Cauchy,
and the coefficient of the scalar quadratic factor after
translation. Its dominant degree is at most $a+1$.
The triangular construction for $G_i$ on the two null
axes and the vertex comparison thus give the asserted
minor. The small movement to an exact contact and back
is allowed at the precision $delta$ since
$(Q+1)^10=O(h^40)$. This proves both claims of page eleven.
They allow arbitrarily different magnitudes among the
weak strengths, and even very small denominators on
three of the strong labels at the complex point.

At every start we may restrict to a net of frames of
cardinality polynomial in $h$ at the expense of a factor
two in the minor. Indeed a given minor is a polynomial of
degree at most $Q N_Q$ in the frame entries. Along a
rotation circle its derivative is bounded by
$C(Q N_Q)^2$ times its maximum over all frames, by the
Fourier series. Use the net on page thirty-two of the
#prof at a maximizing frame. All minor and row choices
below together cost at most
$
                         exp(C h^9+C L)
$
since the matrices will have $O(h^8)$ rows and columns,
and site choices use at most a fixed power of $n$.

We now give a single version of the profile construction
for the two theorems. The minor estimates will be used
only at starts. The subsequent estimates apply even when
these particular minors would be extremely small on a
different branch.

#pagebreak()
= Scales and stage inputs

Use an order parameter $T$ in the range
$
           C h^44 U <= T <= C' h^52 n L .
$
The constants are chosen in order. In Theorem B take
$T=C h^44 n L$ immediately. In Theorem A there will be
three stages, with
$
        T_0=C h^44 H, quad T_(i+1)=C' h^4 T_i
                                   quad (i=0,1).
$
At each stage take a list $u$ of at most six functions
from pages eight and eleven, in coordinates $(y_1,y_2,t)$
of a selected real frame, and the corresponding minor $chi$.
On an open part of the actual solution family require
$
           norm(u)<=exp(-Q T)
                 quad "whenever" gamma>=exp(-T),       quad (11)
$
where $gamma$ is specified next. We will cover starts in
this open part where
$
                        gamma>=exp(-T/1000).           quad (12)
$
They can be restricted to one given packet, a specification
of weak signs described on page twenty-seven below.

In Theorem B use the entire solution family for each
list. In Theorem A use the domains of pages forty to
forty-five of the #prof, recalled at the end. All
functions and derivatives through order $Q+3$ entering
the lists have bounds $exp(C(Q+1) H)$ on
$norm(A_0)<=3$, by Cauchy on balls of radius
$exp(-C H)$, including the factorial cost since
$log h<=C L$. In particular $chi$ and its first two
derivatives have bounds $exp(C h^12 H)$.

#pagebreak()
= Inserting the strong weight

Choose $C_*$ so that $W_0=W exp(-C_* B)<=1$ throughout
this region. Use
$
     gamma=abs(gamma_0) W_0^(T/(R B)), quad
                gamma_0=c_0 chi product_l F_l.         quad (13)
$
Here $R$ is a large absolute constant, allowed to increase
between stages. The additional factors $F_l$ are as follows.

+ For Theorem B take all weak $G_j$, excluding $G_i$ for
  the alternative list at $i$.
+ For Theorem A take at most two prescribed components
  of the exterior products on page thirty-eight of the
  #prof. These use only strong denominators and have
  bounds through two derivatives $exp(C H)$.

By multiplication take $c_0>0$ small so that $gamma_0$
has modulus at most one, $abs(chi)$ and each $abs(F_l)$,
and first derivatives at most one. We can take
$abs(log c_0)<=C(h^12 H+n L)$ in Theorem B and
$<=C h^12 H$ in Theorem A. The logarithm of $gamma$ is
plurisubharmonic, with value minus infinity at zeros.
The function itself has Lipschitz bound $exp(C H)$ on
sufficiently small charts since $T<=C h^52 n L$. At
$gamma>=exp(-T)$ we have
$
                         W>=exp(-R B).
$
This is the key gain. The cut on a profile of size $T$
only costs a logarithm of order $B$ for the strong signs,
whether $T$ is larger or smaller than $B$.

For Theorem B, (11) follows from the actual equation
$sum_i a_i d_i/v_i^3=0$ as on page four of the #prof.
The alternative list cancels label $i$ or leaves just
a factor $v_i$. Use the final constant in (3) since
$Q T=O(h^48 n L)$.

#pagebreak()
= Scalar equations on the strong graph

For Theorem B, use the alternative list at a real start
if one weak distance satisfies the cutoff of page eight.
All other weak $G_j$ have lower bounds $exp(-C L)$.
Otherwise all have these bounds with at most one exception
bounded below by $exp(-C' h^32 U)$. Thus (10) and the
lower bound $W>=1$ imply (12) on taking $T,R$ sufficiently
large in their stated conventions.

We recall the profile construction on pages seven to
twelve of the #prof. For $i=1,2$ take the coefficients of
a polynomial $p$ in $w_i$ of degree at most $K$ and
polynomials $a_l$ in $w=(w_1,w_2)$ of degrees at most
$Q$. These are formal unknowns, their number $N<=8 N_Q$.
Take identity rows and all rows
$
 exp((Q/2-abs(alpha))T)[w^alpha]
       (p-sum_l a_l u_(l)(y+w,t)) quad (abs(alpha)<=Q).
$
Use $H_(i,j,I)$ for the determinant of $N-1$ selected
rows $I$ followed by extraction of the coefficient $p_j$.
Set
$
 B_j=1000(K+1-j)^2 T, quad
 P_i^*=max_(0<=j<=K,I) exp(B_j) abs(H_(i,j,I)), \
  Phi=log(P_1^* P_2^* gamma^D), quad
 C_0=1000 N Q, quad D=10^4 C_0 .
$
In particular $D=O(h^12)$. We have
$1<=P_i^*<=exp(C_0 T)$ by the determinant bound.
At actual solutions with $gamma>=exp(-T)$ a maximizing
$j$ must be positive. Indeed the jet matrix has codimension
at most $K$ with inverse coefficient cost $exp(2T)$ on
its selected image. Thus some polynomial in $w_i$ alone
is represented, whereas (11) forces its constant term to
be tiny. This is exactly (8) and (9) in the #prof.

#pagebreak()
= Near a selected curve

Use bands $b<=Phi<b+T$, $b$ an integer multiple of $T$
with $b>=-D T/100$, including all starts (12).
Choose maximizing $j_i,I_i$ at a launch. Write
$
 h_i=exp(B_(j_i))H_(i,j_i,I_i), quad
 g_i=exp(B_(j_i))H_(i,j_i-1,I_i), \
  sigma_i=exp(B_(j_i+1)-B_(j_i)-20T), \
  Xi=abs(h_1 h_2) gamma^D, quad
 d=det frac(partial(g_1,g_2),partial(y_1,y_2)).
$
Here $Xi$ is real and nonnegative. On the smooth curve
$
                         g_1=g_2=0, quad d!=0           quad (14)
$
there is a point $P$ over the launch coordinate $t$
on the same local strong branches with
$
 abs(Delta y_i)<=exp(-10T)sigma_i, quad
 Xi(P)>=exp(b-T/4), quad abs(d(P))>=exp(-D T).          quad (15)
$
Call a candidate a point on this curve with
$norm(A_0)<=2$ and $Xi>=exp(b-T)/2$. On an actual
solution in the open part with $Phi<b+4T$, there is
at most one candidate at the same $t$ with
$abs(Delta y_i)<=sigma_i$ for both coordinates and on
the same local strong branches. If one exists both
distances are below $exp(-5T)sigma_i$ and $Phi>=b-2T$.

These are (13) and the overlap criterion on pages eleven
and twelve there. We verify their applicability since we
use a nonholomorphic factor. Within each band or at a
candidate, $gamma>=exp(-T/10)$ by the upper bounds on
$P_i^*$. Its ratio over $2sigma_i$ displacements is within
$exp(-500T)$ of one by page fifteen. This remains within
$exp(-400T)$ after raising to $D$.

#pagebreak()
= Checking precision

All the other estimates for (15) and overlap use only the
holomorphic determinants $h_i,g_i$. Specifically, (10)
and (11) of the #prof use the bounds here through order $Q$
and a Taylor tail estimate. At degree $l>Q$ the latter
costs $exp(C l H)$ before multiplication by a displacement
to power $l-abs(alpha)$. Since $T>=C h^44 H$, the bounds
there hold with the indicated constants. In particular
$T$ absorbs $10^6 N_Q^3$ times the coefficient log costs
$C h^12 H$. The possibly larger log cost of the product
of weak distances on page fifteen never enters the
translation estimate. Thus on the double polydisk
$
 abs(h_(i)(y+Delta y)-h_(i)(y)) <= exp(-15T) P_i^*, \
  abs(g_(i)(y+Delta y)-j_i Delta y_i h_(i)(y))
                      <=exp(-15T)sigma_i P_i^*.
$
At a launch use contraction after rescaling. In the overlap
claim, the lower bound for $Xi$ at the candidate and the
upper cutoff for $Phi$ give $abs(h_(i)(y))>=exp(-7T)P_i^*$
as there. The same contraction proves the strict margins.
In particular every contributing actual lift has
$W>=exp(-R B)$ by (13), including limiting contributions.

Set
$
                  D_1=C_1 h^24, quad E=D_1 T ,
$
with $C_1$ large. We use the domain on (14) given by
$
 V=norm(A_0)^2+exp(2b-T)/Xi^2+exp(-2 E)/abs(d)^2, \
  V+frac(1,100 R_0)(alpha re t+beta im t)<l , \
           quad (16)
$
where $abs(alpha),abs(beta)<=1$ are real and
$1.2<l<1.8$. Use the component $Omega$ containing $P$.
There is a disk about $P$ of radius $exp(-C E)$ in the
coordinate $t$ on this curve with $V<=1/16$, by (15)
and local inversion.

#pagebreak()
= Escape and a regular boundary

The closure of (16) is compact inside the candidate region.
Indeed $norm(A_0)<2$ follows from the quadratic term and
$abs(t)<=R_0 norm(A_0)$. The other two terms give the
required $Xi$ cutoff and $abs(d)>=exp(-E)/2$. All formulas
are real analytic there. The harmonic measure at $P$ of
$norm(A_0)>=1/2$ on a regular boundary is at least
$p_0=1/(1000 D)$. Use page fourteen of the #prof.
The upper bound $2C_0 T$ for $log Xi$, its subharmonicity
and (15) give mass at least $4p_0$ at
$log Xi>b-T/3$. Also $log abs(d)<=C h^12 T$ by the
determinants and their derivatives. Thus the portion
with $log abs(d)<-E/2$ has measure at most $p_0$, taking
$C_1$ large. On the remaining good portion of the
boundary the last two terms of $V$ are tiny and the
linear tilt is harmless.

We need a quantitative boundary estimate, since $1/Xi$
need not be subharmonic. On the part $V<=3$ of (14)
take $t$ disks of radius $exp(-C E)$ with all derivatives
through order two of $V$ and the charts bounded by
$exp(C E)$, using a larger constant if needed.
This follows by cofactors from $abs(d)>=exp(-E)/2$,
the normalized derivative bounds of page fifteen and
the lower bounds on the factors of $Xi$. More explicitly
$gamma>=exp(-T/10)$ here, while $abs(h_i)>=exp(-C h^12 T)$.
Differentiate $log Xi$ on slightly smaller disks. The
logarithmic derivatives of $W$ are controlled on page
five. These arguments also give a uniqueness radius
$exp(-C E)$ in the ambient $z$ variables on each local
strong branch by ordinary quantitative inversion.

#pagebreak()
= Choosing the tilt

The part $V<=3$ is covered by at most $exp(C(E+m+B))$
such charts, using inner halves. Indeed take a mesh of
diameter $exp(-C' E)$ in $z$, with at most $2^m$ strong
sign choices per box. Choosing one point per occupied
box and sign suffices by the uniqueness radius and
the disk radius. No derivative of a near-zero weak
denominator is required here.

Write $V_*$ for the left side of the inequality in (16).
We can choose the parameters so that at the boundary,
in the parameter $t$,
$
             norm(grad V_*)>=delta_*=exp(-C_(2)(E+m+B)).
                                                        quad (17)
$
Indeed take independent uniform parameters in the indicated
ranges. At a fixed point, the probability that
$abs(V_* -l)$ and both partial derivatives are at most
$2delta_*$ is at most $C R_0^2 delta_*^3$, since the two
derivatives determine $alpha,beta$ with scaling
$100R_0$ and the last parameter enters the value with
unit coefficient. Use a mesh of step $delta_* exp(-C E)$
in each chart. Its total cardinality is at most
$delta_*^(-2) exp(C'(E+m+B))$. The derivative bounds of
page nineteen show a failure of (17) would give one of
these events. Taking $C_2$ sufficiently large proves
the assertion. Fix such parameters.

This use of $2^m$ is inexpensive. It enters the logarithm
of a radius in a critical point estimate where a term
of order $m$ is admissible. In the area and covering
estimates below the exponential factor would be too
large, and we will use (6) instead.

#pagebreak()
= The Green function near the cut

Let $g$ denote the positive Green function on $Omega$ with
pole $P$ as in the #green. Take $eta=exp(-C_3 B)$, with
$C_3$ to be chosen large. Points with $eta/16<=g<=eta/8$
admit disks in the $t$ parameter of radius
$
                         exp(-C(E+m+B))
$
inside $Omega$, disjoint from $P$.

Here are details of the lower boundary margin. In the
$t$ chart at each boundary point there is a tangent disk
on the outside of $Omega$ of radius $r=exp(-C(E+m+B))$,
by (17) and the second derivative bound. Indeed place its
center along the outward unit gradient. On the disk the
outward linear component of the displacement is at least
the squared displacement divided by $2r$. Its linear
contribution dominates the quadratic error. Take $r$ so
small that the concentric double disk stays in this chart
and $V_*>1$ throughout that double disk.

On the part of this annulus in $Omega$ we have $g<=C E$.
Indeed each coordinate of $Z$ is bounded by $exp(C H)$
and comparison with its disk gives
$
                   g<=log frac(exp(C H),norm(Z-Z(P))) .
$
Points with $V_*>1$ cannot be within $exp(-C E)$ of $Z(P)$.
For that proximity forces the same strong branches by
the lower bounds on $G_s$, and hence the initial inverse
chart by page nineteen. Comparing on the annulus with
$C E log(abs(t-t_c)/r)$, with $t_c$ its center, now gives
$g<eta/16$ within $c eta r/E$ of the boundary point.
All comparisons use the continued chart, even if other
sheets occur over the same disk.

#pagebreak()
= The critical point cost

A disk centered anywhere in the indicated height band
extends in the chart of page nineteen. If a segment in
it of length at most $c eta r/E$ first meets the boundary,
the same inverse near that point agrees on the segment.
This contradicts page twenty-one. Such short segments
cannot reach $P$ either, by the initial disk in $Omega$
and comparison from below with its Green function.
This proves the disk claim after shrinking the constant.

Use the holomorphic tangent field $cal(X)$ on (14) formed
by the signed maximal minors of the two derivative rows,
so $cal(X) t=d$. As on page fifteen of the #prof we get
$
            sum_(g>=eta/4) g ord(partial g)<=C(E+m+B). quad (18)
$
Indeed $log abs(2 partial g(cal(X)))-g$ is subharmonic
on the surface with a removable value at the pole bounded
below by $-C E$ by (15) and the disk comparison there.
In the height band its upper bound is $C(E+m+B)$ by the
positive harmonic derivative estimate on the disks just
proved and $log abs(d)<=C E$. Apply Jensen at a regular
height between $eta/16$ and $eta/8$ using the Green
function obtained by subtracting that level.

The surface estimates will also need
$
                   integral_Omega norm(grad A_0)^2
                                    <=exp(C B).           quad (19)
$
Here the integral is conformally invariant. Unlike (18),
this cannot be obtained at the desired cost from a mesh
of size $exp(-C E)$. It is important that the bound uses
$B$ even for $E$ much larger than $B$.

#pagebreak()
= Area via a polynomial approximation

Cover the relevant $z$ range by boxes of diameter
$exp(-C_4 B)$ for a large absolute constant. There are
at most $exp(C B)$ boxes. Fix one meeting a candidate and
a base point there. All strong branches extend across
a ball of radius $exp(-C_5 H)$ at that point. Take
$C_4$ large so the box lies inside its inner tenth. On each
used branch $W>=exp(-C B)$ somewhere in the box by (13)
and page seventeen. Hence the same bound holds at the
base point by the derivative bound for $log W$. By (6)
at most $exp(C B)$ strong branches are used.

On a fixed such branch the two holomorphic functions
$g_i$ on that ball have size at most $exp(C E)$,
by the coefficient estimates on page eighteen. On the
concentric half-ball their Taylor polynomials
of degree $C' E$ approximate them, including the first
derivatives, to within $exp(-C'' E)$, with $C''$ as
large as desired by increasing $C'$. Use Cauchy on the
larger ball and geometric summation on complex lines.

Partition (14) in the box according to the largest
modulus of a two-column minor of the derivative matrix.
Project to the missing coordinate. On the corresponding
part of $Omega$ this minor is at least $exp(-E)/2$
because $d$ is one of the minors. Each slope over the
projection has modulus at most one by Cramer's rule.
On a fixed fiber in the box, every intersection on this
part persists as a separate regular root of the two
approximating polynomials on that fiber. In detail the
inverse derivative and second derivative bounds are
$exp(C E)$. Thus disks of radius $exp(-C_6 E)$ about these
roots in the slice are disjoint by local uniqueness.
Take $C_6$ sufficiently large, then $C''$ still larger,
and apply contraction inside those disks. All those disks lie in the half-ball since $E>=C H$.

#pagebreak()
= Valency on the selected part

The chart radius in the approximation on page twenty-three
matters. A box of diameter $exp(-C_4 B)$ may be much smaller
than a contraction disk when $B$ is much larger than $E$.
Approximating on the larger chart costs at most
$exp(C H)$ for differentiation in the Taylor estimate,
and allows continuation past the edges of the box.

The number of regular roots of the two polynomials in
a complex plane is at most $C E^2$ by Bézout, even if
other components are present. This follows also by a
small perturbation of the polynomials preserving any
finite set of regular roots and making intersections
proper. Integrate over the projected coordinate. The
slope bound and the derivative bounds for $A_0$ give the
cost $exp(C H) O(E^2)$ per branch and box, up to the
factor $exp(C L)$ for the area of the projected range.
This proves (19) since $log E<=C B$.

The approximation was used only to bound the multiplicity
of a fixed projection on a selected part of the curve.
Replacing the whole curve and its domain by a polynomial
model is unnecessary. We will use a related construction
to cover the launches, for which we will also need control
of nonvanishing functions on an inverse disk.

Write
$
                         P_*=n L+E .
$
We next construct the paths and estimates for a single
launch. All constants in $O(B)$ below may absorb $log P_*$
and $log h$.

#pagebreak()
= The strip and the discarded labels

Use the Green trajectories from $P$ on $Omega$ with
uniform initial angle. Write $X_s$ for the point at
height $s=g$, with the flat metric of pages sixteen and
seventeen of the #prof. From the weak labels drop at once
those with $abs(G_(j)(P))<exp(-C L)$, at most three.
Always drop the exceptional index in the alternative list
of Theorem B. For each remaining label define
$
                        u_j=log(exp(C' L)/abs(G_j)).
$
These are positive superharmonic with $u_(j)(P)<=C L$,
choosing $C'$ large. As on pages thirty-two to thirty-four
there, Jensen gives
$
     sum_Omega g ord(G_j)<=C L, quad
     integral_(T/8<u_j<T/4) g norm(grad u_j)^2<=C T L .   quad (20)
$
The energy bound follows by applying Green's formula to
a convex function with second derivative the indicator
of that interval, vanishing below it, and bounding the
negative masses by the first estimate times $2 pi T$.

Include all zeros of these $G_j$ in the forbidden set for
the flat strip, along with the critical points of $g$.
For $g>=eta/4$ their total Green-weighted order is
$O(P_*)$ by (18) and (20). Take $s_0$ a regular height between $eta$ and
$2eta$, and $S_*=C_7 L$ with $C_7$ sufficiently large.
Use width
$
     w(s)=frac(1,100) min(1,s,
         "flat distance from " X_s " to the forbidden set").
$
As in (16) of the #prof we may choose the trajectory with
$
 norm(A_(0)(X_(s_0)))>=1/3, quad
     integral_(s_0)^(S_*+2) frac(dif s,w(s))
                          <=C h^12 sqrt(P_* B).           quad (21)
$

#pagebreak()
= Summing the energy over labels

Indeed by (19) the expected squared change of $A_0$ from
the boundary to $s_0$ is $O(eta exp(C B))$. Take $C_3$
large so the first event in (21) has probability at least
$p_0/2$. The expected integral is $O(sqrt(P_* B))$ by
the flat area bound and summing over $O(B)$ dyadic bands
as on page seventeen there. The $O(1/p_0)=O(h^12)$
factor allows failure probability at most $p_0/8$.
Exclude also regular level circles of length below
$exp(-C B)$ for a large constant, costing another $p_0/8$
by the same proof. These estimates apply since $B<=C P_*$
and $S_*=O(B)$.

Drop any further label for which $u_j>=T/4$ somewhere
on the selected central line. The expected number of
these drops before selecting the trajectory is at most
$
                          C+C sqrt(n L B/T).            quad (22)
$
In fact at $S_*+2$ at most three labels already have
$u_j>=T/8$ by the four-column condition. Every other one must cross
$[T/8,T/4]$, so charge $8/T$ times the integral of
$abs(partial_s u_j)$ on that band. Apply Cauchy–Schwarz
jointly in the label, height and uniform angle.
The first squared factor, for the derivatives weighted
by $s$, is $O(n T L)$ by (20), since flat area is
$dif s dif theta$ and the energy is conformally invariant.
The other squared factor is bounded by
$
                 3 integral_(s_0)^(S_*+2) frac(dif s,s)=O(B)
$
since at most three labels at each point have $u_j>=T/8$.
This proves (22). Almost every trajectory avoids zeros,
as in the cited proof.

#pagebreak()
= Harmonic tests and packets

Taking another failure probability $p_0/8$, the number
of omitted weak signs can be bounded by
$
             D_0=ceil(C h^12 (1+sqrt(n L B/T_min))),
$
where $T_min$ is the smallest $T$ being used. This
single budget works across all stages.

Apply pages seventeen to twenty-one and thirty-five of
the #prof. On the strip the tested $u_j$ stay below $T/2$
by Harnack on the developed disks of radius $50w(s)$.
At the upper end, disk comparison gives
$norm(z-z(P))<=C R_0 exp(-g)$. Thus each tested $G_j$
stays within one hundredth in relative error of its
launch value throughout $g>=S_*$. The upper part allows
consistent square roots. The input packet means either
all positive real weak ratios, or conditions
$
                   abs(v_j-c_j)<=abs(c_j)/8
$
for nonzero complex $c_j$ except at up to $D_0$ weak
labels. Labels outside those exceptions are all tested
by the packet, regardless of the signs used by a
particular strip.

We obtain a continuous nonnegative weight over the curve
on $norm(A_0)<1/6$, with the tested weak roots adjoined.
It is subharmonic, supported inside $Omega$ in this
region and zero off the selected part. At one candidate
its sum over all weak signs is at most $2^(D_0)exp(C B)$.
On the chosen signs at $P$ and on a disk of radius
$
                     lambda=exp(-C_8 E)
$
there in the parameter $t$, it is at least
$
                      exp(-C h^12 sqrt(P_* B)).         quad (23)
$
Here $C_8$ can be taken as large as necessary. We check
the change of scales in these conclusions next.

#pagebreak()
= Costs on the strip

The small circle exclusion gives multiplicity at most
$exp(C B)$ for the strip. The end at $s_0$ has
$norm(A_0)>=1/5$ by Harnack, so a terminal harmonic test
as on page eighteen of the #prof is subharmonic after
extension by zero on the part $norm(A_0)<1/6$. Harnack
along the strip costs the exponential of a constant times
the integral in (21). At a regular $S$ between $S_*$
and $S_*+1$ with $w(S)>=exp(-C B)$, use the tent on a
short arc of length at least $exp(-C B)$ in the selected
signs. Its harmonic extension on $g>S$ retains (23) at
the pole by the uniform flat angle distribution. Use the
maximum as there. Comparison with the initial inverse
disk gives $g>S$ on a disk of radius $4lambda$ since
$S_*=O(L)$ and $E>=C L$. Harnack gives (23).

The positive set in the weak ratios is covered by
$exp(C B)$ packets. Indeed each tested $G_j$ is between
$exp(-T)$ and $exp(C L)$ in modulus on the strip. On
each of the developed disks used in the construction
the positive harmonic $u_j$ gives a logarithmic derivative
bound $O(T/w(s))$ on the portion needed, by the disk
estimate. Subdivide the strip pieces as on page
twenty-one there into $O(T^2)$ cells per piece, using
(21) for their number. This permits the smaller packet
radii $abs(c_j)/20$, leaving room for transfer. The
upper part uses just one more packet.

These arguments concern one launch. A direct mesh at
scale $lambda$ for all launches can be too costly.
The following covering estimate is the second place
where the Taylor approximation matters.

#pagebreak()
= Approximating a projection

Fix a list, frame, minor, band and row choices.
In a box and strong branch as on page twenty-three,
consider all launches $P$ in (15) there, including
those from arbitrary complex actual solutions in the open
part. Use a chart of radius $exp(-C H)$ as in the area
proof. On the concentric half-ball approximate
$
                g_1,g_2, quad h_1,h_2, quad gamma_0
$
by Taylor polynomials of degree $C_9 E$ with errors through
order two at most $exp(-C_(10) E)$. We take $C_(10)$ large
and $C_9$ sufficiently large after it. Tildes denote the
approximations. Use the determinant of the approximating
rows for $tilde(d)$, with the same type of precision.
The absolute upper bounds on the larger chart are
$exp(C E)$ by the same estimates as on pages eighteen
and nineteen, with the product of weak factors in
Theorem B bounded by $exp(C n L)$ before normalization.

There is a point $tilde(P)$ of
$
                tilde(g)_1=tilde(g)_2=0, quad tilde(d)!=0
$
over the same $t$ within $exp(-C_(11) E)$ of $P$. Here
$C_(11)$ can be made arbitrarily large by the approximation
choice, by contraction using (15). On the algebraic
curve so defined, retain components meeting such points.
On them consider
$
   tilde(d), quad tilde(h)_i, quad tilde(gamma)_0, quad
                 z_l-2R_0 quad (l=1,2,3).
$
Each is nonzero at every $tilde(P)$ in the box, by
(15) and page nineteen, with modulus at least $exp(-C E)$.
Only holomorphic functions have been approximated.

#pagebreak()
= Inverse disks on the true curve

On each retained projective component use its compact
normalization. As on page twenty-two of the #prof, there
is a set $Sigma$ of at most $exp(C B)$ complex numbers
excluding which inverse branches in $t$ continue over any
disk with all listed functions finite and nonvanishing.
Indeed the sum of the component degrees is $O(E^2)$
by Bézout, since $tilde(d)!=0$ where they were selected.
The finite branch values of $t$ and images of the zeros
and poles in question, including the points at infinity
when their images are finite, number at most a fixed
power of $E$. Use the degree-genus bound by plane
projection and Riemann–Hurwitz as there. Nonconstant
listed functions have valency at most a fixed power of
$E$.

Let $a(t)=min(1,dis(t,Sigma))$ with value one for empty
$Sigma$. At $t_P$ we claim a disk on the original curve
of radius
$
                   r_P=max(4lambda, exp(-C_(12) B)a(t_P))
$
in the parameter $t$, contained in $Omega$ with
$norm(A_0)<1/6$. The first radius holds by construction.
For the second, use the approximating branch through
$tilde(P)$ and page twenty-three of the #prof. There the
logarithmic derivative bound for a nonvanishing function
of valency $l$ on a disk of radius $r$ is $C(l+1)/r$
on the half-disk. This applies to each listed function.
Therefore on the second radius their relative variations
are at most $exp(-C_(13) B)$, by choosing $C_(12)$ large
after $C_(13)$. By the shifted coordinates the spatial
motion is at most $C R_0 exp(-C_(13) B)$.
In particular the branch stays in the interior of our
half-ball, comfortably away from its edge.

#pagebreak()
= Returning from the polynomial model

At each point of that branch the determinant $tilde(d)$
in the $y$ variables has modulus at least $exp(-C E)$,
and the remaining derivative bounds of the approximation
hold there. Contract back to the true curve at the same
$t$, with spatial error at most $exp(-C_(11) E)$, adjusting
constants. The resulting nearby points are holomorphic
in $t$ by uniqueness in disks of radius $exp(-C E)$,
and agree with $P$ at $t_P$. For $d,h_1,h_2,gamma_0$
the relative changes from returning are at most
$exp(-C_(14) E)$ by their lower bounds, taking $C_(11)$
sufficiently large. None of these constants depends on
the degrees of approximation except through the required
error. The bounds for the approximating functions and
their derivatives follow from closeness to the true
ones on the fixed half-ball.

The true spatial motion is now at most
$
        C R_0 exp(-C_(13) B)+2 exp(-C_(11) E).
$
This is small enough that each strong $G_s$ and every
weak $G_j$ tested from this launch changes by less than
$1/100$ in relative value. Indeed the latter have modulus
at least $exp(-C L)$ at the launch. Also the change in
$log W$ is at most the motion times $exp(C H)$. This
remains arbitrarily small even after multiplication by
$D T/(R B)$ since $log(D T)<=C H$. Together with the
preceding relative estimates this keeps $Xi,d$ within
a factor two and $norm(A_0)<1/6$. The linear tilt is
tiny, so (16) holds on the whole disk. The same conclusions
for $4lambda$ follow by shrinking $lambda$ at the start.
This proves the claim, uniformly even if $B$ and $E$
are on very different scales.

#pagebreak()
= Representing launches

Extend the lower bound (23) to the half-disk of radius
$r_P/2$ as on page twenty-four of the #prof.
On the annulus from $lambda$ to $r_P$ use the maximum
with the harmonic interpolation, linear in the logarithm
of radius, from (23) to zero on the continued signs.
The loss factor is $O(1+log(1/lambda))<=exp(C B)$.

Group $a(t_P)$ by dyadic intervals down to $lambda$ and
one last interval below $lambda$. As on that page,
at most $exp(C B)$ boxes in $t$ are needed in which
every relevant half-disk contains the entire box.
Indeed at scale $a_0<=a(t_P)<=2a_0$ use diameter
$exp(-2C_(12) B)a_0$. If $a_0<1/2$, these launches
project within $2a_0$ of $Sigma$, otherwise use
$abs(t_P)<=R_0$. In the last interval use diameter
$lambda/10$ within $lambda$ of $Sigma$. The number of
intervals costs $O(1+E)$.

At the center of each projected box group disk branches
by their true value there. There are at most $C E^2$
such values in each earlier spatial box and strong branch.
Indeed at these centers $abs(d)>=exp(-C E)$ and they
remain in the inner part of the original chart. Apply
the same disjoint contraction and Bézout argument as on
pages twenty-three and twenty-four to this fixed
$t$ fiber. No exclusion of special projection values
is necessary for this last count. The true disks in one
group agree on their overlaps by analytic continuation.
Including spatial boxes and sign choices on page
twenty-three, the number of groups is at most $exp(C B)$.

#pagebreak()
= Passing to the actual lifts

For one input packet, at most $2^(D_0)$ representatives
per group suffice. Indeed form the union of the sets of
labels tested by launches in that group. A label tested
somewhere has its $G_j$ of modulus at least $exp(-C L)$
throughout that projected box on the common branch,
with relative variation at most $1/20$. Every launch
there comes from a displacement as in (15). Thus the
actual weak signs for the union can be transported to
the box center, and on each label specified in the input
packet there is only one possibility by its disk condition,
or by positivity for the initial packet. Split by the
remaining signs on that union. Each representative
covers the corresponding launches by page thirty-two.

Transfer each representative weight on $Phi<b+4T$ as
on pages twenty-five and twenty-six of the #prof. Take
the unique nearby candidate of page seventeen, using zero
where absent, and transport the actual signs for the
tested labels by the square root near one of the ratio
of squared distances. This is legitimate on the support,
since these squared distances on the candidate have
modulus at least $exp(-T)$ and the displacement is much
smaller. The function remains continuous and subharmonic
on local holomorphic solutions. Indeed the candidate on
(14) varies holomorphically with $t$ wherever contributing.
The strict margins on page seventeen also hold on the
closure of the contributing set. Compactness inside the
curve charts and the zero boundary values on the used
portion give continuity and subharmonicity across entrances
into the support.

All contributing weak ratios are covered by the packets of
page twenty-eight, allowing their spare radii for transfer.
At most one extra packet per disk extension is needed.
These assertions apply uniformly on the open part where
(11) holds.

#pagebreak()
= Cost of a stage

Summing representatives and multiplying to restore the
lower bound one, the sum over weak signs and the number
of output packets covering the positive set are both at
most
$
                   M=exp(C h^12 sqrt(P_* B)).
$
Indeed (23) gives the scaling cost. The box, sign and row
counts and the pointwise sign sum before scaling cost
$exp(C(B+D_0+h^9))$, absorbed here. This includes any
fixed number of choices of labels, with at most
polynomially many possibilities in $n$. A positive
contribution requires $gamma>=exp(-T)$ for its own
list, even on the closure of its support.

For a fixed profile extend by descending bands as on page
twenty-seven of the #prof. For each output packet take the
global weights already constructed for the next two bands.
Use $2M$ times their sum as background, which dominates
this band's weight when $b+T<=Phi<b+3T$. Use their maximum
below $b+2T$, and the background above. This retains the
lower bound one for the prescribed starts in this band.
The two formulas agree near the interface by
continuity of $Phi$ there. At a zero of $gamma$ the
current transfer vanishes in a neighborhood.

This argument gives weights on the whole open part of
the stage. If a higher bound is $M'$ the new cost is at
most $M+4M^2 M'$ for either the weak sign sum or the number
of output packets. There are $O(h^12)$ bands. After
summing the initial choices of data the stage cost is
$
                        exp(C h^24 sqrt(P_* B)).        quad (24)
$
Its support still requires $W>=exp(-R B)$ by (13),
including all background bands at this stage.

#pagebreak()
= Theorem B and the domains for Theorem A

In Theorem B, (24) already applies on the entire actual
family. At every positive physical start satisfying (9)
with the indicated order we have (12) by page sixteen.
The strong support bound gives (8) at an additional cost
$exp(C B)$. Since $T=C h^44 n L$,
$
                 P_*<=C h^68 n L .
$
Thus page five gives (4), including the cost of averaging.

For Theorem A we specify the open parts of the stages and
join them using pages thirty-seven to forty-five of the
#prof. We include details so the weight loss and the
powers in (1) are explicit. Put
$
  C_i=(d_i,z times b_i), quad
  F_s=sum_(j<=m) q_j C_j/v_j^3, quad
    W_I=(and.big_(i in I) C_i) and F_s .
$
Here $F_s$ denotes the whole augmented strong field and
$W_I$ is an exterior product, distinct from the scalar
sign weight $W$. Use the usual Hermitian norms on exterior
powers. Call a weak label close if $abs(G_i)<=tau$ for
$tau=exp(-C_(15) L)$ sufficiently small.
Write $S$ for the set of close labels,
$lambda_i=a_i/v_i^3$ on weak labels, and
$epsilon=max_(j>m) abs(q_j)$. As there, $abs(S)<=3$,
and on actual lifts
$
 F_s=-sum_(j in S) lambda_j C_j+O(exp(C L) epsilon).
                                                        quad (25)
$
This uses the cross product of the original normalized
equation with $z$, dividing by $z dot z!=0$ on the actual
lift. The extended expressions have no such denominator.

#pagebreak()
= Requiring individual contacts

If $abs(S)>=2$, the columns $C_j$ for $j in S$ have least
singular value $>=exp(-C L)$ as on pages thirty-seven
and thirty-eight there. Thus for $I subset.eq S$ and
$j in S without I$, (25) gives
$
        abs(lambda_j)<=exp(C L)(norm(W_I)+epsilon).
                                                        quad (26)
$
This follows by applying the appropriate exterior power of
a left inverse. No lower estimate on a single column near
its vertex is needed.

For stages $l=0,1,2$ choose $I$ of size $l$ and set
$delta_l=exp(-2Q T_l)$. Use the open part
$
     abs(G_i)<tau quad(i in I), quad norm(W_I)<2delta_l .
$
At stage zero take $u=f$. Otherwise use the lists of
page eleven with the contacts in $I$. In (13) take as
additional factors one component of $W_(I without {i})$
for each $i in I$, allowing all choices. The margins
are chosen with $epsilon<=exp(-C Q T_2)$ for any fixed
sufficiently large $C$, as permitted by (1).

On this open part whenever $gamma>=exp(-T_l)$, all
omitted products have norm at least $exp(-T_l)$.
In each such product the contribution from $S without I$
is negligible by (26), or absent when $S$ is a singleton.
Therefore
$
 abs(lambda_i)>=exp(-2T_l), quad
 abs(G_i)<=(2n epsilon exp(2T_l))^(2/3)
                   quad (i in I).                      quad (27)
$
The coefficient of $lambda_i$ only needs an upper bound
here. This proves (11) since $d_i times f$ for a single
contact consists of coordinates of $W_I$ up to signs.
It also rules out limiting support on $abs(G_i)=tau$.

#pagebreak()
= Changing lists

At stage zero the physical solutions in this open part
satisfy (12) for some data by (9) and (10). At stages
$l=1,2$ take as starts in a prescribed packet any points
with $I subset.eq S$,
$
    norm(W_I)<delta_l, quad
    norm(W_(I without {i}))>=exp(-4Q T_(l-1)) quad(i in I),
$
and $W>=exp(-R_"prev" B)$, where $R_"prev"$ bounds all the
earlier constants $R$. Use $R_"prev">=1$.
Indeed $T_l$ can be a sufficiently large multiple of
$Q T_(l-1)$. The calculation of (27) still applies, so
the contacts have the precision on page eleven by (1).
Consequently (12) holds by using largest coordinates
of omitted products, the minor there and $R$ sufficiently
large compared to $R_"prev"$ and $C_*$. These are absolute
choices since there are only three stages.

Consider an exit $delta_l<=norm(W_I)<2delta_l$
of a positive stage weight. By (27) the required
$lambda_i$ for $i in I$ are substantial. Equation (25)
gives some $j in S without I$ with
$abs(lambda_j)>=exp(-3Q T_l)$. Enlarge $I$ by this
label. The products omitting any one label in the enlarged
set have norm at least $exp(-4Q T_l)$ by (26), or by
the exit inequality when the enlarged set is a singleton.
If the new norm is below the next $delta$, we have
a start at that stage. Otherwise repeat, retaining the
stronger lower bounds for labels already chosen.

The same procedure starts directly at any physical solution
with $norm(F_s)>=delta_0$. If no intermediate stage starts,
we reach a triple $S$ with
$abs(lambda_i)>=exp(-3Q T_2)$ for all three. At all
transitions the required strong weight holds by page
thirty-four, or by positivity at physical points.

#pagebreak()
= Triple balls and total cost

Use pages forty-three and forty-four of the #prof for
these triples. For clarity the resulting balls have
radius $exp(-C_(16) Q T_2)$ about common zeros of the
three squared distances. The bilinear Gram determinant
of their gradients gives inverse cost $exp(C L)$.
Take $C_(16)$ large before the constant in (1), so that
the points of interest lie in the inner half. On each
strong sheet meeting such points the omitted products
retain lower bounds $exp(-5Q T_2)$ throughout the ball
by (26) and the derivative bounds. Thus (25) forces
$abs(lambda_i)>=exp(-6Q T_2)$ there at actual lifts
on those sheets. No solution can meet the boundary by
the inverse estimate, after increasing the constant
in (1).

Use the locally constant test equal to one on these
balls for the specified branches off the triple.
There are at most eight centers per triple. On each
ball, $W$ on a strong choice used there retains a
lower bound $exp(-C B)$ by the estimate for $log W$.
Thus at most $exp(C B)$ strong choices are needed
by (6). At most $2^(D_0)$ weak choices off the triple
occur in each input packet by small relative variation.
These costs fit (24) and (8) with the same type of bound.

Glue backward as on page forty-five there. On an open
part take the maximum with a background given by twice
the stage bound times the sum of the global higher tests
for all possible larger sets and output packets. This
dominates the current weight in the exit band. At the
other faces (27) excludes limiting contributions. Use
the background alone outside. Include also all possible
initial tests for the positive packet. This gives a global
weight satisfying (8), with cost (24) up to an absolute
constant in its exponent since there are only three stages.

#pagebreak()
= Parameters and scope

In Theorem A we have
$
          T_2<=C h^52 H, quad Q T_2<=C h^56 H,
            quad P_*<=C(n L+h^76 H).
$
These give (1) and (2) by page five. In both theorems
all factors from normalization of the sign weight are
absolute or cost $exp(C B)$ in the final sign sum.

Finally use #split, #raw("Strength.regularize_in"), on
a finite selection of isolated roots, as in the #rank.
The perturbations can be arbitrarily small. In Theorem B
restrict to the open region where the stipulated coefficient
test passes with half the threshold, using continuity
also in the strengths and sites and shrinking around
the finite selection. Regular points persist into generic
data with affinely spanning sites. A small common spatial
contraction if needed puts sites in the open unit ball.
Renormalize strengths, keeping the anchor by taking a
nearby input or allowing its modulus to be at least
one half. The proofs only use this lower bound and
an upper bound of two. On page twelve the exact
anchor modulus can then be replaced by the same lower
bound of one half. The geometric and strength margins
permit these operations by initially doubling $L,H,U$
in the proof and using sufficiently large constants in
(1) and (3). Since the selection was arbitrary the counts
hold without genericity.

The estimates still require a gap after $m$. Theorem A
also needs comparatively few charges above the intermediate
threshold. Theorem B permits arbitrary strengths above the
cut, at the cost of a local condition on the normalized
jets. Very flat strong fields and strengths spread over
many scales without a suitable gap remain outside these
conclusions. No claim of a subexponential bound for
arbitrary signed strengths is made here.
