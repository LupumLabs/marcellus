#set document(title: "Two simultaneous resonances for reflected Coulomb arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pa = link("maxwell-pivot-area.typ")[largest minor argument]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let opp = link("maxwell-reflected-strip.typ")[the opposite-pair estimate]
#let op = math.op
#let od = op("odd")
#let aa = math.frak("a")
#let bb0 = math.frak("b")
#let gg = math.frak("g")
#let hh = math.frak("h")
#let jj = math.frak("j")

= Two simultaneous resonances

Place signed Coulomb charges on the parabola
$(T,T^2,0)$ at $n=2m$ sites, with
$
 T=plus.minus a_l, quad 0<a_1<...<a_m<=1, \
 q_(l,plus.minus)=plus.minus b_l+sigma D_l,
        quad max_l abs(D_l)=1, quad 0<sigma<=1 .
$
Call $u_l=a_l^2$ a level, and write
$
             A_l=a_l b_l, quad k=hash { l : D_l!=0 } .
$
We count physical equilibria off the plane of the
sites, on the branches with positive real distances.

When just *three* levels have nonzero sums of strengths,
we get a polynomial count at every scale
$sigma$ if the only small sums of four distinct
parameters use two complete levels and the margins
below hold. The three sums may coincide.
For one and two such levels see #pp and #pl.
When every level has sum zero see #opp.

We also treat arbitrarily many nonzero sums at very
small $sigma$ under a separation test on those levels.
For larger $sigma$ the calculation gives two explicit
coefficient tests. Failure requires simultaneous
resonances, one from each parity in a local radical.
The dominant degrees may be proportional to $n$ even
when all the data have polynomial size.

We use the scalar Jensen argument in #pp and work on
its holomorphic contact disks. All statements here
are paper results. The hypotheses do not cover all
reflected arrays.

#pagebreak()
= Geometry and strength margins

Take fixed $A,B>=1$ and $n$ sufficiently large. Assume
all gaps among the signed nodes are at least $n^(-A)$,
and take
$
       n^(-A)<=abs(q_(l,plus.minus))<=1, quad
       D_l=0 quad "or" quad abs(D_l)>=n^(-A).                 quad (1)
$
The first alternative on quartets is that every set
of four distinct signed nodes whose sum has modulus
at most $n^(-B)$ consists of two complete levels.
Here take $delta=1$. Otherwise for every such set $I$
which does not consist of two complete levels require
$
    min_(epsilon in {plus.minus 1}^I)
           abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta, \
                  C h_* log n<=delta<=1 ,                    quad (2)
$
where $h_*$ is the largest gap in the ordered list of
$arccos T$ including $0,pi$.

In all conclusions the off-plane physical roots are
isolated on their positive complex lifts and their
count including complex local multiplicities is
$
                        n^(O_(A,B)(1/delta)) .                 quad (3)
$
We use $P$ for changing upper bounds polynomial in
$n$ whose exponents may depend on fixed choices.
All constants and exponents in the statements can
be chosen in terms of $A,B$ alone.

We will occasionally impose the following separation
on all distinct levels with $D_l D_p!=0$,
$
                abs(frac(D_l^3,A_l)-frac(D_p^3,A_p))
                                            >=n^(-A).         quad (4)
$
We only impose (4) at $sigma<=n^(-C_0)$ for sufficiently
large $C_0$, so every $abs(A_l)>=1/P$ there by (1)
and the gaps. There is no comparison in (4) between
two levels at which both $D$ entries vanish.

#pagebreak()
= Counts without an exterior test

*Theorem 1.* Under the assumptions of pages one and
two, (3) holds in each of the following cases.

+ $k<=3$. There is no restriction (4) and the whole
  range $0<sigma<=1$ is allowed.
+ $sigma<=exp(-n^J)$ with (4). There is no restriction
  on $k$.

Here $C_0$ is sufficiently large, then $J$ sufficiently
large and the mesh constant $C$ sufficiently large
for all uses. The two-level conclusion is the
corollary of #pl on its page four. We give one proof
below for $k=1,3$ and for the second case.

We recall why two levels are singled out at a time.
Write the monic polynomial of squared distances as
$
 Q(T)=T^4+(1-2Y)T^2-2X T+D, quad r_T^2=Q(T)!=0 .
$
At physical positions $D=X^2+Y^2+Z^2$, with $Z!=0$.
We use $X,Y,D$ as independent complex variables. On
the radical graph require
$
             sum_T frac(q_T,r_T^3) (1,T,T^2)=0 .              quad (5)
$
Away from $Z=0$ the change to these three moments
and position coordinates is locally invertible,
allowing two heights for each monic position.

In the part of the calculation near $X=0$ a small
normalized distance on (5) selects a quartet consisting
of two complete levels. This is the contact calculation
of pages five and six of #pp. In our use of the contact
disks the two levels $i,j$ satisfy $D_i=D_j=0$.
The other levels are called exterior. Their sums of
strengths need not vanish.

#pagebreak()
= Four series on a line

For each $i<j$ with $D_i=D_j=0$ take every choice
$
 w^3=-A_j/A_i, quad c=w^2, quad Delta=u_j-u_i, \
 s_l^2=L_l=(u_l-u_i)(u_l-u_j) quad (l!=i,j).
$
Put
$
 alpha_l=frac(u_l-u_i,Delta), quad
 lambda_l=frac(1+(c-1)alpha_l,L_l), quad mu_l=frac(alpha_l,L_l).
$
Throughout the formulas on this page sum over the
exterior labels. Use the analytic powers with value
one at the origin. Define
$
 F_(0)(U)&=2 sum_l frac(D_l,s_l)(1+lambda_l U)^(-1/2), \
 G(U)&=-sum_l frac(D_l mu_l,s_l)(1+lambda_l U)^(-3/2), \
 H_(0)(U)&=2 sum_l frac(A_l,s_l^3)(1+lambda_l U)^(-3/2), \
 I(U)&=-3 sum_l frac(A_l mu_l,s_l^3)(1+lambda_l U)^(-5/2) .
$
The four series we use are
$
                   Phi=F_0-F_(0)(0), quad G, quad H_0, quad I .
$
Denote their coefficients of $U^j$ by
$phi_j,g_j,h_j,i_j$ respectively.

We also need the constants
$
 L=3A_i/c, quad Omega=u_j/c-c u_i, \
 E=frac((1-c)(u_j-c u_i),c Delta^2),
                  quad Xi=(1-c)E .                           quad (6)
$
They are polynomially bounded. Also $abs(L)>=1/P$
and $max(abs(Omega),abs(Xi))>=1/P$. Indeed if
$Omega$ is small enough then $c$ is close to
$plus.minus a_j/a_i$, both separated from one and
from $u_j/u_i$ by the gaps. The last claim now follows
from the formula for $Xi$.

#pagebreak()
= Choosing a dominant degree

Take $M$ sufficiently large after $J$ and let
$
           W_*=exp(n^(M-4)), quad
           R=exp(-s), quad rho=R^2, quad n^M<=s<=2n^M .
$
In each series on page four keep the coefficients
through degree $4n$. Give the coefficient of degree
$l$ weight $rho^l$, so a series with coefficients $b_l$
is measured by $max_l abs(b_l) rho^l$.
If the maximum is nonzero, require that it exceed
every other weighted modulus by a factor at least $W_*$.
Call its degree dominant. When the maximum is zero
leave the degree undefined.

Use the same rule for $Omega+Xi U$, with dominant
degree $e$ equal to zero or one. Call $R$ acceptable
if all the required gaps hold. Such radii exist for
every chart separately. Indeed for two nonzero
coefficients of different degrees the log ratio of
weighted moduli is affine in $s$ with slope of modulus
at least two. Each pair rules out an interval of length
at most $n^(M-4)$, and there are $O(n^2)$ pairs.

For the four series $Phi,G,H_0,I$ write the dominant
degrees, when defined, as $p,r,h,d$ respectively.
With $r,d$ defined let
$
 beta_0&=(5/3+2r) Omega, &
 beta_1&=-(2r+3) Xi, \
 gamma_0&=(5+4r+2d/3) Omega, &
 gamma_1&=-(4r+6+(2d+5)/3) Xi .
$
In particular $beta_e,gamma_e$ are nonzero. Each
modulus multiplied by $rho^e$ is at least $rho/P$.
A tiny value of $Omega$ is allowed, including zero.
The $e=1$ terms become important in that case.

#pagebreak()
= Two necessary resonances

Say a chart has both resonances at an acceptable $R$
if all four degrees are defined and
$
       p=4+3r+e, quad h=4+2r+d+e,                              quad (7)
$
with
$
  abs(1+frac(phi_p L^2,sigma^2 beta_e g_r^3))&<=W_*^(-1/4), \
  abs(1+frac(h_h L^2,sigma^2 gamma_e g_r^2 i_d))&<=W_*^(-1/4).
                                                                    quad (8)
$
These are simultaneous comparisons of complex numbers.

*Theorem 2.* Assume pages one and two, with
$sigma>=exp(-n^J)$. Require (4) if $sigma<=n^(-C_0)$.
If there are at least three levels at which $D_l=0$,
require also that for each chart of page four there
is an acceptable $R$ at which the two resonances do
not both hold. Then (3) follows.

In fact one can use a different $R$ at every choice
of exterior signs and cube root. The exponents are
uniform. The result does not assert a lower bound on
the count if the tests fail.

We will show that both resonances at *every*
acceptable radius are necessary for an excessively
small critical value profile in a chart. The proof
uses the same contact calculation for both theorems.
An advantage of varying the radius is that one works
with dominant coefficients even when earlier ones
are arbitrarily small. No succession of lower bounds
for the separate coefficients is assumed.

We first describe how to use the disk estimates.
Then we settle the very small amplitudes of Theorem 1,
before proving the two necessary resonances.

#pagebreak()
= Which disks are needed

We detail the application of #pp. Its hypotheses on
the positions, gaps and physical strengths hold by
(1), (2). Use the independent complex parameter disks
of its page four, so each pair is multiplied by a common
factor near one and has two independent additive changes
scaled by $sigma$. All disk radii in these parameter
coordinates are fixed inverse powers.

For Theorem 1 with $k=1,3$ omit all $k$ nonzero
levels from contact testing. Use the omission of
pages seven to ten of #pl with singleton parameter
groups and individual scale one, in the notation
of (3) there. For Theorem 2 with at most two zero
levels omit those instead. In either use the sign
test in the inner region is multiplied by
$
 n^N product_(l " omitted") abs(Q(a_l)/R_0)^4,
                 quad R_0=(product_T abs(Q(T)))^(1/n) .
$
A sufficiently large fixed $N$ preserves the physical
lower bound. If
$
          S=max(1,abs(X),abs(Y),abs(D)), quad
                         d_*=min_T abs(Q(T))/S
$
is small, four moduli are comparable to $d_* S$ up to
polynomial factors, with the others at least $S/P$.
Thus $R_0/S>=d_*^(4/n)/P$. At the inverse polynomial
cutoffs this multiplier is polynomially bounded and
gives a fourth power of $d_*$ on any incident omitted
level. This suppresses the needed contact, since the
unmodified cycle costs at most $P d_*^(-2)$.
These facts use only the quartet geometry, so the
omission works at arbitrary $sigma$. The angular
and outer tests are unchanged except for the
polynomial size of their factors.

#pagebreak()
= Applying the profile estimate

For a quartet still being tested that meets a nonzero
level, use the exclusions of #pp. If $sigma<=n^(-C_0)$
the two nonzero case uses (4), while the case with
just one nonzero level uses page twenty-seven there.
For $sigma>n^(-C_0)$ use the first test of page three
there at exponent $A+C_0$. Choose $C_0$ first for the
small amplitude case with exponent $A$. In the larger
amplitude case use only the absolute sum exclusion,
so there is no new smallness requirement on $sigma$.
One can use different collar exponents in the two
arguments, and a common sufficiently large $C$ in (2).

At any remaining contact $D_i=D_j=0$. Use
$
  Q(a_l)=R_l-2a_l X, quad R_l=u_l^2+(1-2Y)u_l+D, \
  R_i=t^2, quad R_j=t^2 (c+z), quad X=t^2 x, \
             U=t^2, quad Z_*=t^2 z, quad B_*=X^2 .
$
As on pages six to eight of #pp the potential
$V=sum_T q_T/r_T$ gives $p=t V$, with a small
stationary graph $p_x=p_z=0$ on a disk about zero
of fixed inverse polynomial radius. Write $p_*$ for
its value on the graph and
$
              cal(R)=(t p'_* - p_*)/sigma .
$
At the original strengths $f=p_* /(sigma t)$ is
analytic, $cal(R)=t^2 f'$. It suffices on every such
chart to show, on the fixed smaller disk of page
twenty-two there,
$
                    sup abs(f-f(0))>=exp(-P).                 quad (9)
$
Indeed this gives the required bound on $cal(R)$
by the maximum principle applied to $f'$ and integration.

#pagebreak()
= The stationary value

The upper bound $abs(cal(R))<=P$ throughout the
parameter disks is page eight of #pp. Under (9) the
corrected mean on pages eighteen to twenty-five there
gives (3), including isolation. In particular the
error on a chart is bounded up to polynomial factors by
the integral of $log(P/abs(cal(R)))$ at the central input, taken over
a fixed annulus in $t$ with normalized area. The
lower bound on the inner half bounds this by a
polynomial using Poisson means. The omission on
page seven only changes a polynomial threshold for
counting the exterior sign choices, as on page ten
of #pl. The number of contributing charts stays
polynomial. The other term in the mean uses the
#pa with columns involving at most two radicals.

We now work at the original strengths. Use the
analytic functions $F,H$ of $U,Z_*,B_*$ for which
$
           p=x L_(0)(z)+x^3 K(x^2,z)
                       +t^3 x H+sigma t F .                  quad (10)
$
Here $F$ is the exterior potential from strengths
$D_l$ on both sites and $X H$ is the exterior potential
from strengths $plus.minus b_l$. The internal terms
have
$
       L_(0)(z)=2(A_i+A_(j) (c+z)^(-3/2)), quad
       L_(0)(0)=0, quad L'_0(0)=L, \
       K_0=K(0,0)=5 A_i (u_i-u_j/c^2)=-5 L Omega/3 .
$
These formulas use the roots $1,w$ at zero. They
follow as on page twenty-eight of #pp from the
linear and cubic coefficients of
$(1-2v)^(-1/2)-(1+2v)^(-1/2)$.
Along the axis $Z_*=B_*=0$, the four functions
$F,F_(Z_*),H,H_(Z_*)$ give $F_0,G,H_0,I$ of page four.

#pagebreak()
= When the amplitude is very small

We first prove (9) at $sigma<=exp(-n^J)$ as needed
for Theorem 1. Use $epsilon=exp(-n^a)$ with $a$
sufficiently large after the geometric and disk choices
and before $J$. If a coefficient of $H_0$ through
degree $n$ has modulus at least $epsilon$, use the
proof on pages fifteen and sixteen of #pp. It gives
(9) once $J$ is sufficiently large after $a$. This
step uses the exterior terms with $D_i=D_j=0$ and
$max_(l!=i,j)abs(D_l)=1$.

Suppose then that all these coefficients are smaller.
We recall the pairing argument of pages twelve and
thirteen of #pl, with polynomial bounds independent
of $a,J$. Since $sigma$ is small, every
$abs(A_l)>=1/P$. For $0<=r<=n$ we have
$
               abs(sum_l frac(A_l,s_l^3) lambda_l^r)<=epsilon
$
on the exterior. No three slopes $lambda_l$ lie
together in a disk of sufficiently small radius $1/P$.
Otherwise, for the central slope $v$, the quadratic
$
  1+(c-1) frac(T-u_i,Delta)-v(T-u_i)(T-u_j)
$
is too small at three separated nodes to take the
value one at $u_i$, by interpolation. Similarly
no two slopes are both within a sufficiently small
$1/P$ of zero, using the affine numerator.

For a given exterior $l$ apply the moment bound to
the product of $T-lambda_p$ for all other exterior
$p$. The coefficient sum is at most $exp(P)$.
All but at most one factor evaluated at $lambda_l$
have modulus at least $1/P$. Thus every label has
a unique partner to precision $exp(P)epsilon$.
Different pairs have slopes separated by $1/P$,
and all slopes are separated from zero by $1/P$.

#pagebreak()
= The second set of moments

On each such pair $l,p$ we have
$
           abs(A_l/s_l^3+A_p/s_p^3)<=exp(P)epsilon .
$
Indeed in the moments replace the two slopes by
one, with error at most $exp(P)epsilon$. Lagrange
interpolation on the resulting separated set costs
at most $exp(P)$.

At amplitude zero the stationary graph has $x=0$
and solves
$
                 L_(0)(z)+t^3 H(U,U z,0)=0 .
$
Since $H_0$ is tiny through degree $n$, the coefficients
of $z(t)$ through order $2n$ are at most
$exp(P)epsilon$ in modulus. To see this, isolate
$t^3 H_(0)(U)$ and factor $z$ in the rest, leaving an
analytic unit with a polynomially bounded reciprocal
on a fixed inverse polynomial disk. Use Cauchy
bounds there. The graph with amplitude between zero
and $sigma$ differs by at most $P sigma$ on a smaller
disk by contraction.

At fixed $t$, differentiation of the stationary
value in the amplitude differentiates only the
explicit factor of $F$ in (10). The value at zero
amplitude is zero. Consequently
$
              f=integral_0^1 F(U,Z_*,B_*) dif theta           quad (11)
$
with the graphs taken at $theta sigma$. Thus
the coefficients of $f-f(0)$ through order $2n$
differ from those of $Phi(t^2)$ by at most
$exp(P)epsilon$. If (9) fails even with a sufficiently
large fixed power in its exponent, Cauchy bounds give
$
           abs([U^r] Phi)<=exp(P)epsilon, quad 1<=r<=n .
$
Here it suffices to suppose $sup abs(f-f(0))<epsilon$
on the disk in (9). All losses written as $exp(P)$
in the pairing argument remain independent of $a,J$.

#pagebreak()
= The contradiction at small amplitude

Apply the same interpolation to $Phi$, using the
nonzero powers of the slopes. The reciprocal binomial
coefficients cost at most $exp(P)$, and the missing
zeroth moment costs a division by the slope, bounded
by $P$. Thus on each exterior pair $l,p$,
$
          abs(D_l/s_l+D_p/s_p)<=exp(P)epsilon .
$
It follows that $D_l$ is nonzero exactly when $D_p$
is nonzero by (1). For $k=1,3$ this is impossible,
since both internal entries are zero and $k$ is odd.

For general support choose $l$ with $abs(D_l)=1$.
Dividing the cubes of the last comparison by the
corresponding quantities on page eleven gives
$
                  abs(D_l^3/A_l-D_p^3/A_p)<=exp(P)epsilon .
$
The two minus signs cancel and the divisors have
modulus at least $1/P$. This contradicts (4) for
$a$ sufficiently large. We have proved (9) and
finished the very small amplitude argument.

== The other amplitudes

For the rest of the proof take $sigma>=exp(-n^J)$.
Work on any chart of page four at which
$
       max_(l!=i,j) abs(A_l)>=1/P .                            quad (12)
$
This holds whenever there is at least one further
zero entry of $D_l$, so it holds in every remaining
use of (9). Indeed in Theorem 2 the case of at most
two zero levels needs no such charts.

Fix an acceptable radius $R$ and write $rho=R^2$
as on page five. To prove (9) assume
$
                sup abs(f-f(0))<=exp(-n^(M+3))                quad (13)
$
on the disk in (9). We will prove (7), (8).

#pagebreak()
= The two transverse derivatives

Each exterior radical square in (10) is
$
 L_l (1+lambda_l U+mu_l Z_* minus.plus 2 a_l X/L_l).
$
We use the conic identity of page nine of #pp,
$
       c mu^2=lambda mu+
                  frac(lambda+(1-c)mu,Delta^2),               quad (14)
$
valid at all these labels and at zero. Indeed with
$v=lambda-c mu$ we have
$v=-1/(Delta(u_l-u_i))$, $mu=1/(Delta(u_l-u_j))$
and $v mu=-(v+mu)/Delta^2$.
The polynomial for powers of $X^2$ is
$
       frac(u_l,L_l^2)&=(u_i v+u_j mu)(v+mu) \
        &=u_i lambda^2+Omega lambda mu+E lambda+Xi mu ,
                                                                    quad (15)
$
by (14). In particular we must retain the term
$Xi mu$ even if $Omega$ vanishes.

For $N_F=F_(B_*)(U,0,0)$ one has
$
 [U^q] N_F
   &=2(q+1)(q+2)u_i phi_(q+2)+2(q+1) Omega g_(q+1) \
   &quad -(2q+3)((q+1) E phi_(q+1)+Xi g_q).
                                                                    quad (16)
$
Indeed in the binomial expansion for $F$ the
$X^2 U^q$ coefficient uses
$
  2(q+1)(q+2) binom(-1/2,q+2)
             lambda^q (u_l/L_l^2)
$
with weights $2D_l/s_l$. Substitute (15).
For $N_H=H_(B_*)(U,0,0)$ use (16) with
$phi,g$ replaced by $h,i$, $2q+3$ by $2q+5$ and
*divide the entire expression by three*. The odd
powers before division by $X$ use one and three
copies of $2a_l X/L_l$, giving this divisor.

#pagebreak()
= Weighted coefficients

In the rest of the proof $cal(E)$ denotes changing
bounds $exp(P)$ with powers fixed independently of $M$.
They may depend on $J$, so $1/sigma<=cal(E)$.
Take $M$ sufficiently large after all such powers.
We can absorb $cal(E)$ into any fixed positive power
of $W_*$, and $R$ is smaller than any fixed negative
power of $W_*$. These conventions only concern a
fixed finite list of estimates.

Write $phi.alt,gg,hh,jj$ for the maxima on page five,
in order, of the weighted moduli through $4n$. Put
$
          aa=max(phi.alt/rho,gg), quad
          bb0=max(hh/rho,jj) .
$
Then
$
           aa>=rho^m/cal(E), quad bb0>=rho^m/cal(E).          quad (17)
$
For the first bound use the functional
$
        cal(D)(P)=sum_l frac(2D_l,s_l) P(lambda_l,mu_l)
$
and subtract $cal(D)(1)$ times evaluation at zero.
Through degree $m$, moments of $lambda^p$ and
$lambda^p mu$ for the modified functional are bounded
by $cal(E) aa rho^(-m)$, by the binomial formulas.
Relation (14) reduces any monomial of degree at most
$m$ to a linear combination of these with cost
$cal(E)$, with no degree increase. Indeed each step
reduces the $mu$ exponent, at polynomial cost.

Interpolate in $mu$, including zero. The nodes are
separated by $1/P$ from each other and from zero
before adding it. This bounds every $D_l$ by the
same quantity up to $cal(E)$, proving (17) by the
normalization. For the other bound use weights
$2A_l/s_l^3$ without the subtraction, the two
series $H_0,I$ and (12).

#pagebreak()
= Estimates near the axis

Throughout $abs(t)=R$, let $Z_*=U z$, $B_*=U^2 x^2$
with $abs(z),abs(x)<=1/2$. Set $v=abs(z)+abs(x)^2$.
We will use
$
   abs(F-F_0)&<=cal(E) rho aa v , \
   abs(F_(Z_*)-G)+rho abs(F_(B_*)-N_F)
                               &<=cal(E) aa v , \
               rho abs(N_F)&<=cal(E) aa .                     quad (18)
$
In the first line, after subtracting also
$Z_* G + B_* N_F$, replace $v$ by $v^2$.
For $H,H_0,I,N_H$ one has the same bounds with $aa$
replaced by $bb0$.

Here are details justifying uniformity at the tiny
radius $R$. The coefficient of $U^p Z_*^q B_*^j$ in
$F$ at positive weight $s=p+q+2j$ is the functional
of page fourteen on a homogeneous polynomial of
degree $s$, using the first line of (15).
It vanishes at the added node. Up to $s=4n$
its coefficient sum and the cost of reduction are
at most $cal(E)$ by the binomial expansion and (14).
After multiplication by $rho^s$, the reduced moments
are bounded by $cal(E) rho aa$. Indeed a monomial
of degree $l<=s$ costs at most
$cal(E) aa rho^(1-l)$, using $g_(l-1)$ or $phi_l$.
The coefficient bounds for $H$ are identical at
positive weight, allowing its constant moment
at most $rho bb0$ as well.

The original coefficients are at most $P^(s+1)$
by analyticity on fixed inverse polynomial disks.
The tails beyond $4n$ are therefore negligible by
(17), also after the indicated derivatives. In
the scaled variables these differentiate in $z$ or
$x^2$ and cost powers of $s$ before undoing the
scaling. This proves (18).

#pagebreak()
= The first consequences of smallness

Use $O(cal(E) a)$ to mean a bound $cal(E) abs(a)$
with the convention of page fourteen. In particular
it need not indicate decay unless $a$ is small enough.

On every graph of (11) we have
$x,z=O(P R^3)$ on the circle. This follows directly
from (10) and the invertible transverse Hessian,
as on page eleven of #pp. Also $f(0)=F_(0)(0)$.
Thus by (11), (13), (17), (18) and Cauchy bounds,
$
         phi.alt<=cal(E) rho aa R^3, quad aa=gg .              quad (19)
$
In particular $r$ is defined. By the choice on page
five, uniformly on the circle
$
                  G=g_r U^r +O(cal(E) gg/W_*).
$
The omitted tail is covered by (17) and the bounds of
page fifteen. In particular $abs(G)>=gg/2$.

The error of (13) can be absorbed throughout.
Indeed from (17) both norms there are bounded below
by $exp(-O(n^(M+1)))$ and $R>=exp(-2n^M)$.
Any product of a fixed number of such lower bounds
and factors $1/cal(E)$ is much larger than the
right side of (13), even allowing any fixed powers
of $W_*$ as a further loss.

For later use (16) gives
$
       frac(U N_F,G)
        = 2r Omega -(2r+3) Xi U
          + O(cal(E)(R^3+Theta/W_*)),                        quad (20)
$
where $Theta=max(abs(Omega),rho abs(Xi))>=rho/P$.
In fact the $phi$ terms after multiplication by
$U$ cost at most $cal(E) phi.alt/rho$ by (16).
Use the dominant $g_r$ for the other terms.
Polynomial factors from differentiation are
absorbed by $cal(E)$. The formula includes $r=0$.

#pagebreak()
= Varying the exterior odd strengths

In (10) now keep $sigma$ fixed and replace $H$ by
$theta H$ for $0<=theta<=1$. The same small stationary
graphs exist by contraction, with $x,z=O(P R^3)$.
Indeed the transverse Hessian at $t=x=z=0$ is
unchanged and the exterior functions have uniform
analytic bounds. At $theta=0$ the stationary value
divided by $sigma t$ is even in $t$. The substitution
$(t,x,z) mapsto (-t,-x,z)$ negates $p$, so uniqueness
gives this parity. Differentiating the stationary
value as in (11) gives
$
              od f=od (frac(t^2,sigma)
                        integral_0^1 x H dif theta) ,          quad (21)
$
where $od$ takes the odd part in $t$.

The stationary equations on the graphs are
$
 0&=L_(0)(z)+x^2 K_1+theta t^3 (H+2 B_* H_(B_*))
                              +2 sigma t^5 x F_(B_*), \
 0&=x(L'_0(z)+x^2 K_z+theta t^5 H_(Z_*))
                                       +sigma t^3 F_(Z_*) .
$
Here $K_1=3K+2 x^2 partial_(x^2) K$. In particular
$K_(1)(0,0)=3K_0$. Set
$
   x_0=-frac(sigma t^3 G,L), quad
               b=frac(sigma R^3 gg,abs(L)).
$
By the second equation and (18), (19),
$
     x=x_0+O(cal(E) R^3 b), quad abs(x_0)>=b/2 .              quad (22)
$
All estimates are uniform in $theta$. The letter $b$
here is a size on the circle, distinct from the
components $b_l$ of the strengths.

#pagebreak()
= Bounding the axial odd potential

The first stationary equation gives
$
          abs(z)<=cal(E)(b^2+R^3 hh) .                        quad (23)
$
Indeed use (22), $rho abs(F_(B_*))<=cal(E) gg$ by
(18), and
$
 abs(H-H_0)+abs(B_* H_(B_*))<=cal(E) rho bb0 v .
$
We have $rho bb0<=P$ by the initial coefficient
bounds. Thus terms $O(cal(E) R^3 abs(z))$ can be
absorbed. The tail of $H_0$ after degree $4n$ is
at most $cal(E) rho^(4n+1)$, negligible here since
$b>=R^3 rho^m/cal(E)$.

Consequently $x H$ in (21) differs from $x_0 H_0$ by
at most
$
          cal(E) b (R^3 hh + rho bb0 b^2).
$
For the tail bound here use both parts of (17).
Now $x_0 H_0$ is odd in $t$ and $abs(x_0)>=b/2$.
Use (13), (21) to bound it pointwise, then bound
$hh$ by the circle supremum of $abs(H_0)$.
Absorbing the $R^3 hh$ term gives
$
     hh<=cal(E) rho bb0 b^2, quad bb0=jj, quad
                         abs(z)<=cal(E)b^2 .                  quad (24)
$
Thus $d$ is defined and
$I=i_d U^d+O(cal(E) jj/W_*)$ on the circle.

The second formula from page thirteen now gives
$
 frac(U N_H,I)=
 frac(2d Omega-(2d+5)Xi U,3)
             +O(cal(E)(R^3+Theta/W_*)) .                      quad (25)
$
Indeed the axial terms cost at most
$cal(E) hh/(rho jj)<=cal(E)b^2$ after division.
We have $b<=P R^3$ from the original coefficients.

#pagebreak()
= The even comparison

Take $theta=1$. Equations (10), (18), (22), (24) give
$
 f-F_0 = K_0 x_0^3/(sigma t)+U^2 x_0^2 N_F
                   + O(cal(E) rho gg b^2 R^3).
$
To verify this, expand $F$ to first order in the two
transverse variables. The term $U z G$ cancels
$L z x_0/(sigma t)$ exactly. Replacing $x$ by $x_0$
costs a relative factor $O(cal(E)R^3)$ in the bounds
for these and the cubic terms. Higher terms from
$L_0,K,F$ cost $O(cal(E) rho gg b^4)$ by (18), (24).
Also $abs(H)<=cal(E) rho jj b^2$ by the same estimates,
so $t^2 x H/sigma$ is absorbed. This uses $jj<=P$.

Recall $K_0=-5 L Omega/3$. Therefore the two main
terms can be written as
$
           U x_0^2 G (5 Omega/3+U N_F/G).
$
Use (20) and (13). With the coefficient on page five
this gives, uniformly for $abs(U)=rho$,
$
 abs(Phi + frac(sigma^2,L^2) beta_e U^(4+e) G^3)
           <= W_*^(-1/2) rho gg b^2 Theta .                   quad (26)
$
Indeed the smaller of $abs(Omega),rho abs(Xi)$ costs
at most $Theta/W_*$. The loss $cal(E) R^3$ divided by
$Theta$ is at most $cal(E) R$ since $Theta>=rho/P$.
These losses, times any further fixed $cal(E)$, are
smaller than the chosen tolerance.

This calculation uses the explicit stationary
value to cancel the first transverse displacement
without requiring a lower bound on $z$ itself.

#pagebreak()
= The odd comparison

Return to the family in (21). In the first stationary
equation (22), (24) now give
$
             z=x_0^2 (5 Omega+2U N_F/G)
                            +O(cal(E)R^3 b^2).
$
Indeed the terms besides $L z$ are
$3 K_0 x_0^2$ and $2 sigma t^5 x_0 N_F$ to the required
accuracy. The term with $theta$ costs at most
$cal(E) R^3 rho jj b^2$ by (18) and (24).
Inserting this value into the linear approximation
for $H$ gives
$
 H=H_0 + U x_0^2 I
          (5 Omega+2U N_F/G+U N_H/I)
                    +O(cal(E) rho jj R^3 b^2).
$
The two displayed main terms are even in $t$ and
independent of $theta$. On multiplying by $x$ in
(21) we may replace $x$ by $x_0$ at a further cost
$O(cal(E) rho jj R^3 b^3)$ by (22), (24). The main
product is already odd. Thus taking the odd part,
applying (13) and dividing by $x_0$ leaves
$
 abs(H_0+U x_0^2 I
         (5 Omega+2U N_F/G+U N_H/I))
                              <=cal(E) rho jj R^3 b^2 .
$
Now apply (20) and (25), with the same absorption as
on page nineteen. This yields
$
 abs(H_0 + frac(sigma^2,L^2) gamma_e U^(4+e) G^2 I)
               <= W_*^(-1/2) rho jj b^2 Theta .               quad (27)
$
The additional term in $gamma_e$ uses the division
by three on page thirteen. The two parity tests
involve the same dominant $g_r$.

#pagebreak()
= Reading off the degrees

Replace $G,I$ on the left sides of (26), (27)
by their dominant monomials. The right sides can
be doubled by the bounds on pages sixteen and
eighteen. The weighted moduli of the predicted
terms are respectively
$
      rho gg b^2 abs(beta_e) rho^e, quad
      rho jj b^2 abs(gamma_e) rho^e .
$
Each last factor including $rho^e$ is at least
$Theta$. Hence on the entire circle the errors are
at most $2 W_*^(-1/2)$ times those moduli.

Both predicted degrees lie below $4n$. Indeed (17)
and the coefficient bounds $P^(l+1)$ imply $r,d<=m$
since $aa=gg$ and $bb0=jj$. Thus $4+3m+1$ suffices.
Cauchy's coefficient bound picks out both terms at
the indicated degrees with the same relative precision
and bounds all other weighted coefficients by this
fraction of the respective predicted modulus.
Consequently both are dominant and (7), (8) hold.
We have proved the assertion of page six under (13),
for every acceptable radius. This proves Theorem 2 by
pages seven to nine.

== At most three nonzero levels

At a tested chart with $k<=3$ put
$
             S_p=sum_l frac(2D_l,s_l) lambda_l^p .
$
For $p>=1$ these moments obey the recurrence with
characteristic polynomial
$product_(D_l!=0) (T-lambda_l)$. It has degree $k$
and polynomially bounded coefficients even at
coincident or zero slopes. Thus every $S_p$ with
$k<p<=4n$ is at most $cal(E)$ times the largest of
$abs(S_1),...,abs(S_k)$. This follows by at most
$4n$ steps each of polynomial cost.

#pagebreak()
= Three levels at every scale

The binomial factors taking $S_p$ to $phi_p$ and
their reciprocals cost at most $cal(E)$ through the
same degrees. Thus either all the tested coefficients
of $Phi$ vanish or its dominant degree is at most
$k$. Indeed when the initial segment has a nonzero term the
largest modulus in the initial segment, multiplied
by $rho^k$, dominates all subsequent weighted moduli
by a factor of at least $1/(rho cal(E))$. This rules
out the first equality in (7).

For $k=1,3$ and $sigma>=exp(-n^J)$ we omitted all
nonzero levels on page seven, so the proof needs
no use of (4). Every remaining chart has (12) by
the number of zero levels. Thus (9) holds throughout.
Together with the small amplitudes on page twelve
and the two-level conclusion of #pl this finishes
Theorem 1.

== Choice of exponents

Choose $C_0$ for the first small-amplitude exclusion
of page eight. Fix all geometric and disk exponents
of #pp for the two regimes there and the bounded
omissions, and take $C$ sufficiently large for the
angular estimate and the two-level result. Choose
$a$ on page ten and $J$ large after it for the
small-amplitude argument. The powers in $cal(E)$
can then all be fixed before $M$, since the weighted
bounds use only $O(n)$ Taylor orders of functions
on fixed inverse polynomial disks, and the losses
allowed for $1/sigma$ use only $J$. Take $M$
sufficiently large, including four extra powers for
the choice on page five. The radius $R$ is used
only in proving the lower bound on a fixed disk.
In particular no loss $1/R$ occurs in the Jensen
or area estimates of #pp.

#pagebreak()
= A three-level example

Here is an example where the short coefficient tests
of #pp fail in one chart. Take internal levels and
three additional levels as follows,
$
  u_i=1/9, quad u_j=1/4, quad
  u_s=1/20, quad u_p=37/126, quad u_q=3/4 .
$
Take $c=18/23$, $A_i>0$ fixed small, and
$A_j=-c^(3/2) A_i$, using $w=sqrt(c)$ for the chart.
Use the positive $s_l$ on the exterior. Then
$
 lambda_s=lambda_p=22680/253, quad lambda_q=0, \
               mu_s=-36, quad mu_p=9072/55, quad mu_q=72/5 .
$
At $s,p,q$ take $b_l=0$ and choose $D_l/s_l$
proportional to the entries of
$
             (1,-1,(mu_p-mu_s)/mu_q).
$
Normalize to $max abs(D_l)=1$, take $sigma=1$ and
put $D_l=0$ on all other levels. We have
$Phi=0$ identically and $G(0)=0$.

Add arbitrarily many blocks of five further signed
pairs, with positive nodes in $[0.91,0.95]$, keeping
inverse polynomial gaps and taking only complete
pairs for the small quartets. Indeed the five original
positive nodes are
$
       1/3, quad 1/2, quad sqrt(5)/10, quad
              sqrt(518)/42, quad sqrt(3)/2 .
$
There are no unwanted zero sums among the signed
nodes by linear independence of
$1,sqrt(3),sqrt(5),sqrt(518)$ over the rationals
and distinctness of the two rational entries. For the
new positive nodes use independent choices on a grid
of spacing $n^(-10)$. Any unwanted sum or gap using
a new variable with nonzero coefficient excludes
only a bounded number of choices at tolerance
$n^(-11)$. A union bound over $O(n^4)$ conditions
suffices.

#pagebreak()
= The short tests at this chart

The remaining cases of the grid argument have only
original variables after deleting full pairs, so use
the same fixed separations there. All new exterior
$L_l$ are positive. The slope
$
        lambda_l=frac(1+(c-1)(u_l-u_i)/Delta,
                                  (u_l-u_i)(u_l-u_j))
$
has derivative bounded away from zero as a function
of $u_l$ on the new interval. Indeed the numerator
is a fixed multiple of $u_q-u_l$ and
$(u_l-u_q)/((u_l-u_i)(u_l-u_j))$ has derivative of
the sign of
$
              (u_q-u_i)(u_q-u_j)-(u_l-u_q)^2>0 .
$
Thus all slope gaps among the new labels are at
least an inverse polynomial.

In each block choose
$
        A_l/s_l^3 " proportional to "
               1/(product_(v!=l)(lambda_l-lambda_v))
$
using just that block in the denominator. Normalize
to $max abs(b_l)=1/2$ in the block. All magnitudes
have inverse polynomial lower bounds. By interpolation
the four moments at degrees zero to three vanish.
Hence $[U^j] H_0=0$ for $0<=j<=3$.

This chart fails (3) in #pp and cannot use its
small-amplitude test (4). It also fails (18) there,
since all positive-degree coefficients of $F_0$
and the constant of $G$ vanish. Theorem 1 here
applies with fixed sufficiently large $A,B$ and
no mesh condition. The example shows a difference
in the hypotheses of the estimates. No assertion
of a large number of physical roots follows from
these cancellations.
