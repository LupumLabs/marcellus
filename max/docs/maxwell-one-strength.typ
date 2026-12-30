#set document(title: "One free odd strength in a reflected Coulomb array")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let pa = link("maxwell-pivot-area.typ")[largest minor estimate]

= Varying one odd strength

Place signed charges on the parabola $(T,T^2,0)$
with $T=plus.minus a_l$, $0<a_1<...<a_m<=1$, and write
$
 q_(l,plus.minus)=plus.minus b_l+sigma D_l, quad
      max_l abs(D_l)=1, quad 0<sigma<=1.
$
Fix any level $h$. Fix all the sites and all $b_l$
except $b_h$. We give two bounds outside short
intervals for this *one real variable*.

+ For very small $sigma$, the same intervals work
  simultaneously for all $D_l$, including choices
  made after $b_h$ has been specified.
+ For any fixed direction $D$, one set of intervals
  works over the full range of $sigma$ subject to
  the strength bounds.

The interval count is polynomial and the total
length can be as small as $exp(-n^J)$ for any fixed
$J$, with $n=2m$. The geometry and the other
margins are specified on page two. We count all
off-plane physical equilibria including their
complex local multiplicities on the positive lifts.

For very small amplitude we make one coefficient
large in an auxiliary calculation. A limiting cubic
curve makes a matrix of Taylor coefficients injective
in the normalized components $D_l$. For larger
amplitudes we use the first stationary equations
and three further orders of the critical value.
In an aligned case an auxiliary rational function
has a pole away from the physical range.

These are deterministic estimates. They bound
maxima over the stated data outside the exceptional
intervals. The maxima over the intervals themselves
remain open.

#pagebreak()
= Statement and dependence

Fix $A,B,J>=1$, take $n$ sufficiently large,
and write $u_l=a_l^2$, $A_l=a_l b_l$. Use the
quartet geometry of page two of #pp. Thus the
signed node gaps are at least $n^(-A)$. A quartet
of distinct signed nodes with sum of modulus at
most $n^(-B)$ must use two complete levels, unless
the angular test with gap $delta$ and its mesh
condition there hold. In the first case take
$delta=1$ if no angular test is needed.

Use $abs(b_l)<=1$ and require the physical bounds
$
                 n^(-A)<=abs(q_(l,plus.minus))<=2 .           quad (1)
$
The harmless factor two instead of one in #pp
is allowed by a common scaling. Let $P$ denote
changing polynomial bounds in $n$, with powers
depending only on $A,B,J$ and earlier fixed
choices. Use a sufficiently large mesh constant
depending only on these fixed data.

*Theorem.* There is a set of at most $P$ real
intervals of total length at most $exp(-n^J)$
such that for $b_h$ outside them all off-plane
physical roots in the stated range are complex
isolated on the positive lifts and their count,
including multiplicities, is at most
$
                         n^(O_(A,B,J)(1/delta)).              quad (2)
$
There are two versions.

+ The set depends only on the fixed geometry,
  margins and $b_l$ for $l!=h$. The range is
  $sigma<=exp(-n^C)$, with $C$ sufficiently large
  depending only on $A,B,J$, and every list $D$.
+ The set can depend also on a fixed list $D$.
  The range is $0<sigma<=1$.

In both versions keep (1) and the normalization
on page one. One can intersect the interval set
with $[-1,1]$.

#pagebreak()
= Which contacts to use

We detail the reduction to scalar functions since
uniformity of the interval set uses a choice of
charts independent of $b_h$. As in #pl use
$
 Q(T)=T^4+(1-2Y) T^2-2X T+D, quad r_T^2=Q(T)!=0.
$
Here $D$ without subscript denotes a position
coordinate. Away from the site plane the physical
equations on the positive branches are the three
stationary equations of
$
                       V=sum_T q_T/r_T
$
in $X,Y,D$, with at most two heights.

Use the parameter disks on page four of #pp,
allowing a common multiplicative change at each
level and independent changes of the two strengths
scaled by $sigma$. Use the omission on pages
seven to ten of #pl to suppress contacts meeting
level $h$. All contacts needing a scalar estimate
then have two levels $i<j$ distinct from $h$.
Fix a sufficiently large exponent $K$ depending
on the geometric and strength margins. If
$
           max(abs(sigma D_i),abs(sigma D_j))>=n^(-K)
$
use the first exclusion on page three of #pp,
with exponent increased to accommodate this
threshold. It uses just the absolute sum and the
geometric estimates on page ten of the #pa.
No further smallness of $sigma$ is needed.

At the other contacts both active even components
are smaller than $n^(-K)$ and
$abs(b_i),abs(b_j)>=n^(-A)/2$. In making the
chart list we can skip any pair failing the last
lower bounds, which are independent of $b_h$.
At very small amplitude all active components
are small. The choice of $K$ for the local analytic
estimates below precedes the choice of the global
cutoff exponents.

#pagebreak()
= The scalar estimate

For such a contact take the three choices and all
exterior signs
$
       w^3=-A_j/A_i, quad c=w^2, \
       s_l^2=L_l=(u_l-u_i)(u_l-u_j) quad (l!=i,j).
$
Put $R_l=u_l^2+(1-2Y)u_l+D$, and use
$
    R_i=t^2, quad R_j=t^2 (c+z), quad X=t^2 x, \
    U=t^2, quad Z_*=t^2 z, \
    R_l=L_(l)(1+lambda_l U+mu_l Z_*) quad (l!=i,j),
$
where
$
  alpha_l=frac(u_l-u_i,u_j-u_i), quad
  lambda_l=frac(1+(c-1) alpha_l,L_l), quad mu_l=alpha_l/L_l .
$
Internal radicals use $t$ times roots near $1,w$
and exterior ones use the roots near $s_l$, for
both members of each level.

Write $p=t V$. At $t=x=z=0$ and zero active
even components, its transverse Hessian in $x,z$
has diagonal entries zero and off-diagonal
$3A_i/c$. Thus for large enough $K$ the stationary
graph $p_x=p_z=0$ is unique in a small ball,
holomorphic on fixed inverse polynomial disks by
contraction. Write $p_*$ for its value. As on page
nine of #pl it suffices to prove
$
      sup abs(cal(R))>=exp(-P), quad
          cal(R)=frac(t p'_(*)-p_*,sigma)                    quad (3)
$
on the fixed small disk in $t$ there, at the central
strengths. The upper bound $P$ throughout the
input disks follows by integrating in the even
amplitude as on page eight of #pp. The active
even terms stay small, the exterior has a factor
$t$, and at zero amplitude $p_*$ vanishes.

#pagebreak()
= A polynomial list

The chart and input disks may be shrunk by fixed
powers before fixing the collar cutoffs as in #pp.
At a small distance contact in the inner selection,
$abs(x)$ is sufficiently small by the strip width,
and the odd row picks a neighborhood of one of
the three roots $w$. Indeed let $w'$ be the
provisional square root of $R_j/R_i$ on the chosen
branches. The leading terms after multiplication by
$t^3$ are $2A_i,2A_j/(w')^3$ as on page six there,
with errors bounded by a fixed polynomial times
$abs(x)+abs(t)^3$ and the input changes.
Thus the charts used here include all required
transitions.

We need (3) only on a polynomial list. By page
ten of #pl the Laplacian error is supported on
a fixed inverse polynomial annulus in $t$ where
the ordinary ordered cycle
$
               Y_0=product_(T arrow.r T')
                                    abs((1+r_T/r_(T'))/2)
$
is at least $1/P$. The forest argument of pages
twenty and twenty-one of #pp gives a list
independent of all varying parameters. Indeed
at the exterior positive nodes discard edges
incident with $i,j$ and the bounded number of
edges having factor below $1/n$. At least $m-O(1)$
edges remain. Their product at the center roots
$s_l$ must be at least $1/P$ by the variation and
comparison estimates there. For each deletion
pattern the mean square of this product over
exterior signs is at most $2^(-m) P$. Thus there
are polynomially many possible exterior choices,
with thresholds depending only on the fixed
bounds. Use all $w$ at each retained choice.

The same restriction suffices for isolation.
On any curve a point in the support of the
negative Laplacian bound would be in a retained
chart with (3), impossible by graph uniqueness.
Elsewhere the bounded weight is subharmonic and
the compact curve argument applies as in #pp.

#pagebreak()
= From charts to intervals

Once (3) holds on this list, use the corrected
mean on pages twenty-two through twenty-five
of #pp, with the single omitted level as in #pl.
The lower bounds, with slightly increased polynomial
costs, persist at good centers sufficiently near the
input. The annulus term in Jensen then costs $P$
per retained chart. The mean over input disks is
bounded by the #pa with at most two radicals per
column. This proves (2). In particular the sizes
of the good center neighborhoods require no uniform
lower bound.

We will use the following elementary convention
about polynomial estimates. On a fixed bounded
real interval, a polynomial of degree at most
$P$ having some coefficient of modulus at least
$exp(-P)$ can be bounded below in modulus by
$exp(-n^L)$ outside at most $P$ intervals of total
length at most $exp(-n^M)$, for any prescribed
fixed $M$ and then sufficiently large $L$.
Indeed factor over the complex numbers and delete
small intervals about the real parts of the roots.
Compare the remaining values with the maximum
on the unit circle, which is at least the indicated
coefficient. Each root costs at most a constant
times the reciprocal deleted radius, also for far
roots. This proves the claim for complex coefficients
as well.

When a collection of polynomials is used we can
take $M>J$ so the total over the polynomial list
still meets the target on page two. The exponents
in a lower bound may increase in subsequent
arguments but never depend on a variable component
of $D$ in the first version, or on the value of
$sigma$ in either version.


#pagebreak()
= A matrix for every direction

First take very small $sigma$. Fix a retained chart
and write $T=b_h$ for the free coefficient in this
calculation. At zero amplitude the graph has $x=0$,
and its $z$ is given by
$
 0=A_i+A_(j)(c+z)^(-3/2)
 +t^3 sum_(l!=i,j) frac(A_l,s_l^3)
         (1+t^2 (lambda_l+mu_l z))^(-3/2) .                     quad (4)
$
Write $pi_D$ for the derivative of $p_*$ in the
amplitude at zero. By stationarity,
$
 pi_D=2D_i+frac(2D_j,sqrt(c+z)) \
    +t sum_(l!=i,j) frac(2D_l,s_l)
           (1+t^2 (lambda_l+mu_l z))^(-1/2) .                 quad (5)
$
The powers use $w$ and the roots one at zero.
The equation for $z$ has invertible derivative
$3A_i/(2c)$ there.

Take $d=12m+6$. Let $M(T)$ map the $m$ components
of $D$ to the Taylor coefficients of (5) in $t$
through degree $d$, omitting row one, that is,
the coefficient of $t^1$. Its entries are polynomials
of degree at most $d$ in $T$. Indeed the only
occurrence in (4) is multiplied by $t^3$ and solving
for successive coefficients divides just by the
constant derivative. Induction bounds the degree
of each coefficient by its order in $t$.

On $abs(T)<=2$ the ordinary inverse polynomial
disk and bounds work in (4). Thus every polynomial
coefficient in the matrix is bounded by $exp(P)$
by Cauchy estimates in both variables. We will
show that *one full minor* has a coefficient of
modulus at least $exp(-P)$.

#pagebreak()
= An auxiliary large coefficient

Let $0<kappa<1$ be very small. Evaluate (4) at
$
                    T=kappa^(-3), quad t=kappa s .
$
This is an auxiliary evaluation of the matrix and
does not use any physical strength estimate at
that value of $T$. The factor $t^3 A_h$ becomes
$a_h s^3$. At $kappa=0$ the solution is
$
   y^3=1+d_0 s^3, quad y(0)=1, quad d_0=frac(a_h,A_i s_h^3),
      quad z_0=c(y^(-2)-1).                                   quad (6)
$
Here $abs(d_0)$ and its reciprocal are at most $P$.
The contraction of page four applies to (4) on
fixed inverse polynomial disks in $s,kappa$.
Consequently
$
                     z=z_0+O(P kappa^2)
$
on a smaller such disk in $s$, since there is no
linear term in $kappa$.

Through page eleven the powers in all $P$ are
independent of the small choice of $kappa$.
Replacing $z$ by $z_0$ in only the active term
of (5) costs at most $P kappa^2 abs(D_j)$.
In the exterior we must account for losses through
degree $d$. A direct error bound in the individual
$D_l$ could be much larger than the least gain of
the matrix. We will use moments at the corresponding
powers of $kappa$.

#pagebreak()
= Scaled moments

Use the functional
$
    cal(D)(f)=sum_(l!=i,j) frac(2D_l,s_l) f(lambda_l,mu_l)
$
and for $1<=k<=m$ set
$
    U_k=kappa^(2k+1) cal(D)(lambda^k), quad
    W_k=kappa^(2k+1) cal(D)(mu lambda^(k-1)).
$
Write $N$ for the maximum of the moduli of these
numbers and of $D_i,D_j$. The conic identity on
page nine of #pp is
$
    c mu^2=lambda mu+frac(lambda+(1-c)mu,(u_j-u_i)^2).
$
It reduces any monomial of positive degree $k$
to a linear combination of the two types above
in degrees from one to $k$, with coefficient sum
at most $P^k$. There is no constant term. Each
replacement decreases the exponent of $mu$ and
has polynomial cost.

Furthermore
$
             max_l abs(D_l)<=exp(P) kappa^(-2m-1) N.          quad (7)
$
Indeed the numbers $mu_l=1/((u_j-u_i)(u_l-u_j))$
are pairwise separated and separated from zero
by $1/P$, and bounded by $P$. Interpolate the
indicator of each exterior node on these numbers
and zero, with value zero at zero. The polynomial
has degree at most $m$, zero constant and
coefficient sum at most $exp(P)$ by the product
formula. Apply $cal(D)$ after conic reduction,
and use the definition of $N$.

#pagebreak()
= The limiting list

Through degree $d$ in $s$, omitting the linear
term, the coefficients of $pi_(D)(kappa s)$ differ
by at most $exp(P) kappa^2 N$ from those of
$
 2D_i+frac(2D_j,w)y
   +sum_(k=1)^m binom(-1/2,k) s^(2k+1)
                 (U_k+c W_(k)(y^(-2k)-1)).                    quad (8)
$
To check this, expand each exterior term of (5)
by the binomial theorem. Order zero of that
expansion contributes only to the omitted row.
At order $k>=1$ the top degree part after
reduction of $(lambda+mu z)^k$ is
$
         lambda^k+c mu lambda^(k-1)((1+z/c)^k-1).
$
Indeed the top degree replacement for $mu^2$ is
$lambda mu/c$. At $k<=m$, lower degrees cost at
most $exp(P) kappa^2 N$ after applying
$kappa^(2k+1) cal(D)$ since the power has dropped
by at least two in the moments used. Replacing
$z$ by $z_0$ in the top degree costs the same by
page eight and yields the displayed expression.

At $k>m$ use (7) with $kappa^(2k+1)$ to gain at
least $kappa^2$. Only $k<=d$ are needed. The
estimates just given on an inverse polynomial
disk allow passage to coefficients through order
$d$ at cost $exp(P)$ using Cauchy estimates.
The same applies to the active term.

#pagebreak()
= Taylor rank on the cubic

After a constant rescaling of $s$ use $y^3=1+s^3$
and take $y(0)=1$. The list
$
        1, quad y, quad s, quad
        s^(2k+1), quad s^(2k+1) y^(-2k)
                        quad (1<=k<=m)                         quad (9)
$
has independent Taylor columns through order $d$.
Indeed $1+s^3$ is not a rational cube by the
simple zeros, so the cubic is irreducible. In a
relation, the largest $k$ with a nonzero coefficient
on a term having a pole gives the unique highest
pole at $y=0$, $s^3=-1$, where $y$ is a parameter.
The remaining terms are independent because $y$
is not rational in $s$.

Multiplication by $y^(2m)$ clears denominators
and gives degree at most $4m+1$. A nonzero
combination on the cubic therefore has order at
most $3(4m+1)$ at $(0,1)$ by Bézout, since $s$
is a local parameter and $y$ is a unit there.
This proves the claimed truncated independence.

The Taylor matrix of (9) is rational. All entries
are bounded by $exp(P)$ with a common denominator
dividing $3^d d!$ by the binomial formula. Hence
some full minor has modulus at least $exp(-P)$
and its inverse has norm at most $exp(P)$ by
cofactors. The column $s$ has only entry one in
row one, so we can delete that row and that
column with the same estimate for a suitable
minor.

#pagebreak()
= Uniformity in the even components

Returning from (9) to (8) rescales the variable
by a cube root of $d_0$ and changes the columns
by invertible blocks of size at most two. All
these operations and their inverses on the
truncated coefficients cost at most $exp(P)$.
In particular $abs(binom(-1/2,k))>=2^(-k)$.
Thus some coefficient of (8) in the retained
rows has modulus at least $exp(-P) N$.

Now choose $kappa=exp(-n^L)$ with $L$ sufficiently
large after the estimates of pages eight to eleven.
The error on page ten is absorbed. By (7) and
$kappa<=1$, increasing the powers to allow $L$,
$
 max abs(M(kappa^(-3))D)>=exp(-P) max_l abs(D_l)
$
for every complex vector $D$. The maximum at left
is over the retained rows. The least singular value
is at least $exp(-P)$ after a polynomial loss.
Cauchy–Binet applied to the Gram matrix gives a
full minor of modulus at least $exp(-P)$. Its degree
as a polynomial in $T$ is at most $m d$, so some
coefficient has modulus at least $exp(-P)$ since
$abs(T)=exp(3n^L)$ in this evaluation.

Apply page six to this minor in each chart. Outside
the resulting intervals, cofactors and page seven
give a lower bound $exp(-P)$ for $max abs(M(T)D)$
for every normalized $D$. On the small disk of (3)
Cauchy estimates give the same form of lower bound
for $(t partial_t-1) pi_D$. The actual $cal(R)$
differs by $O(P sigma)$ by analyticity in the
amplitude on a fixed inverse polynomial disk,
uniformly for $max_l abs(D_l)<=1$. Hence (3)
holds for $sigma<=exp(-n^C)$, choosing $C$ large
after these estimates, uniformly in $D$.


#pagebreak()
= A single exterior coefficient

We now fix $D$, taking all remaining amplitudes.
Delete a further set of intervals. In each retained chart set
$
                    H_0=2 sum_(l!=i,j) frac(A_l,s_l^3).
$
The coefficient of $b_h$ is $2a_h/s_h^3$, of modulus
at least $1/P$. Thus we can require
$
                         abs(H_0)>=exp(-n^I)                   quad (10)
$
by page six, for a sufficiently large fixed $I$.
The deletions here and on page twelve together
satisfy the count and length on page two.

Suppose both $abs(D_i),abs(D_j)<=exp(-n^L)$ with
$L$ sufficiently large after $I$ and the disks.
Temporarily set both to zero. The estimate (12)
on page fourteen of #pp now applies, using just
the constant coefficient of its odd function in
(2), namely (10). The maximum of $abs(D_l)$ on
the exterior equals one. This is a local estimate
for one chart at any amplitude. It does not require
tests at the other contacts.

Restoring the two entries changes $p$ by at most
$P sigma exp(-n^L)$ on the disks. Contraction and
Cauchy estimates give the same bound with a larger
polynomial on the change of stationary value and
its derivative on smaller disks, as on page
twenty-nine of #pp. This proves (3) in this case.

It remains to treat
$
 sigma>=exp(-n^C), quad
 max(abs(D_i),abs(D_j))>=exp(-n^L),                           quad (11)
$
in a retained chart on page four. Here $C,L,I$
have all been fixed. The rest of the proof allows
further intervals depending on $D$ but independent
of $sigma$.

#pagebreak()
= The four active charges

Assume for a contradiction that the supremum in
(3) is smaller than $epsilon=exp(-n^N)$, where
$N$ will be sufficiently large. All powers in $P$
below are independent of $N$. Cauchy estimates
on the fixed small disk give
$
      abs([t^k]p_*)<=P epsilon quad (k=0,3,6,9).
$
Let $p_(0)(x,z)$ be the part of $p$ from $i,j$,
independent of $t$. Write $x_0,z_0$ for
the stationary point at $t=0$. At that point let
$rho_(l,plus.minus)$ be the internal roots with
the factor $t$ removed. For $l=i,j$ put
$
   e_l=frac(sigma D_l,b_l), quad
   P_l^+=frac(1+e_l,rho_(l,+)^3), quad
   P_l^-=frac(1-e_l,rho_(l,-)^3), \
   M_l=frac(P_l^++P_l^-,2), quad S_l=P_l^+-P_l^- .
$
All denominators have modulus at least $1/P$.
The roots stay in small relative neighborhoods
of $1,w$ respectively, and $abs(M_l)>=1/P$.

Stationarity in $z,x$ gives
$
                  S_j=0, quad A_i M_i + A_j M_j=0 .
$
In the value $p_0$ replace each inverse root by
its square times its inverse cube. The terms in
$x_0$ then cancel by the second identity and
$
       p_(0)(x_0,z_0)=b_i S_i, quad abs(S_i)<=P epsilon .
$
In particular each $P_l^plus.minus$ may be replaced
by $M_l$ at this precision.

#pagebreak()
= Locating the active roots

Write $r=a_j/a_i$, $v_l=D_l/b_l$ at $i,j$, and put
$
  g(e)=frac((1+e)^(2/3)+(1-e)^(2/3),2), \
  e f(e^2)=frac((1+e)^(2/3)-(1-e)^(2/3),2).
$
On the small active range the branches are near
one, $f(0)=2/3$ and $f'(0)=4/81$. Use $g_l=g(e_l)$,
$h_l=f(e_l^2)$. With $lambda=M_i^(-1/3)$ near one,
the identities on page fourteen give
$
 rho_(i,plus.minus)=lambda (1 plus.minus e_i)^(1/3)
                                              +O(P epsilon), \
 rho_(j,plus.minus)=w lambda (1 plus.minus e_j)^(1/3).
$
Indeed $M_j=M_i/w^3$, and the branches follow from
the initial neighborhoods. Taking means and half
differences of the squared roots yields
$
 lambda^2 g_i=1+O(P epsilon), quad
  z_0=c(g_j/g_i-1)+O(P epsilon), \
 beta=2a_i x_0=-frac(e_i h_i,g_i)+O(P epsilon), \
             r v_i h_i-c v_j h_j=O(exp(P) epsilon).           quad (12)
$
We used (11) for division by $sigma$.

Since either $abs(v_i)$ or $abs(v_j)$ is at least
$exp(-P)$, (12) gives
$
      abs(v_i), abs(v_j), abs(beta)>=exp(-P).
$
Moreover $w$ is real and $v_i,v_j$ have the same
sign. Otherwise the last difference in (12) is
too large since $c$ has argument zero or
$plus.minus 2pi/3$ and the $h_l$ are positive.
The powers in these bounds are fixed using (11)
before taking $N$ large.

#pagebreak()
= Three further orders

Use the expansion
$
        p=p_0+t p_1+t^3 p_(3)(x,z)+t^5 p_(5)(x,z)+... .
$
The exterior terms have only odd powers, $p_1$
is constant and $p_3$ is affine,
$
  p_3=x H_0+sigma (F_1+z G), \
      F_1=-sum_(l!=i,j) frac(D_l lambda_l,s_l), quad
      G=-sum_(l!=i,j) frac(D_l mu_l,s_l).                     quad (13)
$
This follows by expanding the exterior squares
$L_l+t^2 (1+(c-1) alpha_l+alpha_l z minus.plus 2a_l x)$.

Let $H$ be the Hessian of $p_0$ at $(x_0,z_0)$.
It and its inverse have norm at most $P$. The
stationary displacement from this point is
$
           t^3 a+t^5 a_5+t^6 a_6+O(t^7),
                  quad H a + nabla p_3=0 .
$
The orders follow by stationarity and inversion
of $H$. Put $C_(j)(a)=[tau^j]p_(0)((x_0,z_0)+tau a)$.
Then
$
      [t^3]p_* &= p_(3)(x_0,z_0), \
      [t^6]p_* &= -C_(2)(a), \
      [t^9]p_* &= p_(9)(x_0,z_0)+C_(3)(a).                     quad (14)
$
At order six use $nabla p_3 dot a=-a^top H a$.
At order nine $a^top H a_6$ cancels
$nabla p_3 dot a_6$. No order four displacement
can couple to $p_5$, and $p_3$ has no quadratic
part. In particular the cubic term in the last
identity needs comparison with the exterior
coefficient $p_9$ at the stationary point.

#pagebreak()
= An exact alignment

First consider the auxiliary case
$
       w^2=c=r, quad b_j=-w b_i, quad D_j=-w D_i.             quad (15)
$
Use (10), (11) and the bounds on $abs(v_i)$ from
page fifteen. All calculations in this case are
local. It is enough to keep the physical bounds
up to fixed factors, as we will slightly change
$b_j,D_j$ to reach (15).

We show that if the three coefficients in (14)
have moduli at most $eta=exp(-n^F)$, for $F$
sufficiently large, then $b_h$ is in a further
short interval set independent of $sigma$.
All $P$ in this calculation are independent of $F$.

Put
$
   e=sigma v_i, quad q=((1+e)/(1-e))^(1/3), quad
                 beta=frac(1-q^2,1+q^2) .
$
This is the real cube root close to one. The
stationary point and the inverse cube factor
of page fourteen are exactly
$
    x_0=beta/(2a_i), quad z_0=0, quad
    M=M_i=frac(1-e,(1+beta)^(3/2)).
$
Indeed $p_(0)(x,0)=0$ identically by (15). The roots
at the second level are $w$ times those at the
first, with the same relative change. The equation
$S_j=0$ reduces to their within-level ratio being
$q$, which gives this $beta$.

By (10), (13), (14) we have $abs(F_1)>=exp(-P)$,
since $abs(beta)>=exp(-P)$ and $sigma<=1$.
If this margin fails we need no interval for this
case.

#pagebreak()
= Fixing the third coefficient

Write $H_0=H_*+m_h b_h$ with $m_h=2a_h/s_h^3$.
By the third order estimate,
$
 b_h=T(q)+O(exp(P) eta), quad
 T(q)=frac(-2a_i sigma F_1/beta-H_*,m_h),
       quad sigma=frac(q^3-1,(q^3+1)v_i) .
$
The function $T(q)$ is rational with removable
singularity at one. On $9/10<=q<=11/10$ both
its modulus and its Lipschitz constant are bounded
by $exp(P)$. This interval contains the full small
active range.

Use $T(q)$ in place of $b_h$ in (14), allowing a
complex number. At the point under consideration
it is still bounded by two. The change in each
coefficient is at most $exp(P) eta$ by the formulas
on page sixteen since $H$ is unchanged. Thus we
can use
$
                       x_0 H_0=-sigma F_1 .
$
The Hessian in the aligned case is
$
       H=mat(0,L_0;L_0,B_0), quad
         L_0=frac(3A_i M,c(1-beta^2)), quad
         B_0/L_0=-x_0/c .
$
For the off-diagonal entry differentiate $p_0$
in $z,x$ and use $P_j^+=P_j^-=M/w^3$.
It gives $3A_i M/(2c)$ times
$(1-beta)^(-1)+(1+beta)^(-1)$. For the last entry
use the second $z$ derivative and the difference
of the same reciprocals, with prefactor
$-3b_i M/(4c^2)$.

#pagebreak()
= The sixth and ninth coefficients

Write $a=(X,Z)$ on page sixteen. Then
$
    Z=-H_0/L_0, quad X=-sigma G/L_0+B_0 H_0/L_0^2.
$
The sixth coefficient is
$
 -C_(2)(a)=-frac(sigma H_0,L_0)(G-F_1/(2c)).
$
Thus $G=F_1/(2c)+O(exp(P) eta)$ by (10), (11),
and
$
                 X=frac(x_0,2c) Z+O(exp(P) eta).
$
For computing $C_3$ we may omit this error at
the same cost.

To compute the cubic, set $d=tau Z/c$ and evaluate
$p_0$ at $x=x_(0) (1+d/2)$, $z=c d$. Divide the
second pair of squares by $c$. At the first pair
the squares are $1 minus.plus beta minus.plus beta d/2$.
The second pair adds $d$ to these. With the opposite
charges after scaling, the coefficient of $d^3$
is
$
 frac(5 b_i M,16)
  (frac((1-beta/2)^3-(-beta/2)^3,(1-beta)^2)
                     -frac((1+beta/2)^3-(beta/2)^3,(1+beta)^2))
  =frac(5b_i M beta,16(1-beta^2)^2).
$
Indeed each numerator in parentheses is
$(1+3(1 minus.plus beta)^2)/4$. Return to the
variable $tau$ by multiplying by $(Z/c)^3$.
By page eighteen this gives
$
       frac(C_(3)(a),sigma)
          =frac(5 sigma^2 (1-beta^2)F_1^3,54b_i^2 M^2 beta^2)
                                   +O(exp(P) eta).            quad (16)
$

#pagebreak()
= A pole outside the physical range

Put $gamma_l=a_l/(a_i L_l)$, $d_(l,plus.minus)=
lambda_l minus.plus gamma_l beta$. Then
$
 frac(p_(9)(x_0,0),sigma)=binom(-1/2,4)
   sum_(l!=i,j) frac(1,s_l) (
        D_(l)(d_(l,+)^4+d_(l,-)^4)
      + frac(b_l,sigma) (d_(l,+)^4-d_(l,-)^4)).
$
Here $b_h=T(q)$. Add this expression to the main
term on the right of (16) and denote the result
by $R(q)$. It is rational in $q$. To see this
explicitly, use
$
         frac(sigma^2,b_i^2 M^2)
              =frac((q^3-1)^2,4D_i^2)(frac(2,1+q^2))^3.
$
At $q=-1$ this last expression equals $1/D_i^2$,
and $beta$ has simple zero with derivative one.
Each difference of fourth powers has a factor
$beta$. Thus the exterior term is regular at $-1$,
since $1/sigma$ and $beta T(q)/sigma$ are regular
there. It follows that
$
              lim_(q arrow.r -1) (q+1)^2 R(q)
                                   =frac(5F_1^3,54D_i^2) .
$
The modulus is at least $exp(-P)$.

At $q=1$ all singularities are removable by
the same factors, now using regularity of
$beta/sigma$ and $sigma/beta$. The denominators
after cancellation are fixed products of powers
of $1+q^2$, $1+q+q^2$, $q+1$, up to scalar factors.
Their degrees are absolutely bounded, as is the
degree of the numerator, since all terms in the
sum use the same fixed rational functions.

#pagebreak()
= Deleting the aligned intervals

Use a common polynomial denominator for $R$,
with the factor $(q+1)^2$ and the other factors
on page twenty to fixed sufficient powers. This
polynomial has bounded modulus on the physical
interval of page eighteen. The numerator has
modulus at least $exp(-P)$ at $q=-1$ by the pole
calculation, hence has a coefficient of modulus
at least $exp(-P)$.

On the other hand (14), (16) and (11) give
$
                       abs(R(q))<=exp(P) eta
$
at the point being tested. Use page six on the
numerator. For a fixed $J_*$ sufficiently large
after the cost of the Lipschitz bound on $T$ and
after $J$, we may cover the possible $q$ by a
bounded number of intervals of total length at
most $exp(-n^(J_*))$ by choosing $F$ large
enough. Take the real projections of their images
under $T$ and enlarge by $exp(P) eta$ at each
end. This covers every possible real $b_h$ in
the aligned case by page eighteen, with total
length at most $exp(-n^(J+1))$ per chart.

The polynomials and the functions $T$ used here
depend on the chosen aligned data and exterior
direction, with no dependence on the amplitude.
The test uses values of $q$ away from one only
as a rational identity. No continuation of a
physical stationary graph to these values and
no strength bound there are required.


#pagebreak()
= Transferring to the alignment

Take $F$ as on page twenty-one and then set
$chi=exp(-n^R)$ with $R$ sufficiently large after
$F$.
Take $N$ in $epsilon$ sufficiently large after
all these choices. First suppose
$
                        abs(v_i^2-v_j^2)<=chi .
$
The lower bounds and sign on page fifteen give
$abs(v_i-v_j)<=exp(P) chi$. Since $f$ is analytic
on a small fixed disk and bounded away from zero,
(12) gives $abs(c-r)<=exp(P) chi$. Use
$
     w^*="sign"(w) sqrt(r), quad
     b_j^*=-w^* b_i, quad D_j^*=-w^* D_i .
$
These changes of $w,b_j,D_j$ have size at most
$exp(P) chi$, since $b_j=-w^3 b_i/r$. The powers
in these comparisons are independent of the
exponent of $chi$.

Use the new chart with $c^*=r$ and the same
exterior signs. The coefficients on page fourteen
change by at most $exp(P) chi$ by the inverse
polynomial analytic disks and contraction, or
directly by (13), (14). The active odd strengths
are still bounded away from zero by $1/P$, the
active even strengths remain small and (10) has
not changed. In particular the moduli in (14) for
the changed input are at most $eta$. Thus use the
intervals constructed on pages seventeen through
twenty-one for this choice of aligned data, which
is independent of $sigma$ and $b_h$.

#pagebreak()
= Separated active ratios

Suppose now $abs(v_i^2-v_j^2)>chi$. Put
$s=sigma^2$, $a=v_i^2$, $b=v_j^2$. By (12),
$
       abs(frac(f(a s),f(b s))-frac(c v_j,r v_i))
                                          <=exp(P) epsilon .
$
On the interval of $s$ with $a s,b s$ sufficiently
small and nonnegative, the quotient has derivative
of constant sign and modulus at least a fixed
multiple of $abs(a-b)$. Indeed its logarithmic
derivative is
$
             a frac(f'(a s),f(a s))-b frac(f'(b s),f(b s)).
$
The derivative in $u$ of $u frac(f'(u s),f(u s))$
is close to $frac(f'(0),f(0))>0$ when $u s$ is small.
The active threshold $K$ ensures this on the
entire required interval.

Thus all possible $s$ satisfying the smallness
assumption of page fourteen are contained in one
interval of length at most $exp(P) epsilon/chi$.
By (12), $x_0/sigma$ and $z_0$ are, to within
$exp(P) epsilon$, fixed functions of $s$ with
Lipschitz constants at most $P$. Indeed $g$ is
even and $e_i/sigma=v_i$. Also $abs(x_0/sigma)$
is at least $exp(-P)$. Hence by (13), (14),
$
          H_0=-frac(F_1+z_0 G,x_0/sigma)+O(exp(P) epsilon).
$
The possible values of $H_0$ have diameter at most
$exp(P) epsilon/chi$. Since this is affine in
$b_h$ with slope bounded below in modulus by
$1/P$, one real interval of length at most
$exp(-n^(J+1))$ suffices by the choice of $N$.

#pagebreak()
= Maxima and the exceptional sets

Take the union of the interval sets over the
retained charts. The exponents before page twelve
were fixed independently of all even components,
including the amplitude. The choice on page
thirteen for (10) is also independent of them.
The remaining chart estimates use an ordered
choice of the following thresholds.

+ The bounds in (11) come from the tiny amplitude
  estimate and the comparison with two zero
  components.
+ In the aligned test choose $eta$ small enough
  after those bounds, including the image costs
  on page twenty-one.
+ The threshold $chi$ is sufficiently small after
  $eta$ for the comparison on page twenty-two.
  Finally take $epsilon$ sufficiently small after
  $chi$, also for the interval length on page
  twenty-three.

All powers depend only on $A,B,J$. These deletions
still have total length at most $exp(-n^J)$ since
the chart count is polynomial. This proves (3)
and hence the second version of the theorem.

In particular if the maximum for fixed odd data
over all even directions at very small amplitude
exceeds (2), the odd strength at *every* level
must belong to the exceptional intervals computed
from the others. The analogous conclusion holds
for the maximum over all amplitudes with one
direction fixed. The latter interval sets can
depend on that direction. No independence among
the exceptional restrictions at different levels
is asserted. In the second version one can include
polynomially many prescribed directions by taking
a union with a slightly increased length exponent.
