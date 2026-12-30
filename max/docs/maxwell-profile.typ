#set document(title: "A transverse jet profile for a weak Coulomb tail")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.35pt, lang: "en")
#set par(leading: 0.74em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let green = link("maxwell-green-corridor.typ")[Green corridor argument]
#let planes = link("maxwell-harmonic-planes.typ")[harmonic plane estimate]
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let weak = link("maxwell-weak-core.typ")[weak core estimate]
#let pref = "../proofs/Max/Hypotheses/PolyMax/"
#let dist = link(pref+"Annulus/Distance.lean")[complex distance estimate]
#let split = link(pref+"Splitting/Strength.lean")[strength regularization]
#let cant = link("maxwell-cantor.typ")[planar cluster obstruction]
#let ii = math.upright("i")
#let grad = math.nabla
#let poly = math.op("poly")
#let ord = math.op("ord")
#let tr = math.op("Tr")
#let dis = math.op("dist")
#let tng = math.cal("X")

= A subexponential count with a very weak tail

Take $n>=4$ distinct real sites $p_i$ in the unit ball of
$RR^3$ and real signed strengths. Count isolated off-site
zeros of
$
      F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3) .
$
For $L>=log n$ assume every four distinct columns among
$
        P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1)
$
give a matrix of least singular value at least $exp(-L)$.
Normalize the largest absolute strength to one.

*Theorem.* There is an absolute polynomial $P$ with positive
coefficients such that for any $1<=m<=n$, if after relabeling
$
  abs(q_i)>=exp(-L) &quad (i<=m), \
  0<abs(q_j)<=exp(-P(m)n L) &quad (j>m),
                                                quad (1)
$
the count is at most
$
             exp(P(m) sqrt(n L (m+L))) . quad (2)
$
There is no condition on separation or derivatives at the
zeros. No comparison among the last $n-m$ strengths is used.

For instance, take $L=A log n$ with fixed $A>=1$. For any
fixed $epsilon>0$, if $m=n^(o(1))$ and the tail is at most
$exp(-n^(1+epsilon))$, the bound is $exp(n^(1/2+o(1)))$.
There is also an absolute $c>0$ allowing $m<=n^c$ and a
tail at most $exp(-n^2)$ with a subexponential conclusion.

Page twenty-nine allows a smaller gap and states the
stronger conclusion for data on separate scales.
The proof is on paper. Its central issue is to replace a
transverse derivative hypothesis by a finite jet estimate.

#pagebreak()
= Strategy

Call the first $m$ labels strong. On complexifying the
problem we hold their strengths fixed and vary the remaining
ones on a product of annuli. This restriction matters for the
#cant. The #green assigns harmonic weights on curves defined
using two transverse equations. These can then be transferred
to the actual moving solutions to select the desired signs
of the square roots. It starts with two substantial derivatives
of the field.

Here a real start provides only two transverse variables
in which a jet quotient has bounded dimension. We convert
this into a finite family of scalar polynomials in each
variable separately, modulo the strong equations and a small
local error. We use determinants so the coefficients vary
holomorphically. A weighted maximum of the coefficients
selects two new equations with well conditioned *scaled*
linearizations. Their two scales need not be comparable.

The maximum can change along a curve. We transfer a weight
only where this maximum, combined with several denominators,
has risen by less than a fixed amount. At a higher value we
use other curves and join the weights by taking maxima. There
are only polynomially many levels in $m$.

The new scales are too small for the covering argument
in the original proof. We will attach a short strip to
a possibly complicated upper level set of a Green function.
Then we will use disks of variable sizes on algebraic curves.
In particular we can afford inverse derivatives as large
as $exp(poly(m)n L)$.

The letter $C$ denotes varying absolute positive constants,
and $poly(m)$ denotes varying upper bounds by absolute
polynomials with positive coefficients.

#pagebreak()
= A global coordinate for complex solutions

We first count regular roots for affinely spanning sites and
generic strengths as on page three of the #ann. On a complex
solution use
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
 sum_i a_i (x-p_i)/r_i^3=0
$
with bilinear dot product. Take $a_i=q_i$ for $i<=m$ and
$1/(2n)<abs(a_j/q_j)<2n$ otherwise. Use Euclidean Hermitian
norms. Translate by $p_1$, writing $b_i=p_i-p_1$, and put
$
 z=(x-p_1)/r_1^2, quad v_i=r_i/r_1, quad v_1=1, \
 G_i=1-2 b_i dot z+norm(b_i)^2 z dot z=v_i^2, quad
 d_i=z-(z dot z)b_i .
$
Then
$
       sum_i a_i d_i/v_i^3=0 . quad (3)
$
Set $Z=(z,v_2,...,v_m)$ and $A=(z,(1/G_i)_(i<=m))$.
For all such solutions,
$
                           norm(A)<=exp(C L) . quad (4)
$
Indeed the #dist applied at each strong label gives
$abs(v_j)<=exp(C L)$ for all $j$ and
$abs(1/v_i)<=exp(C L)$ for $i<=m$. The normalized null
vector $(z dot z,z,1)$ pairs with the translated columns to
give the $G_j$. The four-column estimate for null vectors
on page three of the #green gives (4). Translation is a
linear change on the columns with bounded inverse.

We work on the strong graph $v_i^2=G_i!=0$ for $2<=i<=m$.
Here $z$ is a local holomorphic coordinate system, including
where $z dot z=0$. Fix $R=exp(C L)$ sufficiently large that
$norm(A)<=R/100$ in (4).

#pagebreak()
= Two lists of equations

On the strong graph define $f=sum_(i<=m) q_i d_i/v_i^3$.
We use either of the following lists $u$ of scalar functions.
The set $J$ in each case specifies the weak denominators used.

+ Take the three components of $f$, with $J={m+1,...,n}$.
+ For one weak index $o$ omit $o$ from $J$ and use the six
  components of $G_o^2 f$ and $d_o times f$, where $times$
  denotes the vector cross product.

At every actual lift with $norm(A)<=2R$ and
$abs(G_j)>=exp(-T)$ for $j in J$, equation (3) gives
$
             norm(u)<=exp(C T) max_(j>m) abs(q_j) , quad (5)
$
for $T>=L$. An empty maximum here means zero. In the second
case the cross product kills the omitted term and
$G_o^2/v_o^3=v_o$ is bounded by $exp(C L)$ regardless of how
small the omitted distance is. No shell near that site will
have to be treated separately.

Write $z$ in real orthonormal coordinates $(y_1,y_2,t)$.
For an integer $Q$ let $N_Q=binom(Q+2,2)$ and form the matrix
with columns given by the Taylor coefficients through order
$Q$ in $w=(w_1,w_2)$ of
$
         w^alpha u_(l)(y+w,t), quad abs(alpha)<=Q .
$
Include degree zero. The rows are indexed by the $N_Q$
monomials, and the sheets are the local strong branches at
$Z$. Put
$
 K=binom(2m+6,2), quad Q=10^6 (K+2)^2 .
$
All these choices are independent of $n$ outside $m$.

#pagebreak()
= The only real jet input

By the #planes, at every real physical start there is a
choice of list and frame and a minor $chi$ of size $N_Q-K$
in this matrix such that
$
 abs(chi)>=exp(-poly(m)L), quad
 min_(j in J) abs(G_j)>=exp(-poly(m)L) . quad (6)
$
Omit the second inequality if $J$ is empty. Indeed the real
point $z$ satisfies (4), every pair of sites is separated by
$exp(-C L)$, and we can enlarge $L$ by an absolute factor
for this application. At most one weak squared distance can
be extremely small. Use the second list in that case.

On $norm(A)<=3R$ the strong roots have charts of radius at
least $exp(-C L)$ with functions $u_l$ bounded by
$exp(C L)$. Hence the minors and their first derivatives,
including derivatives in the frame, are bounded by
$exp(poly(m)L)$ by Taylor estimates. A frame net of size
$exp(poly(m)L)$ therefore suffices after adjusting (6).
All choices of lists, frames and minors together cost at
most $exp(poly(m)L)$.

Fix one such choice. Use the holomorphic function
$
             gamma=c_0 chi product_(j in J) G_j ,
$
where $c_0=exp(-poly(m)n L)$ is sufficiently small that
on $norm(A)<=3R$,
$
   abs(gamma)<=min(1,abs(chi)), quad
   abs(gamma)<=abs(G_j) quad(j in J), quad norm(D gamma)<=1.
$
This follows directly by the product rule. At assigned
starts $log abs(gamma)>=-poly(m)n L$.

#pagebreak()
= Scales

Take
$
              T=P_(0)(m)n L, quad rho=exp(-T),
$
with $P_0$ a sufficiently large absolute polynomial. In
particular take $log abs(gamma)>=-T/1000$ at assigned starts.
We can and do take $T$ larger than $10^6 N_Q^3$ times any of
the preceding polynomial bounds for *logarithms* including
the chart and Taylor estimates. We will choose the polynomial
in the tail condition (1) last.

Here are convenient conventions for the rest of the proof.
An upper bound $exp(poly(m) T)$ may use a different absolute
polynomial each time. The polynomial is independent of $n,L$.
In choosing further constants we never require a bound of
this type to be absorbed in $exp(T)$. We use the separate
letter
$
                      B=P_(1)(m)(1+L)
$
for logarithms of algebraic degrees and counts of choices.
We can enlarge $P_1$ as needed. These logarithms will
come from fixed powers of $n$, from the frame net, from degrees $exp(poly(m))$,
and from fixed powers of $T$. Thus $B$ can always be taken
of this form. We allow factors $poly(m)$ outside $B$.
For convenience take $P_0$ also large enough that $B<=T$.
Only polynomial degrees and fixed powers are involved here.
Increasing $P_0$ does not affect degrees and adds at most
$O(log P_(0)(m))$ to the logarithmic costs from $T$.

The principal cost will be $exp(poly(m) sqrt(T B))$.
This is bounded by (2), after increasing its polynomial,
since $T=P_(0)(m)n L$ and $B<=poly(m)(m+L)$.

#pagebreak()
= Scalar certificates

Fix $i=1$ or $2$. The unknown coefficients now specify
a polynomial $p$ in $w_i$ of degree at most $K$ and a list
of polynomials $a_l$ in both variables of degree at most
$Q$. Let $N$ be the number of coefficients, $N<=8 N_Q$.
Use a matrix $M_i$ with $N$ columns. Its rows consist of
the identity matrix and the linear functionals
$
      exp((Q/2-abs(alpha)) T)
      [w^alpha] (p(w_i)-sum_l a_(l)(w) u_(l)(y+w,t))
                    quad (abs(alpha)<=Q). quad (7)
$
Here $[w^alpha]$ denotes coefficient extraction. Thus a
coefficient vector bounded by one on these rows represents
a scalar polynomial by multiples of our equations with a
small residual at scale $rho$.

Let $Lambda_i$ be the largest absolute $N$-row determinant.
With $E_j$ the row extracting $p_j=[w_i^j]p$, write
$
 H_(i,j,I)=det mat(I; E_j), quad
 J_(i,j)=max_I abs(H_(i,j,I)),
$
where $I$ ranges over ordered lists of $N-1$ rows of $M_i$.
In the determinant $E_j$ is appended at the bottom.
All the maxima are at least one using identity rows.
If $s_j$ is the supremum of $abs(p_j)$ among the vectors
bounded by one on all the rows, then
$
       J_(i,j)/Lambda_i <= s_j <= N J_(i,j)/Lambda_i. quad (8)
$
The upper bound follows by expanding $E_j$ in maximal
determinant rows. For the lower bound take the cofactor
vector of a maximizing $I$, divided by $Lambda_i$.

#pagebreak()
= The profile

If $abs(gamma)>=exp(-T)$, the image of the jet matrix
on page four contains a nonzero polynomial of degree at
most $K$ in $w_i$ alone. Indeed the $N_Q-K$ columns in the
minor and this $(K+1)$-dimensional polynomial space must
intersect nontrivially. Normalize the largest coefficient
of this polynomial to one. By the minor and Cramer's rule
the multiplier coefficients can be taken at most $exp(2T)$,
using our choice of $T$. The residual rows then vanish.
Consequently
$
                 max_j J_(i,j) >= exp(-3T) Lambda_i . quad (9)
$
On actual solutions here, by (5) we may require
$norm(u)<=exp(-Q T)$ throughout, by (1). Thus the row for the
constant term and (8) give
$J_(i,0)<=2 exp(-Q T/2) Lambda_i$.

Put, for $0<=j<=K+1$,
$
 B_j=1000 (K+1-j)^2 T, quad
 P_i^* =max_(0<=j<=K) exp(B_j) J_(i,j) .
$
We use the star to distinguish these maxima from the site
columns. By (9), on actual solutions in the stated range
a maximizing $j$ is positive. On the strong chart
$norm(A)<=3R$ we have
$
          1<=P_i^*<=exp(C_0 T), quad C_0=10^3 N Q,
$
by (7) and the elementary determinant bound. Choose
$D=10^4 C_0$ and define the real profile
$
         Phi=log(P_1^* P_2^* abs(gamma)^D) ,
$
using minus infinity at zeros. It is at least $-D T/1000$
at assigned starts and at most $2 C_0 T$ everywhere here.

#pagebreak()
= Almost invariant rows under translation

For a displacement $delta$ in the two variables with
$norm(delta)<=exp(-3T)$, continue the strong branches
from a strong graph point $Y$ to $Y'$ at $y+delta$ with the same $t$.
Use these estimates at $norm(A(Y))<=2R$. For fixed $i,I$
abbreviate $H_j=H_(i,j,I)$ and $J_j=J_(i,j)$. Then
$
 H_(j)(Y') =
 sum_(a=0)^(K-j) binom(j+a,j) delta_i^a
          (H_(j+a)(Y)+E_(j+a)') , quad (10) \
              abs(E_l')<=exp(2T)norm(delta) J_(l)(Y).
$
Here the error symbols are scalars.

Indeed translate the coefficient vector of all polynomials
by $w mapsto w+delta$. This triangular change has determinant
one. The identity rows change by combinations of identity
rows, with sum of absolute coefficients of the change at most
$exp(T/4) norm(delta)$. The residual in (7) translates as a
function of $w$. The contribution from its Taylor polynomial
through $Q$ to each weighted row therefore differs from that
row by a combination of residual rows with sum of absolute
coefficients at most $exp(3T/2) norm(delta)$, by binomial
expansion with displacement $delta/rho$.

The Taylor tail contributes a combination of identity rows.
For order $a=abs(alpha)<=Q$, the sum of absolute coefficients
is at most
$
 exp(T/4) exp((Q/2-a)T) norm(delta)^(Q+1-a) <=norm(delta).
$
Use the page five chart bounds and the geometric series
after translation. More explicitly, at degree $h>Q$ the
unweighted coefficient sum after taking the indicated row
is at most $exp(C h L) norm(delta)^(h-a)$, including the
binomials. The choice of $T$ gives the displayed bound.

#pagebreak()
= Independent scales

Finally the appended row in (10) translates exactly by
the binomial formula. Multilinearity in all other rows
bounds the error factor by
$(1+exp(7T/4) norm(delta))^(N-1)-1$, proving (10).

For any two choices $j_i in {1,...,K}$, $I_i$ define
$
 h_i=exp(B_(j_i)) H_(i,j_i,I_i), quad
 g_i=exp(B_(j_i)) H_(i,j_i-1,I_i), \
 r(j)=exp(-(B_j-B_(j+1))-20 T), quad sigma_i=r(j_i).
$
The two radii $sigma_i$ are coordinate scales unrelated to the
complex distances. In the closed polydisk
$abs(delta_i)<=2sigma_i$ for both $i$ we have
$
 abs(h_(i)(Y')-h_(i)(Y)) &<= exp(-15T) P_(i)^(*)(Y), \
 abs(g_(i)(Y')-j_i delta_i h_(i)(Y)) &<=
                   exp(-15T) sigma_i P_(i)^(*)(Y). quad (11)
$
For the first estimate, terms in (10) with $a>=1$ cost,
apart from binomials and the small error factor,
$
    exp(B_j-B_(j+a)) (2r(j))^a <= (2 exp(-20T))^a ,
$
since $B_j-B_(j+1)$ decreases with $j$. The term with
$a=0$ has just the row error, at most $exp(-900T)$ times
the maximum here. For the second estimate the constant
term costs at most
$
  2 exp(B_j-B_(j-1)) <= 2 r(j) exp(-1980T)
$
by the second difference of the weights. The linear term
has the same row error as before, and the higher terms
satisfy the first geometric bound times $2 r(j)$ after
reducing the power by one. This proves (11) since even
$2^K<=exp(T)$.

#pagebreak()
= Selecting a curve

Divide the profile range into bands $b<=Phi<b+T$, where
$b$ is an integer multiple of $T$ and $b>=-D T/100$.
These bands cover every assigned real start. We will work
on each band with actual complex solutions as well.
Group the solutions by choices attaining both maxima
$P_i^*=abs(h_i)$. These choices exist with positive $j_i$
by pages five and eight, since
$Phi>=-D T/100$ implies $abs(gamma)>=exp(-T/10)$.

Fix a band and these choices. Define
$
 Xi=h_1 h_2 gamma^D, quad d=det frac(partial(g_1,g_2),partial(y_1,y_2)).
$
Use the smooth open algebraic curve in the strong graph
$
                     g_1=g_2=0, quad d!=0 . quad (12)
$
It is enough to retain the components meeting this open
condition. The projection $t$ is a local parameter there.

For every solution in the group at $Y$, (11) gives a
point $P$ of (12) over the same $t$, with
$
      abs(y_(i)(P)-y_(i)(Y))<=exp(-10T)sigma_i, \
      abs(Xi(P))>=exp(b-T/4), quad abs(d(P))>=exp(-D T).
                                                        quad (13)
$
Indeed center and rescale the two disks by $sigma_i$ and
divide the two equations by $j_i sigma_i h_(i)(Y)$. The result
is the identity plus a holomorphic error bounded by
$exp(-15T)$ on the double polydisk. On the unit polydisk
the error has derivative below $exp(-14T)$ by Cauchy's
estimate. Contraction gives the point, and the derivative
there gives the determinant bound since $P_i^*>=1$.
The first line of (11) and the bounds for $gamma$ give
the remaining inequality.

#pagebreak()
= A uniform overlap criterion

For this same curve take candidates $Y'$ in (12) satisfying
$
       norm(A(Y'))<=2R, quad abs(Xi(Y'))>=exp(b-T)/2.
                                                        quad (14)
$
An actual solution at $Y$ is nearby if it has the same $t$,
the branches agree for the strong coordinates, and
$abs(y_(i)(Y')-y_(i)(Y))<=sigma_i$ for both $i$. Suppose
$
                        Phi(Y)<b+4T .
$
Then there is at most one nearby candidate. If one exists,
both distances are below $exp(-5T)sigma_i$. Also
$Phi(Y)>=b-2T$.

To prove this, (14) and the profile upper bounds give
$abs(gamma(Y'))>=exp(-T/10)$. By the derivative bound for
$gamma$, the values at $Y$ and $Y'$ have ratio within
$exp(-500T)$ of one, still within $exp(-400T)$ after taking
power $D$. Now (11) gives
$
           abs(h_(i)(Y'))<=(1+exp(-15T))P_(i)^(*)(Y).
$
These inequalities give $Phi(Y)>=b-2T$. In the other
direction the upper cutoff at $Y$ and (14) give
$
                  abs(h_(i)(Y'))>=exp(-6T) P_(i)^(*)(Y)
$
for each $i$, by using the upper bound for the other index.
Thus $abs(h_(i)(Y))>=exp(-7T) P_(i)^(*)(Y)$. Apply the same
rescaling as on page eleven. The error on the double
polydisk is now at most $exp(-8T)$, still giving uniqueness
and both strict margins.

This proves the overlap criterion even when the chosen
determinants no longer maximize the profile at the moving
point. It will permit transfer up to a fixed higher band.

#pagebreak()
= Degree and local bounds

The number of equation, frame, minor, band and row choices
is at most $exp(C B)$, enlarging $B$ as on page six.
The curve (12) has degree at most $exp(poly(m))$ summed
over its components. In fact all truncated derivatives of
the strong terms are obtained using $v_i^2=G_i$ and ordinary
differentiation, with denominators dividing a common product
of powers of the strong $v_i$ of degree $poly(m)$. The same
holds for (7) and for the determinants and their first two
derivatives, except for $Xi$, which also uses the product
of at most $n$ quadratic polynomials raised to power $D$.
The cleared degrees are $poly(m)$ or, for $Xi$, at most
$n poly(m)$. These claims follow also by expanding each
$v_i^(-3)$ on the chart by the binomial series through
$Q+2$. Apply ordinary Bézout with the $m-1$ strong
quadratics and two cleared equations, using $d!=0$ for
proper intersection locally.

All these functions and derivatives through any further
fixed order have size at most $exp(poly(m) T)$ on
$norm(A)<=2R$ by their formulas. The derivatives are taken
in $z$ on the strong graph. At a point $P$ from (13)
we therefore have a disk of $t$ values of radius at least
$exp(-poly(m)T)$ with an analytic inverse on (12), by
ordinary quantitative inversion as on page five of the
#green. Shrinking it within this convention keeps
$norm(A)<=R/20$ and preserves both lower bounds in (13)
up to factors of two. Here we used (4) and the very small
displacements in (13).

The degree bounds apply also to valencies of all these
rational functions on each curve component unless constant.
We record the details of the surface estimates needed next.

#pagebreak()
= Keeping a definite escape probability

Work on (12) from one launch $P$ as in (13). Take $D_1$
a sufficiently large absolute polynomial in $m$. Define
$
          W=(A/R, exp(b-T/2)/Xi, exp(-D_1 T)/d).
$
Let $Omega$ be the component containing $P$ of $norm(W)<b_0$
for a regular value $1<b_0<2$. Its closure is compact, with
real analytic boundary, since the bounds keep all strong
denominators, $Xi$ and $d$ away from zero. In particular
(14) holds on the closure. A compact curve without boundary
would contradict the maximum principle. On the initial disk
of page thirteen $norm(W)<=1/8$.

Let $g$ be the positive Green function of $Omega$ with pole
$P$ as on pages seven and eight of the #green. We claim
that the harmonic measure from $P$ of $norm(A)>=R/2$
on the boundary is at least
$
                       p_0=1/(1000 D) .
$
Indeed $log abs(Xi)$ is harmonic and at most $2C_0 T$.
Its value at $P$ is at least $b-T/4$, so the boundary portion
where $log abs(Xi)>b-T/3$ has measure at least $4p_0$,
by comparison of the mean with these two bounds.
The boundary portion where $log abs(d)<-D_1 T/2$ has
measure at most $p_0$, by the same mean identity using
$log abs(d(P))>=-D T$ and the upper bound $poly(m)T$
for $log abs(d)$ from page thirteen. Take $D_1$ large
in comparison with those polynomials and $D^2$.
Where both favorable inequalities hold, the last two
entries of $W$ are so small that $norm(A)>=R/2$.

#pagebreak()
= Weighted critical points

We give the changes to the #green, including the dependence
on the small probability $p_0$. For $eta=exp(-C_2 B)$ with
large absolute $C_2$, the following estimates hold.
$
 integral_Omega norm(grad(A/R))^2 &<=exp(C B), \
 sum_(g>=eta/4) g ord(partial g)&<=poly(m)T. quad (15)
$
The second sum is over the critical points of $g$.
The first assertion follows by integrating coordinate
valencies as on page six of that argument. Here and below
take $B$ large enough to include $log(1/p_0)$.

For the second use the holomorphic tangent field $tng$ on
(12) from the signed maximal minors of the two rows
$D g_i$ in $(y,t)$, with $tng t=d$. Use the subharmonic
function
$
                         log abs(2 partial g(tng))-g .
$
It extends at $P$ with value bounded below by $-poly(m)T$
from (13) and $g<=log(4R/abs(t-t(P)))$, by comparison
with a disk. It is bounded above by $poly(m)T$ on
$eta/16<=g<=eta/8$. Indeed the flow of $tng$ stays in the
surface and avoids $P$ on complex time disks of radius
$exp(-poly(m)T)$ there. To check this, the comparison with
disk Green functions applied to unit linear functionals
of $W/b_0$ gives margin at least $c eta$ in the defining
norm. The denominators in $W$ have lower bounds
$exp(-poly(m)T)$ and page thirteen bounds all derivatives
needed for local continuation. If a short flow reached
$P$, it would stay on the initial disk, where comparison
from below with its disk Green function rules this out.
Use the positive harmonic disk derivative estimate on the
flow and then Jensen's formula at a regular level in this
range, exactly as on pages nine and ten of that argument.

#pagebreak()
= A strip stopping at moderate height

Use the flat coordinates $(s,theta)$ given by $s=g$ and a
harmonic conjugate of $-g$. The pole is a cylindrical end
and a critical point of order $k$ has cone angle $2pi(k+1)$.
Start with a uniform angle at the pole and follow decreasing
$s$ at constant local $theta$, writing $X_s$ for the point at
height $s$. We can ignore the finitely many rays terminating
at critical points. At each regular height the law is flat
length divided by $2pi$, on all circles together. At zero
it gives harmonic measure. See pages ten and eleven of the
#green.

Choose a large absolute $C_3$ and put $S_*=C_3 L$. For
a regular $s_0 in [eta,2eta]$ and
$s_0<=s<=S_*+2$ define
$
   w(s)=frac(1,100) min(1,s,dis(X_s,{partial g=0})),
$
using flat distance. We can choose a trajectory with
$
  norm(A(X_(s_0)))>=R/3, quad
  integral_(s_0)^(S_*+2) frac(dif s,w(s))
                  <=poly(m)sqrt(T B). quad (16)
$
We may also require that each regular level circle traversed
in this range has length at least $exp(-C B)$.

Indeed Cauchy–Schwarz and the first bound of (15) give
$
 bb(E) norm((A(X_(s_0))-A(X_0))/R)^2<=2eta exp(C B).
$
Take $C_2$ large to make the first event in (16) have
probability at least $p_0/2$ by page fourteen. We detail
the other two estimates next.

#pagebreak()
= Length and overlaps

For a band $a<=s<=2a$, let $N_a$ be the sum of cone
orders $k+1$ for $a/2<=g<=3a$. The flat area in the band
within distance $r<a/2$ of the critical set is at most
$
                  min(2pi a, pi N_a r^2).
$
Use shortest segments from the cones, as on page twelve of
the #green. Integrating gives a contribution
$O(1+a+sqrt(a N_a))$ to the expected integral in (16).
Over dyadic bands starting at $eta$, $sum a N_a<=poly(m)T$
by (15). There are $O(B)$ bands, so Cauchy–Schwarz gives
the stated bound in expectation, using $S_*=O(L)$.
Markov's inequality costs another factor $O(1/p_0)$ to
keep failure probability below $p_0/8$.

There are at most $exp(C B)$ critical points with $g>=s_0$
including multiplicities. Hence the families of regular
level circles there, split at critical heights, also number
at most $exp(C B)$. The count changes by at most twice the
sum of the cone orders at a critical level. A family of
length $l$ has probability $l/(2 pi)$ of being traversed.
Increasing the absolute constant in the small length
threshold keeps failure probability below $p_0/8$.
This proves the choices on page sixteen.

Fix a regular $S in [S_*,S_*+1]$ with
$w(S)>=exp(-C B)$, possible by (16).
Along the selected trajectory develop the open strip
$
          s_0<s<S+1, quad abs(theta')<w'(s)
$
by horizontal displacement $theta'$ from $X_s$.
Take a piecewise linear width $w/2<=w'<=w$ with Lipschitz
constant at most $1/20$, by fine interpolation. The map
is a holomorphic immersion up to and across the boundary,
using the complex coordinate $-s+ii theta'$.

#pagebreak()
= A short gate on the upper part

The strip has at most $exp(C B)$ copies over a point by
the circle length bound. At a critical height a horizontal
segment can repeat a point only on a regular circle, which
persists at nearby regular heights. A flat disk of radius
$50w(s)$ at any central point develops into the surface
without meeting singularities or the boundary. In particular
$norm(A)>=R/5$ on the terminal side $s=s_0$ by Harnack,
as on page fourteen of the #green.

Let $h$ be the harmonic function on the strip with
continuous data between zero and one on the terminal side,
one on its middle half and tapering to zero at its ends,
and zero elsewhere on the boundary. The ordinary Dirichlet
problem applies on this polygon. On the level $S$ there
is an arc $I$ centered at $X_S$ of flat length at least
$exp(-C B)$, on which one copy has
$
                h>=exp(-poly(m)sqrt(T B)) . quad (17)
$
Indeed start inside at distance $w(s_0)/16$ from the
terminal midpoint using the positive lower bound from a
fixed half-disk. Continue along the center by Harnack disks
of radii comparable to $w(s)$ as on page fifteen of the
cited argument. The number needed is bounded by a constant
times one plus the integral in (16). Take the arc shorter
than $w(S)/100$ and a quarter of that level circle.

Let $H$ be harmonic on $g>S$, with continuous nonnegative
boundary data supported on $I$, a triangular tent of height
half the lower bound in (17). The domain is connected
by the maximum principle, with analytic boundary. Its
harmonic measure from $P$ is flat length over $2pi$ since
the Green function is $g-S$. Thus
$
                     H(P)>=exp(-poly(m)sqrt(T B)).
$
This avoids the cost of a strip all the way up to the
initial inverse scale, which can be exponentially small.

#pagebreak()
= Branches on the upper part

By disk comparison on $Omega$,
$
           norm(z(Z')-z(P)) <= 4R exp(-g(Z')) .
$
At $P$, at most three among $G_j$ for $j in J$ can have
modulus below $exp(-C L)$. This follows from the same
four-column estimate as on page three, since the null
vector $(z dot z,z,1)$ has norm at least one. Drop these
indices and call the remaining set $J'$. Drop means we
will impose no sign condition there. The factors in
$gamma$ still include *all* of $J$.

Take $C_3$ large enough that for $g>=S$, each $G_j$ with
$j in J'$ differs from its value at $P$ by less than
one hundredth of its initial modulus. Thus on this whole
upper part choose continuous square roots, holomorphic
in the interior. Choose their signs at $P$ to match the
corresponding launch ratios, taking the closest root.
On the simply connected strip separately take square roots
for $J'$, choosing the signs so they agree on the copy of
$I$ in (17). There are no zeros there, by (14) and
page five.

On the cover of the candidate region by these signs, sum
$h$ over all matching strip copies, and use zero elsewhere.
We use this function only where $norm(A)<R/6$, so the
terminal side is absent. The sum is continuous and
subharmonic. There are finitely many local copies, and
at any boundary occurrence the extension of a nonnegative
harmonic function with zero boundary data by zero is
subharmonic. This follows from the submean property.
On $g>S$ for the selected upper signs take the maximum
with $H$. At the interface $H$ has boundary values at
most the existing function by construction. The result
remains continuous and subharmonic by the maximum rule.

#pagebreak()
= The weight at a launch

Call the resulting function $V$. It can be extended by
zero on the rest of (12) where $norm(A)<R/6$. Only
points of (14) well inside $Omega$ can contribute, since
all parts of the construction lie at $g>=s_0$. On any other
component of (12) take zero.
At a fixed candidate the sum over all signs in $J'$ is
at most $exp(C B)$ by the overlap bound. On the selected
signs at the launch it is at least
$exp(-poly(m)sqrt(T B))$.

This last lower bound holds throughout the disk of radius
$
                           lambda=exp(-P_(2)(m) T)
$
in the $t$ coordinate about $P$ on that sheet, for a
sufficiently large absolute polynomial $P_2$.
Indeed the larger initial disk on page thirteen is
contained in $Omega$, so comparison with its Green
function gives $g>S$ on the disk of radius $4 lambda$.
Now use Harnack on $H$. The same choice of $lambda$ works
for every launch.

One may have $1/lambda$ far larger than the desired bound.
We extend the weight to larger disks as needed and cover
only the curve. We also need to cover the possible sign
lists on which the weight can be positive. The following
two constructions will be uniform in the weak input, which
can range over the entire product of annuli.

First note how to bound the sign choices along the strip.
By (14), $abs(gamma)>=exp(-T/10)$ on it, so for $j in J$
$
           exp(-T)<=abs(G_j)<=exp(C L).
$
On each flat disk of radius $50w(s)$ used on page eighteen
one can take logarithms with the same real part bounds.
Thus the logarithms have first derivatives $O(T/w(s))$
on its inner half by the harmonic disk estimates.

#pagebreak()
= A bounded number of sign patterns

Use a *packet* of weak ratios to mean conditions
$
         abs(v_j-c_j)<=abs(c_j)/8
$
for prescribed nonzero complex $c_j$ at all weak labels
except at most four, with no conditions at the exceptions.
We also permit as a special input packet that every weak
ratio is positive real.

The chosen sign lists of the strip can be covered by
$exp(C B)$ packets, taking the omitted labels outside
$J'$ as exceptions and even using radius $abs(c_j)/20$
on $J'$. Indeed, along the central line use steps of
length $c w(s)$ with $c$ a small absolute constant. The
number is bounded by (16) up to a constant and one last
step, since $w$ is Lipschitz. In each such piece the strip
lies inside a flat disk from page eighteen. Subdivide the
piece into $O(T^2)$ cells of diameter at most $c' w(s)/T$.
The derivative bound on page twenty gives the assertion
for all coordinates simultaneously. The developed disk
uses the same coordinates as the strip there, by
continuation along the central line and then horizontally.
The entire upper part for $H$ uses just one packet.

These estimates do not require a fixed branch of the
argument in the spatial coordinates. A lift could wind
many times along the curve. In another construction we may
omit a different set of signs. When matching to any one
packet, at most four signs in that packet are unconstrained,
regardless of the new omissions. This uniformity will
keep the later iteration finite at the stated cost.

We next bound the number of disks needed on (12) to
represent all the launches in a given packet.

#pagebreak()
= Exceptional values of the projection

For a fixed curve and fixed equations use the compact
normalizations of the relevant projective components.
There is a set $Sigma subset CC$ of at most $exp(C B)$
values such that over its complement the projection $t$
has analytic branches on every disk there, with no missing
points of (12) on the retained components. The following
functions are finite and nonvanishing on these branches,
ignoring any component where $Xi$ vanishes identically.
$
         d, Xi, z_k-2R quad (1<=k<=3), quad
                         G_l quad (l<=m " or " l in J).
$
We retain only components meeting (13). Consequently
none of these functions vanishes identically. Each
nonconstant one has valency at most $exp(C B)$.

Indeed remove the finite images of all points at infinity
or outside the smooth open chart and of all zeros and
poles listed, as well as branch values. The cardinality
claims for points and valencies follow by page thirteen
and Bézout on the normalizations. More explicitly,
homogenize each numerator and denominator separately
and restrict the resulting sections to a component of
degree $d_0$. A nonzero restriction of degree $l$ has
$l d_0$ zeros with multiplicity on its normalization.
The complement of (12) on the projective closure is
covered by the hyperplane at infinity and zeros of
strong denominators or the cleared determinant $d$.
For branch values apply Riemann–Hurwitz to $t$ of degree
at most $d_0$, using the genus bound
$(d_0-1)(d_0-2)/2$ by general plane projection. Summing
these bounds still gives $exp(C B)$. Analytic continuation
on disks follows from the unramified covering away from
the exceptional values.

#pagebreak()
= Disks of variable radius

A nonvanishing holomorphic function of valency at most
$l$ on a disk of radius $r$ has logarithmic derivative
bounded by $C(l+1)/r$ on the half-disk. For completeness
take a logarithm $f$ and maximize
$(r'-abs(z))abs(f'(z))$ on a concentric disk of radius
$r'=3r/4$ about zero. At a maximizer with remaining distance
$d'$ to that circle and derivative of modulus $M$, the
derivative on the disk of radius $d'/2$ is at most $2M$.
By Cauchy's estimate it varies by at most $M/2$ on a
disk of radius $c d'$. Thus the image contains a disk of
radius $c d'M/2$, by comparison with the linear part.
For $d'M>C(l+1)$ exponentiation would give more than $l$
preimages of one value. This proves the bound. Constant
functions require no estimate.

Let $a(t)=min(1,dis(t,Sigma))$, using one if $Sigma$ is
empty. On the branch through a launch $P$ at $t_P$ we
can use a disk of radius
$
          r_P=max(4 lambda, exp(-C_4 B)a(t_P)).
$
For $C_4$ large, the listed functions differ throughout
this disk from their launch values by relative error
below $1/100$. Indeed apply the preceding bound if the
second radius wins. For $4lambda$ use the inverse disk
of page thirteen, shrinking $lambda$ by enlarging $P_2$
if necessary. The bounds at the launch in (13), (14)
and the derivative estimates justify the latter choice.

Thus the disk stays in $Omega$ with $norm(A)<R/6$.
In the estimate for $z$ use the three shifted coordinates.
The square roots selected on the initial disk continue
throughout, still in a single packet with room to spare.

#pagebreak()
= Extending the useful lower bound

On the branch disk with these signs, the weight on page
twenty can be enlarged to satisfy the same type of lower
bound on the half-disk of radius $r_P/2$. Let $h_0$ be its
guaranteed lower bound on the $lambda$ disk. On the annulus
$lambda<abs(t-t_P)<r_P$ use the maximum with
$
         h_0 frac(log(r_P/abs(t-t_P)),log(r_P/lambda)).
$
This is harmonic there, no larger on the inner boundary
than the existing weight, and zero at the outer boundary.
The maximum rule applies. The loss is at most a factor
$O(1+log(1/lambda))<=exp(C B)$. We still have the same
bounds on the sum over signs, increasing constants, and
only one more packet is needed.

Group launches by $a(t)$ on dyadic intervals from one
down to $lambda$, with a final group $a(t)<=lambda$.
There are at most $exp(C B)$ intervals. At scale
$a_0<=a(t)<=2a_0$, $a_0>=lambda/2$, cover the projected
points by boxes of diameter $exp(-2 C_4 B)a_0$. For
$a_0<1/2$ they lie in disks of radius $2a_0$ about $Sigma$.
For $a_0>=1/2$ use $abs(t)<=R$. The last group needs
boxes of diameter $lambda/10$ in the disks of radius
$lambda$. Thus $exp(C B)$ boxes suffice in all.

In a box, group the branch disks by their value over its
center. All reach that center, and there are at most
$exp(C B)$ possibilities by the degree bound and $d!=0$,
even over exceptional values. Disks with the same value
use the same analytic branch on their overlap, by local
inversion and uniqueness of continuation.

#pagebreak()
= Transfer to actual solutions

Fix one input packet and consider actual solutions in it
in the band $b<=Phi<b+T$. In each group of page twenty-four
take representatives among these launches, splitting by the
at most four free signs of the packet when necessary. To
compare such signs continue the roots for $j in J$ to the
box center, starting with the closest root at the launch.
There is no need to compare the possible omission outside
$J$. On each controlled label in $J$, a single packet disk
cannot allow both choices after this continuation. Indeed
the values of $G_j$ on the branch disk vary by relative
error at most $1/100$, and (13) changes them by even less,
by (14), the derivative bound and the small displacements.
The special positive packet works by the same comparison.
A representative therefore gives the lower bound of page
twenty-four at every launch it represents, with the signs
it tests, since all are within its half-disk.

For each representative transfer its weight to actual
solutions on the open region $Phi<b+4T$ as follows.
Use its value at the nearby candidate of page twelve if
one exists, and zero otherwise. For $j in J'$ transport the
actual ratio to that candidate by multiplying by the root
near one of
$
                        frac(G_(j)(Y'),G_(j)(Y)).
$
This is legitimate by (14) and the displacement bounds.
In particular the selected sign at a launch agrees with
this rule. The candidate for a represented launch is
indeed its point $P$, by (13) and uniqueness on page twelve.

Only candidates with $norm(A)<R/6$ arise by (4) and
proximity. The weight has support there only within
the compact constraints of the construction, away from
the boundary of $Omega$.

#pagebreak()
= Continuity, signs and iteration

The transferred weight is continuous and subharmonic on
local holomorphic families of actual solutions with
$Phi<b+4T$. Near a contributing point the candidate varies
holomorphically using the same $t$, by $d!=0$, and the
matching signs continue. The strict distance margins of
page twelve apply also to limiting candidates. There are
no other entrances into the support, by compactness and
zero extension away from the used part of the curve.
This proves the assertion including points of zero weight.

At fixed $Z$ the sum over all weak signs is at most
$exp(C B)$. Indeed we have the sign bound of page twenty,
including the disk extension, and pay at most $16$ for
ignored labels. When varying a weak sign we change the
corresponding strength by the same sign so the lift remains
a solution. Also all actual points of positive weight lie
in the union of at most $exp(C B)$ packets, by page
twenty-one and the disk extension. Their radii $abs(c_j)/8$
allow the tiny additional variation when transporting
the selected roots to actual solutions.

Summing the representative tests, including the row choices,
and multiplying by $exp(poly(m)sqrt(T B))$ for a sufficiently
large polynomial gives a weight $U$ on $Phi<b+4T$. For a
uniform $M=exp(poly(m)sqrt(T B))$ it satisfies

+ $U>=1$ on the prescribed packet in the band,
+ the sum over signs is at most $M$,
+ the positive set is covered by at most $M$ output packets.

An empty group requires no tests. We now extend such a
weight to the entire weak strength box, without a cutoff
on the profile.

#pagebreak()
= Moving to higher bands

For a fixed list, frame and minor, use the same profile
throughout. Descend in $b$ by steps of $T$, starting
with zero tests above the upper bound $2 C_0 T$.
For any one requested packet we want a global continuous
weight subharmonic on local holomorphic solution graphs,
at least one on that packet in the band.

Construct $U$ as on page twenty-six. For each output
packet, take the already constructed global weights for
the next two bands, at $b+T$ and $b+2T$. Let $U'$ be
$2 M$ times their sum. Throughout
$
                         b+T<=Phi<b+3T
$
we have $U'>=U$, since whenever $U$ is positive one of
the upper weights is at least one. Use $max(U,U')$ for
$Phi<b+2T$, and $U'$ elsewhere. The two rules agree
near the interface. This is the required global weight.
This recursion uses only finitely many prescribed packets,
and does not require any continuity of the choice of a
representative as a function of the data.

If $M'$ bounds the sums over signs at higher levels,
the new bound is at most $M+4M^2 M'$. The number of
bands is $O(D)=poly(m)$, hence even after summing the
weights for all bands and all initial list, frame and
minor choices we get a bound
$
                    exp(poly(m)sqrt(T B)) . quad (18)
$
For the initial packet take the positive real ratios.
The resulting global weight is at least one at every
physical root by (6) and the lower bound for the starting
profile. There is no loss here for roots at which every
first derivative vanishes.

#pagebreak()
= Averaging the weak strengths

Denote this final weight by $U_*$ and its sum over the
complex solutions at strengths $a$ by $tr_a U_*$.
As in the #ann work on a sign-invariant Zariski open
dense set of strengths where the complex solutions are
simple, form local holomorphic graphs and number at most
$C n^3 2^n$. We started at strengths in that set, so
freezing all strong entries still gives the assertion
on a nonempty open part of the weak box. The trace is
separately subharmonic and uniformly bounded there.

Changing any weak signs together with their strengths
preserves (3) and gives a bijection of the full fibers.
Thus by (18) the average over the $n-m$ weak signs obeys
$
     bb(E)_sigma tr_(sigma a) U_*
              <= C n^3 2^n 2^(-(n-m)) exp(poly(m)sqrt(T B)).
$
Apply the right half-annulus comparison of the #ann to
this separately subharmonic trace, variable by variable.
The total comparison factor is at most
$(1+4/(n+1))^n<=exp(4)$. Each slice through a good input
omits at most finitely many points, allowed by bounded
removability. We obtain (2) for the original generic
strengths since the trace dominates the physical count.
For an empty tail one can just use the complex degree
bound.

Finally take any finite list of isolated physical roots.
Use the #split, #raw("Strength.regularize_in"), as on the
last page of the #green. Noncollinearity is automatic.
At least as many regular roots can be obtained, and
these persist on perturbation to affine span and generic
strengths. The strict versions of the input margins hold
after relaxing by constant factors, allowing a further
similarity if needed. Increase the absolute polynomials
in (1) and (2) to allow this relaxation. This proves the
theorem.


#pagebreak()
= A smaller gap with adaptive labels

We now sharpen (1). This also allows the scale of the
strong strengths to differ substantially from the scale of
the site geometry. Normalize $abs(q_1)=max_i abs(q_i)=1$.
Use the original four-column condition with $L>=log n$.

*Second theorem.* Let $L<=H<=U<=n L$. There is an absolute
polynomial $P$ such that if for some $1<=m<=n$
$
   abs(q_i)>=exp(-H) &quad (i<=m), \
   0<abs(q_j)<=exp(-P(m) U) &quad (j>m),
$
the number of isolated roots is at most
$
                 exp(P(m)(sqrt(n) L+n L/U)) . quad (19)
$
All signs are arbitrary. This includes (2) after adjusting
the polynomial. Labels and the three parameters can be chosen
after the data are given.

For fixed $m$ and $L=O(log n)$ the conclusion is
subexponential as soon as the logarithmic tail depth
dominates $log n$ and covers the indicated constant times
$H$. In fact an adaptive choice removes this last proviso
for bounded $m$, as we detail at the end.

The main changes are these. First, on each strip we will
ignore the signs that come too close to their branch loci.
We bound how many we have to ignore. Second, even an
ignored denominator can make the residual in (5) large.
We introduce new lists of equations for such exits. A
nonzero projection of the force at the exit keeps the
newly detected contact active. There are at most three
such changes of list along an iteration.

#pagebreak()
= Estimates with separate scales

Keep $q_i$ frozen for $i<=m$, varying the remaining
strengths as on page three. In place of $A/R$ throughout
use the vector
$
        A_0=(z/R_0,(1/(R_1 G_i))_(i<=m)), quad
        R_0=exp(C L), quad R_1=exp(C' H).
$
We can keep $norm(A_0)<=1/100$ on every actual solution.
Indeed the #dist at the first label alone bounds all
$abs(G_j)$ by $exp(C L)$ and then $norm(z)$ too. At the
other strong labels use $H$ instead. On $norm(A_0)<=3$
we have
$
      abs(G_j)<=exp(C L) quad "for all" j,
$
and at most three can be smaller than $exp(-C' L)$, by
the four-column estimate. Strong chart radii and reciprocal
derivative bounds for the coordinate changes may now cost
$exp(C H)$. All explicit rational expressions in the strong
terms of degree $poly(m)$ used below have derivative bounds
through the required orders of $exp(poly(m)H)$, by
the same formulas as on pages five and thirteen.

In the profile construction take
$
         T=P_(0)(m) U, quad B=P_(1)(m)(1+L).
$
Here $P_0$ can be enlarged a fixed number of times later.
Always $T<=poly(m)n L$, so $B$ still absorbs absolute
multiples of $log T$, after enlarging $P_1$. We take $P_0$
large enough to have $B<=T$ at each use. The estimates
on pages seven to twelve are local in $z$. They use only
strong chart norms, small residuals on the actual solutions
being tested and, for $gamma$, the upper and lower bounds
stated next.

#pagebreak()
= What a stage of the construction requires

Allow lists $u$ of at most six rational functions on the
strong graph of the same degree and derivative bounds as
before. Use $K,Q$ as on page four. For each list, frame
and minor take
$
                 gamma=c_0 chi product_l F_l ,
$
with at most two further scalar factors from the strong
graph specified later. *Do not include the weak distances.*
As on page five normalize $c_0$ so that $abs(gamma)$ is
at most one, $abs(chi)$ and each $abs(F_l)$, and
$norm(D gamma)<=1$ on $norm(A_0)<=3$.
Here $abs(log c_0)<=poly(m)H$ since the extra factors
have the indicated bounds and there are at most two.

For a fixed list we work on an open part of the actual
solutions and require
$
     norm(u)<=exp(-Q T) quad "where" abs(gamma)>=exp(-T).
                                                        quad (20)
$
This is sufficient for all applications of (9) and
the profile transfer within that part. As starts one
can use any solutions there in a prescribed packet having
$
                         abs(gamma)>=exp(-T/1000)
$
for some choice from at most $exp(C B)$ lists of data.
The weight will be at least one at all of them. One may
also use the special positive packet at real physical
starts. We will increase the allowed number of exceptions
in a packet.

We explain the degree count for the choices of frame.
In the present setting using a very fine net depending
on $H$ could cost too much. Instead use that each fixed
minor in the transverse jet matrix is a polynomial in
the frame entries of degree at most $Q N_Q$.

#pagebreak()
= Frames and omitted zeros

Use a frame maximizing the modulus of the minor at a
given start, completing to an orthogonal matrix. Along
a plane rotation this polynomial is trigonometric of
degree at most $Q N_Q$. Its derivative is bounded by
$C(Q N_Q)^2$ times the maximum, by bounding each Fourier
coefficient. Thus a net of mesh $c/(Q N_Q)^2$ in rotation
angles retains half the maximum. A bounded number of
plane rotations and a reflection suffice. The same proof
works with unitary frames by allowing diagonal phases
as well, using ordinary elimination by plane rotations
and phases. This costs only $poly(m)$ frames.
The remaining choices will cost $exp(C B)$ as before.

Return to the strip construction with these modifications.
A launch $P$ satisfying (13) may now have zeros of weak
distances. Drop the at most three labels with
$abs(G_(j)(P))<exp(-C L)$ using the cutoff on page nineteen.
For any other weak label put
$
               u_j^*=log frac(exp(C' L),abs(G_j))
$
with $C'$ sufficiently large. This function is positive
on $Omega$ except for logarithmic poles where it is
positive infinite. It is $O(L)$ at $P$. By Jensen,
$
              sum_Omega g ord(G_j)<=C L . quad (21)
$
One can first use regular positive levels avoiding the
zeros and then take the limit. Identically zero functions
were already dropped.

In the width on page sixteen include the zeros of these
remaining $G_j$ along with all the critical points of $g$.
This ensures local nonvanishing on each developed flat
disk. The total new cost in weighted multiplicity is
$O(n L)$.

#pagebreak()
= The cost of a close approach

Estimate (15) and the escape bound are unchanged. In
(16) the integral bound becomes
$
                         poly(m) sqrt(n) L . quad (22)
$
Indeed (21) adds at most $O(n L)$ to the weighted sum
for the cone argument. Use order one at an ordinary point,
adding orders only once for coincident locations if desired.
There are $O(B)$ bands and $T<=poly(m)n L$.
We keep $S_*=C_3 L$ since only the $z$ coordinates are
needed for the upper signs. The same flat length and gate
arguments apply. The strips still have multiplicity at most
$exp(C B)$.

We claim for each remaining label that on a uniform
trajectory
$
  bb(P) {sup_(s_0<=s<=S_*+2) u_(j)^(*)(X_s)>=T/4}
                             <=poly(m) L/T . quad (23)
$
Here we sample before making any of the selections in
(16). Write $u=u_j^*$ and $I=[T/8,T/4]$. Except on a null
set trajectories avoid the zeros, since any one point is
met with probability zero. At the upper endpoint use the
mean bound $bb(E) u(X_s)<=u(P)$ from the superharmonic
mean inequality for $g>s$. This holds at every regular
level and by passage to the limit if necessary.
The probability on the left is at most
$
 frac(8u(P),T)+frac(8,T)
    bb(E) integral_(s_0)^(S_*+2)
       bold(1)_(u in I) abs(partial_s u) dif s ,
$
by integrating along a crossing of $I$.

#pagebreak()
= Two energy bounds

With the conformally invariant energy on $Omega$ we have
$
  integral_(u in I) g norm(grad u)^2 &<= C T L , \
  integral_(u in I) norm(grad u)^2 &<= C d_0 T , quad (24)
$
where $d_0<=exp(poly(m))$ bounds the valency of $G_j$
on this curve unless constant. In fact (12) uses equations
of cleared degree $poly(m)$ and $G_j$ is quadratic, with
no product of weak factors in (12).

For the first estimate apply Green's formula to a convex
function of $u$ with second derivative $bold(1)_I$,
value and slope zero below $I$. Its slope is at most $T$
and it is bounded by $T u$. The negative masses at poles
of $u$ are at most $2pi T$ times their orders, so use
(21) and the level mean bound. More formally, integrate
first on regular levels $g>s$ avoiding the zeros, with
weight $g-s$. Smooth the two corners of the second derivative
or use piecewise integration, then let $s$ decrease to zero.
The second estimate follows by change of variables to
$G_j$, integrating $1/abs(w)^2$ on the annulus of log
width $T/8$. For a constant function the gradients vanish.

Take $d_0>=1$. For $s<=L/d_0$ apply Cauchy–Schwarz to
the integral on page thirty-three, using the second bound
and the estimate $bb(P){u(X_s) in I}<=C L/T$. This costs
at most
$
                 C sqrt(d_0 T) sqrt(L^2/(d_0 T))=C L
$
before the prefactor $8/T$. On the rest use the first
bound with the complementary measure $dif s/s$. This
costs at most $C L sqrt(log(2+d_0))$. We used that the
trajectory measure times $dif s$ gives flat area up to
the factor $2pi$. This proves (23).

#pagebreak()
= The modified transfer

By (23), summing and using Markov at failure probability
$p_0/8$, we can choose the trajectory satisfying all earlier
requirements and drop at most
$
                    D_0=ceil(poly(m)(1+n L/U))
$
weak labels in total, including the original three. For the
remainder $u_j^*<T/4$ on the selected central line. It stays
below $T/2$ on the strip by Harnack on the zero-free flat
disks, now using the enlarged forbidden set. Thus
$abs(G_j)>=exp(-T/2)$ there and the logarithmic derivative
estimate on page twenty holds with adjusted constants.
The upper part is unchanged.

In the disk covering also omit from the list on page
twenty-two any weak $G_j$ vanishing identically on a
component, which can never be tested from a launch there.
At centers and throughout each extension disk the tested
$G_j$ are still moderate, by pages nineteen and twenty-three.
In applying the inverse-disk estimate for the $4 lambda$
radius to these disks we need the relative variation
estimate only for functions bounded below at the launch,
in particular only the tested weak functions.
Wherever signs are used at a candidate, they transport to
nearby actual solutions by (11) and the strict distance
margins, since even $exp(-T/2)$ is much larger than those
displacements times the derivative bounds.

A crude binomial count of all possible omitted sets
could cost $log n$ per omission. We next explain why
we need only one chosen set at each representative.
It need not work as an omission rule for any of the
other launches it represents.

#pagebreak()
= Counting only the signs needed

Allow input and output packets with at most $D_0$
exceptions. In a box and branch group on page twenty-four
take the union of the labels *tested* by the constructions
at the individual launches. If one such label is tested
at one launch, its distance function is moderate throughout
that branch box, by the disk bound for that launch. In fact
it varies in relative value by less than $1/100$ compared
to that launch. The corresponding square roots can be
compared by transport to the center of the box, also from
the other launches. The difference between an actual
solution and its own launch is negligible for these labels,
since $abs(G_j)>=exp(-C L)$ on that box.

Thus a given input packet has at most $2^(D_0)$ transported
sign lists on this fixed union. Take one representative per
list. Its strip and disk construction works at every launch
in that list, since it tests only a subset of the union.
This proves the required coverage without enumerating
omitted sets. At any candidate of one representative the
sum over signs incurs a factor of at most $2^(D_0)$.
The packets on which its transfer can be positive have
at most $D_0$ exceptions, by the argument on page twenty-one.

Consequently on the open part where (20) is imposed we
obtain the weight on page twenty-seven, now starting
from any prescribed input packet at all the permitted
launches there. Its sum over signs is at most
$
              M_*=exp(poly(m)(sqrt(n) L+n L/U)). quad (25)
$
Moreover its positive set is covered by at most $M_*$
output packets of the same kind, by retaining all packets
used in the finite recursion. This weight can only be
supported at $abs(gamma)>=exp(-T)$, by pages eleven and
twelve and the chosen starting band range. This last
condition also holds on the closure of the positive set.

#pagebreak()
= Augmenting the force

To specify the open parts and join their weights, put
$
       C_i=(d_i,z times b_i), quad
       F_s=sum_(i<=m) q_i C_i/v_i^3 .
$
At every actual solution
$
                      F_s=-sum_(j>m) a_j C_j/v_j^3 . quad (26)
$
Indeed the first block is (3). Take its cross product with
$z$ and use $z dot z=1/r_1^2!=0$ for the second block.
The strong functions on the left are holomorphic even
where $z dot z=0$.

Fix a small geometric threshold $tau=exp(-C_5 L)$.
Call a weak label close if $abs(G_i)<=tau$. At most three
are close, by the four-column bound. Any collection of
two or three close labels gives $C_i$ columns with least
singular value at least $exp(-C L)$, on $norm(A_0)<=2$.
Here $C_5$ may be chosen large, depending only on the
absolute geometric constants.

We verify independence quantitatively. Write $u_0=z dot z$
and suppose first $abs(u_0)>=exp(-C_6 L)$ for a fixed large
$C_6$ chosen before $C_5$. Then
$
 d_i dot d_i=u_0 G_i, quad
 2 d_i dot d_j=u_0 (G_i+G_j-u_0 norm(b_i-b_j)^2).
$
The bilinear Gram determinant for two or three columns
is bounded away from zero by $exp(-C L)$ in modulus.
Indeed with zeros on the diagonal it is minus the square
of the off-diagonal entry for two, or twice the product
of the three different entries above the diagonal for
three. The errors are negligible by first fixing $C_6$
and then increasing $C_5$. Use cofactors to solve from
the first three coordinates of the columns.

#pagebreak()
= Independence near the complex boundary

If $abs(u_0)<exp(-C_6 L)$, three close labels are
impossible. They would give, together with the column at
infinity, four small pairings with the null vector
$(u_0,z,1)$, contrary to the same four-column bound.
For a pair $i,j$, $norm(z)>=c$ by smallness of $G_i$.
A complex unit combination of their columns of norm at
most $eta$ would give
$
             abs(c_i+c_j)<=C(eta+abs(u_0))
$
for its coefficients, by the first block. In particular
$abs(c_i)>=1/3$ for small $eta$. By the second block,
$
          norm(z times (b_i-b_j))<=exp(C L)(eta+abs(u_0)).
$
This is impossible for $eta<=exp(-C' L)$ with $C'$ and
$C_6$ large. Indeed in real coordinates along the unit
difference vector, the squared Hermitian norm of the two
perpendicular components of $z$ is at least
$(norm(z)^2-abs(u_0))/2$ by the triangle inequality.
The site difference has length at least $exp(-C L)$.
This proves the assertion on page thirty-seven.
No independence claim for a single vector near its own
site is necessary.

For a set $I$ of at most three weak labels define
$
        W_I=(and.big_(i in I) C_i) and F_s ,
$
using exterior products in a fixed order and the induced
Hermitian norm. In particular $W_emptyset=F_s$.
For the next stages $I$ records labels that must remain
close. Write $lambda_i=a_i/v_i^3$ for weak labels, and
$epsilon=max_(j>m) abs(q_j)$, using zero if none.

#pagebreak()
= Forcing the designated contacts

At a solution let $S$ be the set of close weak labels.
Then
$
              F_s=-sum_(i in S) lambda_i C_i+E, quad
                        norm(E)<=exp(C L) epsilon . quad (27)
$
For a subset $I subset.eq S$, if $abs(S)>=2$, we have
$
         max_(j in S without I) abs(lambda_j)
                  <=exp(C L)(norm(W_I)+epsilon). quad (28)
$
Indeed among the columns of $S$ the exterior products
with any one extra column outside $I$ have least singular
value at least $exp(-C L)$, by pages thirty-seven and
thirty-eight. This follows by applying the exterior power
of a bounded left inverse on those columns. Use (27)
and absorb all fixed powers of $exp(C L)$ into the
constant. When $S=I$ there is no extra column to estimate.

For $k=abs(I)=1,2$ suppose
$
        norm(W_(I without {i}))>=exp(-T) quad(i in I), \
        norm(W_I)<=2 exp(-2Q T).
                                                     quad (29)
$
For $T$ as on page thirty and $epsilon<=exp(-10Q T)$ this
forces $abs(lambda_i)>=exp(-2T)$ for all $i in I$.
Indeed in the expansion of each omitted product the other
terms from $S without I$ are tiny by (28). If $abs(S)=1$
they are absent. The coefficient of $lambda_i$ is bounded
above by $exp(C L)$, which suffices. Consequently
$
       abs(G_i)<= (2n epsilon exp(2T))^(2/3)
                       quad (i in I). quad (30)
$
This is far below $tau$. In particular the boundary
$abs(G_i)=tau$ cannot be reached in this regime.

#pagebreak()
= Three open domains

Use stages $k=0,1,2$ with increasing parameters $T_k$
of the form $A_(k)(m)U$. Choose each a sufficiently large
polynomial multiple of the preceding one. All choices are
made before increasing the polynomial in the tail hypothesis.
Write
$
                delta_k=exp(-2Q T_k).
$
At stage $k$ for $abs(I)=k$ use the open part
$
   abs(G_i)<tau quad (i in I), quad norm(W_I)<2delta_k .
$
Choose one coordinate of each $W_(I without {i})$ as the
additional factors of $gamma$ on page thirty-one. Sum over
the boundedly many choices. Here are the lists $u$.

+ For $k=0$ use the three first components $f$ of $F_s$.
+ For $I={i}$ use $G_i$ and the three components of
  $d_i times f$.
+ For $I={i,j}$ use $G_i,G_j$.

These lists satisfy (20) with $T=T_k$. Indeed for $k=0$
we have $norm(f)<=norm(W_emptyset)$. Otherwise the support
condition on $gamma$ gives the lower bounds in (29),
so (30) gives the small distances, and the components of
$d_i times f$ are coordinates up to sign of $W_({i})$.
All these lists and the extra factors have the required
derivative and degree estimates. In particular $F_s$
uses only strong denominators.

The first-stage starts include every positive physical
solution in its open domain by (6) with $H$ in place
of $L$, using the ordinary list alone. Since weak distances
are absent from $gamma$, no weak clearance is required.
Here and below frame nets are as on page thirty-two.

#pagebreak()
= Where the next test starts

For $k=1,2$ the appendix to the #planes supplies
$abs(chi)>=exp(-poly(m)H)$ for these lists whenever
$abs(G_i)<=exp(-poly(m)H)$ for $i in I$, with the
appropriate absolute polynomials. The hypotheses hold at
complex starts on arbitrary strong sheets satisfying (4)
in the form $norm(A_0)<=1/100$. Use the parameter $C H$
in that appendix. The nonzero strength and column
requirements follow from normalization and our assumptions.

Here are sufficient conditions to start a test at a complex
solution for a nonempty $I$ of size $k<=2$.
$
  I subset.eq S, quad norm(W_I)<delta_k, \
  norm(W_(I without {i}))>=exp(-4Q T_(k-1)) quad(i in I).
                                                          quad (31)
$
Indeed these conditions imply (29) with $T_k$ since
$T_k$ is sufficiently large compared with $Q T_(k-1)$.
The required contact precision follows from (30), after
the final choice of the tail bound. Other factors in
$gamma$ are chosen by taking a largest coordinate in
each indicated exterior product. Thus
$abs(gamma)>=exp(-T_k/1000)$, by the choice of $T_k$
after $T_(k-1)$ and the fixed normalization and jet costs.
This proves the start condition on page thirty-one.

At each stage $k$ take the weight of page thirty-six for
the prescribed input packet, with its relevant starts.
For $k=0$ we need only the initial positive packet and
real physical starts. Sum over the choices for the
coordinates and the jet data. By the common estimate (25)
the sum over signs is at most $M_*$, and its positive set
is covered by at most $M_*$ packets, enlarging the fixed
polynomial there.

#pagebreak()
= An exit may skip a stage

Consider a point of positive weight in the open part at
stage $k<=2$ with
$
                   delta_k<=norm(W_I)<2delta_k .
$
For $k=1,2$ the support condition on $gamma$ gives (29)
with $T=T_k$. Thus $abs(lambda_i)>=exp(-2T_k)$
for every $i in I$. At $k=0$ this is vacuous.
We also allow as an initial point *any* positive physical
solution with $norm(F_s)>=delta_0$, before constructing
a weight.

By (27) some $j in S without I$ has
$abs(lambda_j)>=exp(-3Q T_k)$, since the terms of $I$
drop out of $W_I$. Adjoin that label to $I$ to get $I'$
of size $k+1$. Every product omitting one member of $I'$
now has norm at least $exp(-4Q T_k)$.
For $abs(I')=1$ this is the original lower bound on
$norm(F_s)$. Otherwise apply (28) to the omitted index
set and use the lower bound on each of the coefficients.

If $abs(I')<=2$ and $norm(W_(I'))<delta_(k+1)$ we have
(31). If instead $norm(W_(I'))>=delta_(k+1)$, adjoin
another label by exactly the same argument. The coefficient
bounds on the already designated labels are stronger than
$exp(-2T_(k+1))$. No upper bound on $norm(W_(I'))$
is needed for this step. There are at most three close
labels, so we either reach (31) at a higher stage or reach
a triple $I'=S$ with
$
                 abs(lambda_i)>=exp(-3Q T_2)
                                  quad(i in S). quad (32)
$
This proves the required alternative without assigning a
continuous choice of the new label.

#pagebreak()
= A final test at three contacts

We give a global weight for every input packet covering
the solutions with (32). At such a point all three
$abs(G_i)$ are at most
$
                   xi=(2n epsilon exp(3Q T_2))^(2/3).
$
The map $z mapsto (G_i)_(i in S)$ has inverse derivative
of norm at most $exp(C L)$ here. Indeed
$G_i=norm(b_i)^2 (z-z_i) dot (z-z_i)$ with
$z_i=b_i/norm(b_i)^2$. The $z_i$ are separated by
$exp(-C L)$ by inversion. The Gram determinant with
diagonal near zero and three nonzero off-diagonal entries
works as on page thirty-seven. The derivatives of
order two are bounded. Quantitative inversion therefore
puts $z$ within $exp(C L) xi$ of a common exact zero $z_*$
on a unique local branch. There are at most eight such
regular zeros for each triple, by ordinary Bézout.

On a ball about each relevant $z_*$ of radius
$
                         r=exp(-C_7 Q T_2)
$
all the $G_l$ outside the triple have moduli at least
$exp(-C L)$, by the four-column condition and the
derivative bounds. The constant in this lower bound may
be enlarged. All corresponding roots have fixed analytic
choices on the ball, with relative variation less than
$1/100$. Take $C_7$ sufficiently large before choosing
the final tail depth, so $exp(C L) xi<r/100$.

Keep the strong choices of one representative as in (32).
On this ball all three products $W_(S without {i})$
have norm at least $exp(-5Q T_2)$ by (28) at the
representative and the derivative bounds on these strong
functions throughout the ball. Increase $C_7$ for this
comparison if necessary.

#pagebreak()
= No escape from a triple ball

For every actual solution in the closed ball on those
strong sheets, (27) therefore forces
$abs(lambda_i)>=exp(-6Q T_2)$ on the triple. Indeed in
each omitted product only the term of the missing index
and the error remain. Other weak distances are bounded
below as on page forty-three, so the error estimate still
holds with an adjusted absolute constant.
Thus these three squared distances are at most
$(2n epsilon exp(6Q T_2))^(2/3)$ in modulus.
By the same local inversion, and the final choice of
the tail depth, the solution has distance less than $r/2$
from $z_*$. None can lie on the boundary.

Use weight one inside the ball for the chosen branches
off the triple and zero otherwise, allowing any choices
on the three labels. This is locally constant along
actual solutions. For a fixed input packet and strong
choices, at most $2^(D_0)$ lists of weak branches off
the triple are needed, by the relative variation bound.
Use all that occur at representatives with (32).
Summing over the at most $2^m$ strong lists, triples
and exact centers still costs at most (25) in the sum
over signs, absorbing the factor eight from the ignored
labels. This gives the terminal tests.

All precision requirements above are compatible. In
order, fix the geometric constants, the polynomial
multipliers for $T_0,T_1,T_2$ including the jet costs,
and the ball constant $C_7$. Then a bound
$epsilon<=exp(-P(m)U)$ with one sufficiently large
absolute polynomial ensures all the strict margins,
since $T_k$ is a polynomial multiple of $U$ and
$L<=H<=U$.

#pagebreak()
= Gluing the stages

Proceed backward from the terminal tests. For one input
packet take the stage weight on its open domain. For all
its output packets and all possible larger designated
sets take the global weights already constructed at the
higher stages. Use $2M_*$ times their sum as a background.
By the exit argument this dominates the stage weight
where $delta_k<=norm(W_I)<2delta_k$. It is harmless to
include tests for all possible choices instead of selecting
one at a time.

Take the maximum of the stage weight and background in
the open domain, and the background elsewhere. These
agree near the boundary in the solution space. For the
force threshold this was just proved. At the other faces
$abs(G_i)=tau$, the support condition, (29) and (30)
exclude even limiting positive contributions from the
stage weight. Hence the maximum is continuous and
subharmonic on all local holomorphic solution graphs.
It retains the lower bound for the prescribed starts in
that domain. There are at most three stages before the
terminal tests, so summing over the output packets and
the $O(n^3)$ possible sets still costs at most (25), with
an enlarged polynomial.

Use the positive packet for the initial test and also for
all higher tests needed when $norm(F_s)>=delta_0$ at a
physical solution, as on page forty-two. This gives a
global weight at least one on every physical root.
Apply page twenty-eight, using the new sign sum bound.
To allow strict margins for perturbations one may double
$L,H,U$ simultaneously after enlarging the polynomial in
the hypothesis. This proves (19).

#pagebreak()
= Choosing the cut after seeing the strengths

For clarity order the nonzero absolute strengths decreasingly
and let $h_i=log(1/abs(q_i))$, so $h_1=0$. Each choice of
$m<n$ with
$
             h_(m+1)>=P(m) max(L,h_m), quad h_m<=n L
$
allows (19) using $H=max(L,h_m)$ and
$U=min(n L,h_(m+1)/P(m))$. Take $P$ increasing and at
least two. This is a sufficient criterion only.

In particular suppose $L=O(log n)$ and for some *fixed*
$k$ all but at most $k$ strengths are at most
$exp(-D_n L)$ with $D_n arrow.r infinity$.
There is no lower bound on the first $k$ except the
normalization of the largest one. Cap the values
$max(1,h_i/L)$ at $n$ for $i<=k+1$. The product of the
first $k$ successive ratios tends to infinity.
A largest ratio therefore tends to infinity. Cutting at
the corresponding $m<=k$ gives $U/L arrow.r infinity$,
and hence a subexponential count. For bounded $k$ with
sufficiently large separation one should also compare
the stronger linear conclusion of the #weak.

More generally for $L=O(log n)$ and $m=n^(o(1))$,
$h_m<=n^alpha$ and $h_(m+1)>=n^beta$ with any fixed
$0<alpha<beta<=1$ suffice for a subexponential conclusion.
Neither theorem treats arbitrary strength distributions.
In particular a gradual increase of the logarithmic depths
can miss all useful cuts while the spread is already
outside the range of the #ann.

The jet, Green function and adaptive sign arguments here
are paper proofs. The referenced distance bound and the
regularization used in the final passage have Lean proofs.
