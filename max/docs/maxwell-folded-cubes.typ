#set document(title: "A third coordinate for folded Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let cl = link("maxwell-folded-clusters.typ")[clusters of folded contacts]
#let pa = link("maxwell-pivot-area.typ")[the largest minor estimate]
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let am = link("maxwell-folded-amplitudes.typ")[growing support]
#let ii = math.upright("i")

= A third contact coordinate

Put signed Coulomb charges at $(T,T^2,0)$ for
$T=plus.minus a_i$, $0<a_1<dots<a_m<=1$. Write
the real strengths using real $b_i,D_i$ as follows.
$
   n=2m, quad u_i=a_i^2, quad
     q_(i,plus.minus)=plus.minus b_i+sigma D_i, \
        max_i abs(D_i)=1, quad A_i=a_i b_i, quad
                  alpha_i=abs(A_i)^(2/3).
$
At tiny positive $sigma$ we give a subexponential
count of physical equilibria off the site plane,
subject to a test on the levels and odd strengths
and a growth condition on its parameters.
The result is simultaneous for *all* normalized
directions $D$, with no condition on the number
of nonzero entries or the proximity of individual
entries to zero.

Use the two levels at a folded contact as its
first two coordinates. The new coordinate comes
from a sum with poles at the levels. On each of
the difficult charts the poles cancel and the
contact limit depends on no exterior signs.
We bound the count by controlling the number
of these triples inside small cubes.

For regularly spaced levels with independent
random odd weights, the estimate will be
$
                  exp(n^(2/3+o(1))/delta)
$
with probability tending to one, where $delta$
is the quartet gap below. In particular this
applies with $delta=1$ on suitable deterministic
geometries. The arguments are on paper.

#pagebreak()
= Hypotheses

Use the geometric and strength margins of #cl,
page two. Fix $A,B>=1$ and take
$
  abs(T-T')>=n^(-A) quad (T!=T'), quad
          n^(-A)<=abs(q_(i,plus.minus))<=1 .
$
For any four distinct signed nodes $I$ with sum
of modulus at most $n^(-B)$, require two complete
levels or
$
 min_(epsilon in {1,-1}^I)
      abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta .
$
Use $delta=1$ if only complete levels occur.
Otherwise take $C_* h log n<=delta<=1$ where
$h$ is the largest gap of the ordered $arccos T$
including the endpoints $0,pi$. Assume
$
                     0<sigma<=exp(-n^(2M)) .
$
The weights $alpha_i$ are positive with fixed
polynomial bounds on their reciprocals.

Form the real numbers
$
 H_i=sum_(k!=i) frac(alpha_k,u_k-u_i), \
 H_(i j)=H_i+H_j+frac(alpha_j-alpha_i,u_j-u_i)
                                     quad (i!=j),             quad (1) \
 Lambda=max(1,max_(i!=j) abs(H_(i j))).
$
For every *ordered* pair use the point
$
              P_(i j)=(u_i,u_j,H_(i j)/Lambda).
$
Fix $0<rho<=1$ and $K>=1$, possibly depending
on the array. The test is that every closed
axis-parallel cube of side $rho$ contains at
most $K$ points. Put
$
                        L=ceil(K (log n)/rho).
$

#pagebreak()
= Result

*Theorem 1.* Assume $L<=c n$ for a sufficiently
small fixed $c>0$ depending only on $A,B$. Fix
$C_*,M$ sufficiently large in terms of $A,B$.
For sufficiently large $n$ in terms of $A,B$,
the physical equilibria off
the site plane are isolated on the positive
complex lifts and their number with complex
local multiplicities is at most
$
                  n^(O_(A,B) lr((L/delta))) .               quad (2)
$
Under the following asymptotic condition
$
                          L=o(n delta)
$
the count is $exp(o(n))$, even when the logarithm
of (2) would lose another factor $log n$.

All constants are uniform in $rho,K$ in the stated
range. Only (1) and the cube test use the odd
strengths beyond their size bounds. The assertions
apply to the maximum over all allowed $sigma,D$
at fixed levels and odd strengths. In particular
they include directions proportional to the real
cube roots of the $A_i$, for which the ratios
$D_i^3/A_i$ all coincide.

For example let the $u_i$ lie in $[1/4,1/2]$,
with consecutive gaps comparable with $1/n$.
Let the $alpha_i$ be independent uniform on
$[1/8,1/4]$, with any signs on the $A_i$.
For each fixed $0<epsilon<1/3$, the cube test
holds at $rho=n^(-1+epsilon)$ with a constant
$K=K(epsilon)$ with probability tending to one.
We give a quantitative choice tending to the
endpoint in Theorem 2. The angular or complete
level condition remains in force for the count.

The deterministic test is a restriction. A
two-dimensional distribution of triples can have
excess occupancy even at small scales.

#pagebreak()
= Contact calculation

Use complex coordinates $X,Y,D$ with
$
  R(v)=v^2+(1-2Y)v+D, quad R_i=R(u_i), \
  Q(T)=R(T^2)-2X T, quad r_T^2=Q(T)!=0 .
$
At physical positions take $D=X^2+Y^2+Z^2$,
independent of the notation $D_i$. With variable
strengths $q'_T$ use the lifted equations
$
           sum_T frac(q'_T,r_T^3) (1,T,T^2)=0                 quad (3)
$
as in #pp. Indeed if the three sums are
$S_0,S_1,S_2$, the Coulomb field at input on
positive lifts is
$(X S_0-S_1,Y S_0-S_2,Z S_0)$.
Both the row operation and the coordinate change
are regular off the plane with at most two heights.

Keep independent complex parameters about zero,
$
 q'_(i,plus.minus)=(1+xi_i) q_(i,plus.minus)+sigma y_(i,plus.minus),
        quad beta_i=alpha_i (1+xi_i)^(2/3)
$
using the powers one at the center. Allow disks
of radius $n^(-C_0 K)$ with slack, for a sufficiently
large fixed $C_0$. Use $P_*$ for changing fixed
polynomial bounds in $n$ depending on $A,B$.

On the region with $R_i!=0$ for all $i$ set
$
          W=frac(1,Lambda) sum_i beta_i frac(R'(u_i),R_i) ,
                                                                  quad (4)
$
where the prime indicates derivative in $v$.
Write $H_(i j)(beta)$ for (1) with weights $beta$
and keep $Lambda$ unchanged. We will use
$W$ only when
$
       u=abs(X)/S quad "is small", quad
       S=max(1,abs(X),abs(Y),abs(D)), \
        d=min_T abs(Q(T))/S quad "is much larger than" u .
$
In particular the moduli of the $R_i$ will be
comparable to the corresponding signed moduli.

#pagebreak()
= Cancellation of the two poles

In a real contact chart at $i,j$ use
$
   p_(i j)(v)=(v-u_i)(v-u_j), quad g=u_j-u_i .
$
Here “real” refers only to the choice of the
real cube root of $-A_j/A_i$. The estimates on
the band, recalled below, are
$
   1/P_*<=abs(R_i)/d,abs(R_j)/d<=P_*,
      quad abs(R_j-frac(beta_j,beta_i)R_i)<=P_* d^(5/2).     quad (5)
$
They imply $R=p_(i j)+O(P_* d)$ coefficientwise,
by monic interpolation.

We claim
$
             W=frac(H_(i j)(beta),Lambda)+O(P_* sqrt(d)).            quad (6)
$
Indeed put $z=(R_j-R_i)/g$. The two terms of
$Lambda W$ come to
$
 frac(beta_i (-g+z),R_i)+frac(beta_j (g+z),R_j)
             =frac(2(beta_j-beta_i),g)+O(P_* sqrt(d)).
$
This uses $beta_j/R_j=beta_i/R_i+O(P_* sqrt(d))$
and the formula for $z$. For $k!=i,j$ the level
evaluation is bounded below in modulus by $1/P_*$
for sufficiently small $d$, by the gaps. The
corresponding term is
$
     beta_k (frac(1,u_k-u_i)+frac(1,u_k-u_j))+O(P_* d).
$
The two sums $H_(i)(beta),H_(j)(beta)$ already
include $(beta_j-beta_i)/g$ from the two labels
themselves. This proves (6).

For the general region of page four we only have
$abs(W)<=P_* max(1,1/d)$. We will use a different
lower cutoff in the charts where (6) is unavailable.

#pagebreak()
= Interpolation on a cube

Return to the points $P_(i j)$ of page two.
There are polynomials $f_(i j)$ in three variables
with the following properties. Their total degrees
are at most $N<=C_1 L$, their coefficient sums
in modulus are at most $n^(C_1 L)$, and
$
  f_(i j) (u_k,u_l,frac(H_(k l)(beta),Lambda))
       = cases(1 & "(k,l)=(i,j)", 0 & "otherwise")             quad (7)
$
for all ordered pairs. Their coefficients are
holomorphic in the input disks of page four.
The constant $C_1$ can be fixed before the
input exponent $C_0$.

First build polynomials at the original points
in $[-1,1]^3$. Given a coordinate $v=cos phi$
there, take
$
    F_(q)(t)=abs(frac(1,q) sum_(j=0)^(q-1) e^(ii j t))^2
$
for real $t$, where $ii$ here denotes the
imaginary unit. Use the normalized expression
$
  k_(q)(cos theta,v)=
     frac(F_(q)(theta-phi)+F_(q)(theta+phi),1+F_(q)(2phi))
$
as a polynomial in $cos theta$.
Indeed the numerator is an even trigonometric
polynomial of degree below $q$, hence a combination
of Chebyshev polynomials. Its coefficient sum in
that basis is bounded by an absolute constant
by the expansion of the square. The ordinary
coefficient sum is at most $exp(O(q))$ by the
Chebyshev recurrence.

The polynomial is one at $v$ and bounded by two
on the interval. If $abs(cos theta-v)>=rho/2$,
both sines $abs(sin((theta plus.minus phi)/2))$
are at least $rho/4$ by the cosine difference.
Thus the expression is at most $32/(q rho)^2$
by geometric summation.
#pagebreak()
= Near neighbors and moving points

Set $q=ceil(64/rho)$ and take the product of
the three one-variable polynomials centered at
$P_(i j)$. At points of the cube at maximum
distance at least $rho/2$ from the center this
product has modulus at most $1/2$.

At the other points of the list within $rho/2$
in maximum norm there are at most $K-1$ exceptions
to handle. For each, take an affine factor vanishing
there and one at the center, using a differing
coordinate among the first two. Each coefficient
sum costs at most $P_*$ by the level gaps.
Multiply all these factors by the kernel product
raised to $ceil(C_2 K log n)$, with $C_2$
sufficiently large after $A$.

The resulting polynomial is one at its point
and has modulus at most $n^(-6)$ at every other
point of the list. The degree is $O(L)$, with
coefficient sum at most $exp(O(L))$, since
$K log n<=L$. On the real cube its modulus is
at most $n^(O(K))$ by the kernel bound two.
Hold the first two coordinates fixed there.
By Markov's polynomial inequality on $[-1,1]$,
its $j$th derivative in the last variable has
bound $n^(O(K))(C L)^(2j)$. Thus within complex
distance $n^(-3)$ of this interval the first
derivative is still at most $n^(O(K))$, by
Taylor expansion and $L<=n$.

Move the last coordinates by replacing $alpha$
with $beta$ in (1), keeping $Lambda$ fixed.
The maximum motion is at most $P_* n^(-C_0 K)$
by the gaps. Thus throughout the input disks
the square matrix of evaluations differs from
the identity by at most $2n^(-6)$ per entry
for large enough $C_0$. Invert by the convergent
geometric series. Taking linear combinations with
this inverse gives (7), preserving holomorphic
dependence and all the claimed bounds. We may
choose $N$ as a common integer degree bound.

#pagebreak()
= A family of polynomials

For a homogeneous quadratic $R$ in two variables
use coefficient notation $R=(a,b,c)$, so
$R(v)=a v^2+b v+c$ in the affine chart. Put
$
   E(R)=R(2), quad L_(z)(R)=a x^2+b x y+c y^2
                              quad "for" z=(x,y).
$
Use the compact set
$
 cal(Z)={z in CC^2:abs(x)^2+abs(y)^2=1,
       min_(v in [0,1]) abs(x-v y)>=1/32}.
$
At every contact $abs(L_(z)(p_(i j)))>=1/1024$
by factorization.

Every physical monic $R$ has $L_(z)(R)=0$ for
some $z in cal(Z)$. Indeed the mean of its roots
is $Y-1/2$. If $Y<=3/8$, choose a root of real
part at most $-1/8$. If $Y>3/8$, the imaginary
parts of both roots have modulus at least
$sqrt(1/8)$, since their squares in modulus are
$X^2+Z^2+Y-1/4$. For a chosen root of modulus
at most two, normalize the pair of that root
and one to norm one. The resulting distances
have the required lower bound. For a larger
root use the reverse triangle inequality instead.

Also, at any physical position
$
                     E(R)>=c_0 S
$
for an absolute $c_0>0$. This follows from
$E(R)=X^2+(Y-2)^2+Z^2+2$ and the definition
of $S$. Using this form in the construction
keeps the physical lower bound even when $S$
is arbitrarily large.

#pagebreak()
= Interpolating the contact limits

Put $D_*=N+1$. For each $z in cal(Z)$ interpolate
the data
$
          -frac(E(p_(i j))^(D_*),L_(z)(p_(i j)))
$
at the moving points in (7), by linear combination
of the $f_(i j)$. Average the resulting polynomial
with its interchange of the first two variables.
The data remain correct because they agree on
reversed pairs, including at the moved points.

The polynomial in the first two variables is
now symmetric. Replace those variables by the
roots of $v^2+b v+c$ and express the result in
$b,c$ and the third variable $w$. Its degree in
$b,c$ together is at most $N$, and its coefficient
sum is at most $n^(O(L))$. Indeed use the recurrence
for the sums of powers of the two roots, multiplying
by powers of $c$ for monomials with both exponents
positive. The additional cost is $exp(O(N))$.
Homogenize to degree $N$ in $a,b,c$, leaving $w$
untouched, to get $G_(z)(R,w)$. Define
$
       B_(z)(R,w)= E(R)^(D_*)+L_(z)(R) G_(z)(R,w).                 quad (8)
$
Then the following hold.
+ $B_(z)(p_(i j),frac(H_(i j)(beta),Lambda))=0$ exactly for
  every ordered pair.
+ At a physical monic $R$,
  $max_(z in cal(Z)) abs(B_(z)(R,w))>=(c_0 S)^(D_*)$
  for *every* value of $w$.
+ The polynomials have coefficients continuous
  in $z$ and holomorphic in the input disks.
  Their coefficient sums are at most $n^(O(L))$,
  and $D_*<=C_3 L$ for fixed $C_3$.

These bounds use no lower estimate for any
stationary scalar on a real chart.

#pagebreak()
= Distance ranges

Keep the notation of pages four and five. Use
$
 R_0=(product_T abs(Q(T)))^(1/n), quad
          Y_0=product_(T arrow.r T') abs((1+r_T/r_(T'))/2)
$
on the increasing cycle. Take the following
thresholds, with the fixed exponents chosen
successively large in the order displayed.
$
 d_0=n^(-F_0), quad r_*=n^(-F_*), quad d_1=n^(-F_1), \
             tau=n^(-F L), quad eta=n^(-G L).
$
Use $u<=2eta$, $d>=tau/2$ as the inner region
and require $abs(r_(i,+)/r_(i,-)-1)<1/2$ for
each level. This agreement has no boundary since
the ratios of the squares differ from one by
$O(eta/tau)$. It holds for positive lifts. The
level moduli are comparable to the corresponding
signed moduli as used on page four.

We recall the uniform facts from pages fourteen
and fifteen of #cl and page sixteen of #am.
For $d<=2 d_0$ on solutions, a unique quartet
of small nodes has all its normalized moduli in
$[d,P_* d]$, all others at least $1/P_*$, and
$S<=P_*$. Every physical solution has $d>=1/P_*$.
On such a quartet
$
     Y_0<=P_* d^(-2), quad R_0/S>=d^(4/n)/P_* .               quad (9)
$
The powers here are fixed before $F_0$. For
sufficiently small fixed inverse polynomial
displacement $u$ or smaller, the quartet consists
of two complete levels. Conversely on such a
quartet $u<=P_* d$.

These comparisons use polynomial margins on
the strengths, the signed Vandermonde estimates
and quartic interpolation. They apply on the
present smaller parameter disks.

#pagebreak()
= Two types of chart

At $d<=2d_0$ in the agreeing region the charts
of #cl, page fifteen, cover all solutions.
The incident levels $i,j$ use
$
              R_i=t^2, quad R_j=t^2(w^2+z_*), quad X=t^2 x_*,
                    quad w^3=-A_j/A_i .
$
Here $w$ denotes the choice of the cube root,
independent of the third variable in (8).
Exterior square roots at $p_(i j)$ specify the
remaining choices. On the lifts
$d/P_*<=abs(t)^2<=P_* d$, and the charts are
locally fixed.

In fact the proof there uses
$abs(x_*)<=P_* eta/tau<=abs(t)^3$ with $G$
sufficiently large after $F$. Also
$sigma<=abs(t)^3$ since $L<=n$ and $M$ is
sufficiently large. Thus the odd row multiplied
by $t^3$ puts a square root of $R_j/R_i$ within
$O(P_* d^(3/2))$ of the moved cube root, using
the two agreement signs. When the original $w$
is real the square of this moved root is
$beta_j/beta_i$. This gives exactly (5), hence
(6), throughout these real charts.

In nonreal charts we will stop at $d_1$, a fixed
inverse polynomial, instead of the smaller $tau$.
The scalar estimate there is uniform in the
even direction by pages thirty-two and thirty-three
of #cl. We specify the use of those estimates
below. Their power $M$ is fixed after the initial
analytic disk exponents. Neither the number of
terms in the interpolation nor the choice of
$rho,K$ affects the power needed in the small
amplitude assumption.

#pagebreak()
= Growth of the new factor

In the agreeing region put
$
                Z_*=max_(z in cal(Z))
                      frac(abs(B_(z)(R,W)),R_0^(D_*)) .
$
At the physical positions of interest this is
at least $n^(-O(L))$ by (8) and $R_0<=O(S)$.
At $d>=d_1/2$ it is at most $n^(O(L))$ by (4),
(8), $R_0>=d S$ and homogeneity. These upper
bounds may depend on the fixed $F_1$.

At $d<=2d_0$ in a real chart use (6) and
$R=p_(i j)+O(P_* d)$. Taylor comparison with
the first property of (8) gives
$
                   abs(B_(z)(R,W))<=n^(O(L)) sqrt(d)
$
uniformly. Indeed the polynomial and its first
derivatives have bounds $n^(O(L))$ throughout
balls of any fixed polynomial radius, since the
degree is $O(L)$ and the coefficient sum has
this bound. The inputs compared have fixed
polynomial size independently of $F,G$.

By (9), choosing the constant in $L<=c n$ so
$frac(4D_*,n)<=1/8$, we get
$
                       Z_*<=n^(O(L)) d^(3/8) .                quad (10)
$
The power in the prefactor is fixed before
$F,G$. Taking a maximum here preserves
subharmonicity of the logarithm on solution
disks. Each denominator is a power of a
nonvanishing holomorphic modulus locally on
such disks. The dependence on the auxiliary
unit pair $z$ is continuous on a compact set.
At a finite value of the logarithm one can use
the submean inequality of a maximizing entry.
At a common zero give the logarithm its extended
value. The positive parts used below are continuous.

#pagebreak()
= The inner weight

Throughout the inner region with agreement put
$
                     Y_*=n^(C_4 L) Y_0 Z_*^16 .
$
Choose $C_4$ fixed so $Y_*>=1$ at physical solutions
on positive lifts in that region. Indeed $Y_0>=1$
there by arithmetic and geometric means. In
a real chart at $d<=2d_0$ we have
$
                    Y_*<=n^(O(L)) d^4
$
by (9) and (10).

On $u<=eta$ use the inner weight $V$ below,
taking zero without agreement, below the relevant
cutoff, or where $Y_*=0$.
+ At $d>=d_0$ take $(log Y_*+1/4)_+$.
+ In each real chart use the same expression
  down to $d=tau$. Take $F$ large so this gives
  zero near that cutoff.
+ In each nonreal chart use, down to $d=d_1$,
  $
   (log Y_*+1/4-C_5 L (log n) chi(abs(t)/r_*))_+ ,              quad (11)
  $
  with $chi$ a smooth nonnegative function,
  one below one and zero above two.

By page eleven, $chi$ vanishes near $d_0$ and
is one near $d_1$ by choosing $F_*$ then $F_1$
sufficiently large. The bound for $Z_*$ above
$d_1/2$ and (9) make (11) zero near $d_1$ for
large fixed $C_5$. The choices across these
distance thresholds are therefore continuous on
the solution family. Only (11) incurs an error
in subharmonicity.

All powers needed in the choice of $F$ are fixed
before $F,G$. We can choose $C_0$ to work both
for the interpolation and for all fixed analytic
disk and chart requirements.

#pagebreak()
= The outer weight

We use pages twenty and twenty-one of #cl.
The first outer weight is the positive part of
the logarithm of
$
                     n^(M_1 L) (abs(X)/R_0)^4 Y_0
$
above $d=n^(-F_3 L)$ and zero below. Use zero
at any zero of the product. Use the full range
of $u$ if only complete levels occur in the
quartet condition. Otherwise restrict this weight
to $u<=eta_0$ for a sufficiently small fixed
inverse polynomial $eta_0=n^(-G_0)$.

For $eta/2<=u<=2eta$ wherever $V$ is evaluated
before taking positive parts, we have
$Z_*<=n^(O(L))$ with a constant independent of
$M_1,F_3$. Thus choosing $M_1$ large after $G,C_4$
makes the product at least $2Y_*$ since
$R_0<=O(S)$. This suffices for domination of
$V$ since $log 2>1/4$. It also gives weight at
least one on positive physical lifts with
$u>=eta$ in range. Here take $F_3$ sufficiently
large after $F,M_1$. Near this new distance cutoff
the quartet has complete levels so $u<=P_* d$.
Thus the product is bounded by
$
                   n^(M_1 L) P_* d^(2-16/n)
$
using (9), and the weight vanishes there.

In the angular case include the second product
of #am, page twenty-two, again using the positive
part of the logarithm above its cutoff and zero
below. To distinguish its parameters from our
inner cutoff and quadratic, write $F_a$ for its
distance exponent and $R_a$ for its mean. Its
product above $d=n^(-F_a)$ is
$
         n^(M_2 ell) (abs(X)/R_a)^ell Y_0 J_p, \
   ell=max(L,ceil(F_a)), quad p=ceil(K_1 ell (log n)/delta) .
$

#pagebreak()
= Combining the weights

By the estimates there, $R_a$ is comparable
to $S$, $J_p<=exp(O(p))$ and $J_p>=1$ for
physical solutions or $u<=2eta_0$ above this
cutoff. Near $u=eta_0$ there is a fixed inverse
polynomial lower bound on $d$ independent of
$F_a$, since a smaller quartet has complete
levels and $u<=P_* d$. Hence the second weight
dominates the first there for $M_2$ large after
$M_1,G_0$ and gives weight at least one on
positive physical lifts with $u>=eta_0$.

On the distance collar the product bounds there
for angular and complete quartets are respectively
$
 n^((M_2+C') ell +2F_a-K_1 ell/16) , \
 n^((M_2+C''+2K_1-F_a) ell+2F_a)
$
with $C',C''$ fixed independently of $F_a,K_1$.
Choose $K_1$, then $F_a$, then $C_*$ sufficiently
large to give vanishing near the cutoff. The mesh
constant is fixed independently of $L$, since
$p<=n^3$ for large $n$ by $delta>=1/n$.

Take the maximum of all weights on their
respective ranges, including $V$ on $u<=eta$.
Write $Psi$ for the result. It is continuous on
solutions, at least $1/4$ at physical solutions
on positive lifts at the given input. The outer
weights are subharmonic on holomorphic solution
disks wherever used, by the same property of
the logarithms in #cl, including removal at
ramification of the angular choices.

On the full radical graph a Borel majorant
for $Psi$ on solutions is
$
       C' n^3 bold(1)_(d>=n^(-C' L), Y_0>=n^(-C' L/delta)).     quad (12)
$
Indeed all factors multiplying $Y_0$ have bounds
$n^(O(L/delta))$ and $Y_0<=n^(O(L))$ above the
indicated distance threshold as explained next.

#pagebreak()
= Signs

The sum of (12) over signs at fixed position is
$n^(O(L/delta))$. Indeed the product of any
subset of the cycle factors is at most $n^(O(L))$.
Sum the positive changes in $log(abs(Q)/S)$ by
integrating level crossings. There are a bounded
number at each threshold by the fixed degree,
and the logarithmic range is $O(L log n)$.
For the sum of $Y_0^2$, average over independent
edge signs at cost two for the cycle relation.
The mean square on each edge is at most
$
              frac(1,2) max(1,abs(Q(T)/Q(T'))) .
$
The halvings pay for the signs and the same
integration applies, proving the claim.

When $L=o(n delta)$ we can bound the sign sum
by $exp(o(n))$. Use pages twenty-two and
twenty-three of #cl. Off $O(sqrt(n) log n)$
edges, one has
$
                 abs(Q(T)/Q(T')-1)<=C'/sqrt(n) .
$
Indeed normalize each linear factor to coefficient
norm one. For each with appreciable slope mark the
node closest to its zero. Away from incident
edges and the closing edge, each modulus has an
inverse polynomial lower bound by the gaps, and
its logarithm has total variation $O(log n)$ by
unimodality. The argument has bounded variation
allowing a jump at a real zero. This gives the
display after discarding the exceptional edges.

On each remaining edge one choice costs at most
$C'/sqrt(n)$ in the product. By the subset bound
and (12) there can be at most $O(L/delta)$ such
choices. This gives the assertion since
$
   2^(O(1+sqrt(n) log n)) sum_(j<=C' L/delta) binom(n,j)
                                      =exp(o(n)).
$
Both sign proofs also work on ordered paths with
a cost per component for the initial sign.

#pagebreak()
= The error bands

On holomorphic solution disks the negative part
of the Laplacian of $Psi$ is bounded by
$
 C' L (log n) frac(abs(dif t)^2,r_*^2)
      bold(1)_(r_*<=abs(t)<=2r_*, Y_0>=n^(-C' L))               quad (13)
$
in the nonreal charts of (11), writing
$abs(dif t)^2$ for the area density from the
squared derivative. Indeed the error comes only
from the smooth subtraction. Add a sufficiently
large multiple of $L(log n) abs(t/r_*)^2$ locally
to all terms of the maximum. This yields the
bound on the band, while below the indicated
sign threshold (11) vanishes with slack by the
upper bound for $Z_*$.

Across the full parameter range at most
$n^(O(L))$ charts occur in (13), also $exp(o(n))$
if $L=o(n delta)$. Fix $i,j,w$ and retain only
edges between consecutive positive nodes missing
the two incident levels. Discard also retained
factors smaller than $1/n$. There are $O(L)$ of
these by the subset bound of page sixteen and
(13). Thus the deletion list costs $n^(O(L))$
and also $exp(o(n))$ in the second case.

The remaining product is at least $n^(-O(L))$.
Replace exterior radicals there by their chart
values at contact. On the band the change of
each factor is $O(P_* r_*^2)<=n^(-3)$ by the
exterior gaps, taking $F_*$ sufficiently large.
Thus the product loses at most a bounded factor.
The new evaluations are radicals of the fixed
quartic $p_(i j)(T^2)$ with polynomial bounds
on moduli and reciprocals. Apply page sixteen to
the remaining paths with threshold $n^(-O(L))$.
There are $O(1+L)$ initial signs. Agreement gives
the negative nodes and the incident chart data
cost only a polynomial. This proves both claims.


#pagebreak()
= Control on the nonreal charts

We detail the use of pages twenty-four,
twenty-five and thirty-two to thirty-three of
#cl. For (11) write
$
       p=t sum_T q'_T/r_T .
$
Solve $p_(x_*)=p_(z_*)=0$ in the chart of page
eleven and put $p_*$ equal to the stationary value.
At the zero parameter, zero amplitude and
$t=x_*=z_*=0$, the transverse Hessian has zero
diagonal and mixed entry $-3A_j/w^5$. Thus the
inverse norm has a polynomial bound. By the
implicit graph argument in #pp, pages seven and
eight, on fixed inverse polynomial disks there
is a unique small solution depending holomorphically
on $t$ and parameters. Choose the chart disk
exponents before $F_0$ to include the required
bands. The last equation is then
$
                 cal(R)=(t p'_* -p_*)/sigma=0 .
$
The quotient has a polynomial upper bound
independent of $sigma$. Indeed $p_*=0$ at zero
amplitude by oddness also with the input changes
on page four. Apply Cauchy estimates in the
amplitude and $t$ on slightly reduced disks.

At zero input changes one has
$
           cal(R)=2t^2 cal(F)'(t)+O(P_* sigma), quad
           cal(F)=sum_l D_l/s_l
$
on the graph $sum_l A_l/s_l^3=0$ with $s_l^2=R_l$,
$s_i=t$, $s_j/t$ near $w$ and fixed exterior signs.
Indeed this is the zero amplitude graph with
$x_*=0$ and the first derivative of $p_*$ in
the amplitude is just $2t cal(F)$ by stationarity.
Use the holomorphic extensions for expressions
where the pole at zero has canceled.

#pagebreak()
= A lower bound and isolation

For nonreal $w$, pages thirty-two and thirty-three
of #cl give
$
                  sup abs(t^2 cal(F)'(t))>=exp(-n^M)
$
on a fixed inverse polynomial disk for $M$ large
enough. This uses the pole coefficient
$D_i+D_j/w$ if either incident entry has modulus
at least $exp(-n^(M/2))$. Otherwise the exterior
entries have maximum modulus one and the distinct
imaginary parts of the axial slopes there give the
bound via the moment calculation in #pp. Restoring
the two incident entries costs $O(P_* exp(-n^(M/2)))$,
within the slack in that proof.

Hence at zero input changes $sup abs(cal(R))$
is at least $exp(-P_*)$ also on $abs(t)<=r_* /2$.
Use the amplitude bound and three circles from
a disk twice the test radius, with at most
$O(log n)$ loss in the logarithm. Here allow
fixed polynomial powers after fixing $M$. For each
array the same estimate holds with a factor two
loss at all sufficiently close input centers,
by continuity and finiteness of the chart list.

On any algebraic solution curve at the original
input, no open part can meet the active nonreal
chart regions. Indeed $t$ must vary by uniqueness
of the graph and finiteness of radical choices.
This contradicts the lower bound. In particular
the error bands with their open chart neighborhoods
are avoided. Thus $Psi$ is bounded subharmonic on
the curve and extends to its compact normalization
as a constant. Some ratio of the evaluations of
$Q$ varies, since otherwise interpolation and
monicity fix the position. The ratio has a pole,
so $d$ tends to zero somewhere and the constant
is zero. This precludes such a curve through a
specified physical lift, by page fifteen. Hence
these lifts are complex isolated, by cutting
any larger component by planes through the point.

#pagebreak()
= Counting the bands

On a nonempty Zariski open set of parameters
there is a constant finite number of solutions
and all are simple, by regular values and
constructibility as on page eighteen of #pa.
Indeed $sigma>0$ gives all independent strength
directions, and the columns have rank three by
Vandermonde. Take such a good center arbitrarily
close to zero so the estimates on page nineteen
apply. Use lines from the center with coordinate
$zeta$, with directions in independent disks
about zero of radius $n^(-C_0 K)/4$. Stay in
the parameter disks on $abs(zeta)<=2$.

On the good set along such a line the trace of
$Psi$ has Laplacian bounded below by minus the
measure $nu$ summing (13) on the solution branches.
For one chart its contribution to
$
          integral_(abs(zeta)<=1) log frac(2,abs(zeta))
                                               dif nu(zeta)       quad (14)
$
is at most $P_* L log n$. In fact for fixed $t$
outside a discrete set, Jensen bounds the sum of
the logarithms in (14) for zeros of
$cal(R)(t,zeta)$ by
$
                 log frac(P_*,abs(cal(R)(t,0))) .
$
Integrate over the band in $t$ by change of
variables. This accounts for $abs(dif t)^2$
in (13), since each $(t,zeta)$ gives at most
one solution on the chart, and constant $t$
branches contribute zero.

The last display is nonnegative and has a value
at most $P_*$ within $abs(t)<=r_* /2$. Its mean on
every band circle is at most $3P_*$ by the
Poisson inequality. This proves the contribution
bound. Thus (14) is at most $n^(O(L))$ and also
$exp(o(n))$ if $L=o(n delta)$ by page seventeen.

#pagebreak()
= Returning to the given strengths

Correct the trace by adding
$
    frac(1,2pi) integral_(abs(w)<=1) log frac(abs(zeta-w),2)
                                                    dif nu(w).
$
As on page twenty-seven of #cl the sum is
subharmonic in the unit disk off finitely many
bad parameters and extends across them by boundedness
above. Indeed the correction is nonpositive,
continuous inside at good points by locally bounded
density. Its cost at zero is bounded by (14).
By the circle inequality, passing to radius one
using the bounded original trace and continuity
at good boundary points, the trace at the center
is at most its boundary mean plus this cost.

Average directions with independent uniform area
laws. Rotation invariance gives a product of
independent disks centered at the good center.
Apply Theorem 1 of #pa to (3) with parameters
$1+xi_l$ and $y_(l,plus.minus)$. Each column uses
at most two radicals with bounded degrees, and
the rank is three. The parameter moduli are bounded
and the density bound cubed costs $O(n^(6 C_0 K))$.
Use (12), independent of the moving parameters,
as the Borel weight. Its sign sum has the bounds
on page sixteen. This proves (2) for the trace
at the good center, with the sharper estimate
$exp(o(n))$ under $L=o(n delta)$, since
$K log n<=L$.

Take any finite selection of the isolated physical
lifts at the given input. By conservation of
number and continuity, at sufficiently close good
centers disjoint small neighborhoods contribute
at least $1/8$ per original multiplicity to the
trace. This proves Theorem 1, allowing for at
most two heights at each position in (3).


#pagebreak()
= Random odd strengths

*Theorem 2.* Fix $J>=2$. Suppose the levels
$u_i$ lie in $(0,1]$ and consecutive gaps
are between $1/(J n)$ and $J/n$. For any fixed
common scale $1/n<=lambda<=1$ take the
$alpha_i/lambda$ independent uniform on $[1/8,1/4]$.
For $1/n<=rho<=1$ and an integer $1<=d<=m/4$,
the probability that the cube test fails with
$K=d(d+1)$ is at most
$
   12 rho^(-3) (6J^2 d)^(4d^2)
             (7000 J^4 n^2 rho^3 (log n)^2)^d .              quad (15)
$
Here $d$ denotes a forest size for this argument.
We work with the unnormalized last coordinate
$H_(i j)/(lambda n)$ to avoid conditioning on $Lambda$.
By the gaps and harmonic summation
$
     frac(abs(H_i),lambda n)<=J log n, quad frac(Lambda,lambda n)<=3J log n .
$
Thus a cube as on page two gives a box in these
coordinates with side bounds
$
                rho, quad rho, quad 3J rho log n .
$
Cover all such lists by a fixed grid. Start at
the lower endpoints of
$[0,1]^2 times [-3J log n,3J log n]$ with the
displayed steps, and take boxes of twice those
widths from the grid points in that domain.
There are at most $12 rho^(-3)$ boxes and any
one list fits in some box, by rounding its
coordinate minima down.

The first two sides of a fixed box leave at most
$(3J n rho)^2$ candidate edges, counting ordered
pairs. If more than $K$ occur, some $d$ edges
form a forest after forgetting orientation.
Indeed take the simple graph and span each
component by a tree. If the tree sizes in edges
are $b_i$ with $sum b_i<d$, even all possible
orientations of all component edges give at
most $sum b_(i)(b_i+1)<=d(d-1)$.

#pagebreak()
= A conditional density

Fix a candidate forest of $d$ edges in the box.
Let $S$ be its set of $v<=2d$ endpoints. For
every $i in S$ select a distinct $t_i$ outside
$S$ at index distance at most $2v$. This is
possible greedily, since $2v<=m$ and at least
$2v$ indices are available before exclusions,
even at the ends of the array.

Condition on every weight except the $alpha_(t_i)$.
The vector of $H_i/(lambda n)$ for $i in S$ is a fixed
translation of the image of the remaining weights divided by $lambda$
under the Cauchy matrix
$
           C_(i j)=frac(1,y_j-x_i), quad
           x_i=n u_i, quad y_i=n u_(t_i).
$
Both lists have gaps at least $1/J$, and
$abs(y_i-x_i)<=2J v$. Therefore
$
 abs(det C)=
   product_i frac(1,abs(y_i-x_i))
   product_(i<j)
       abs(frac((x_i-x_j)(y_i-y_j),(y_i-x_j)(y_j-x_i)))
                  >=(3J^2 v)^(-v^2).
$
Indeed one cross distance is at most
$(1+2J^2 v) abs(x_i-x_j)$ by the triangle
inequality and the other is at most
$(1+2J^2 v) abs(y_i-y_j)$. The conditional
density is at most $8^v (3J^2 v)^(v^2)$.

For each forest edge the correction
$(alpha_j-alpha_i)/(lambda n (u_j-u_i))$ in (1) is
fixed under the conditioning. Change the $v$
coordinates to their sums along edges plus
one original coordinate per component. This
map has determinant of modulus one, by removing
nonroot leaves successively with their incident
edges. Each sum is constrained to an interval
of length $6J rho log n$, and each root coordinate
to one of length $2J log n$.

#pagebreak()
= The probability and the endpoint

The probability for a fixed forest in its box
is thus at most
$
     8^v (3J^2 v)^(v^2) (6J rho log n)^d
                                     (2J log n)^(v-d).
$
This bound is independent of the conditioned
values. Multiply by $(3J n rho)^(2d)$ and the
box count, and use $v<=2d$. Since
$8^2 dot 6 dot 2 dot 3^2=6912$, this proves (15).

For fixed $0<epsilon<1/3$ choose
$
   rho=n^(-1+epsilon), quad d=ceil(frac(6,1-3epsilon)) .
$
Then $n^2 rho^3=n^(-(1-3epsilon))$. The probability
in (15) is at most
$
 12 (6J^2 d)^(4d^2) (7000J^4)^d
          n^(-3-3epsilon) (log n)^(2d) ,
$
which is at most $n^(-2)$ for sufficiently large
$n$ depending on $J,epsilon$. Under its remaining hypotheses Theorem 1 gives
a logarithmic count bound of order
$O_(A,B) lr((d^2 n^(1-epsilon) (log n)^2/delta))$.

To pass to the endpoint put $s=log n$ and take
$
          d=floor(sqrt(s/(log s))), quad
          rho=n^(-2/3) exp(-8 sqrt(s log s)).
$
For sufficiently large $n$ in terms of $J$,
$rho>=1/n$ and $1<=d<=m/4$. The logarithm of
(15) is bounded by
$
     4s+4s+s-24d sqrt(s log s)<=-3s .
$
Indeed $log(6J^2 d)<=log s$ and
$d log(7000J^4 s^2)<=s$, while
$d sqrt(s log s)>=s/2$. This proves a single
growing-size estimate with the required
probability, including all constants that
grow with the forest size.

#pagebreak()
= Consequences and geometry

With the last choice,
$
             L<=1+2 n^(2/3) exp(8 sqrt(s log s)) s^2
                      = n^(2/3+o(1))
$
as an upper bound. Hence $L<=c n$ eventually
and under the remaining hypotheses of Theorem 1,
with probability at least $1-n^(-2)$,
the count bound in (2) gives
$
                        exp(n^(2/3+o(1))/delta) .
$
The term $o(1)$ is uniform for fixed $A,B,J$.
This is subexponential for fixed $delta$, also
for $delta>=n^(-1/3+gamma)$ with fixed $gamma>0$
if the geometric conditions hold. The event
uses no signs on the $A_i$ and no even strengths.

For $u_i in [1/4,1/2]$ and $lambda=1$ we have
$
 abs(b_i)=alpha_i^(3/2)/sqrt(u_i) in [1/16,1/4].
$
Thus all allowed $sigma,D$ satisfy the strength
bounds for large $n$, and the signed node gaps
are at least $1/(2J n)$. In fact these geometries
have a macroscopic angular gap, so for large
$n$ they must meet the complete level alternative
to use Theorem 1.

For a deterministic choice at each large $n$,
start with $u_i=1/4+i/(8m)$ and perturb independently
uniformly by at most $n^(-4)$ on either side.
Then $J=8$ works and the signed gaps admit
$A=2$. Any quartet other than two complete levels
contains a single signed node at some level.
Condition on all other perturbations. The sum
has derivative in modulus at least $1/2$ in
that remaining level, so the chance of a sum
of modulus at most $n^(-10)$ is at most $2n^(-6)$.
The union over fewer than $n^4$ quartets has
probability less than one. Fix any successful
array. This gives $B=10$, $delta=1$, independent
of the strength choices.

#pagebreak()
= A decreasing quartet gap

Here is an example activating the angular test.
Fix $0<gamma<1/3$ and set
$
             a=n^(-gamma), quad x=3/10, quad y=7/10 .
$
Prescribe four positive magnitudes
$
                        x-a, quad x, quad y, quad y+a .
$
Include their squares as levels in an array
of $m$ levels in $[2/n,1-2/n]$, including both
endpoints and with consecutive gaps comparable
with $2/n$. Indeed assign to each of the four
interior levels its nearest index in the equally
spaced array, then interpolate linearly in the
indices between successive prescribed positions.
Since even the shorter prescribed gaps are much
larger than $1/n$, the consecutive spacings are
$(2+o(1))/n$.

Perturb all levels except the four squares
independently as on page twenty-five. With
$J=8$ and signed gap exponent $A=2$ the required
spacings persist. A quartet consisting of one
pair and two other unpaired nodes has sum of
modulus at least $n^(-2)$ by the signed gaps.
Among four unpaired nodes having at least one
perturbed level, the same conditioning argument
excludes sums of modulus at most $n^(-10)$
simultaneously for some choice. Fix it.

On the four prescribed magnitudes the only
small sums are
$
                (x-a)-x-y+(y+a)=0
$
and its negative. Indeed equal signs within
either nearby pair leave a nonzero limiting
sum since $x!=y$. With opposite signs within
each pair the other possibilities give
$plus.minus 2a$.

#pagebreak()
= Angular and strength margins

For $f(t)=sqrt(1-t^2)$, consider all sign sums
of $f$ evaluated at the four prescribed
magnitudes. Equal signs within either nearby
pair again leave a nonzero limit, since
$f(x)!=f(y)$. With opposite signs within both
pairs the least modulus is
$
   abs(abs(f'(y))-abs(f'(x))) a+O(a^2)>=a/4
$
for large $n$ by $abs(f'(t))=t/sqrt(1-t^2)$.
It is also $O(a)$. Thus we can use $delta=a/4$
and $B=10$. The mesh of signed angles is
$O(n^(-1/2))$, since $arccos sqrt(u)$ has
derivative of modulus $1/(2sqrt(u(1-u)))$
and the gaps in the level interval, including
the ends zero and one, are $O(1/n)$. Integrate
on each half of the interval, then reflect the
angles. This verifies $C_* h log n<=delta$ for
every fixed $C_*$ eventually.

Take $lambda=n^(-1/3)$. The perturbed levels lie
in $[1/n,1]$, so
$
   frac(n^(-1/2),8^(3/2))<=abs(b_i)
                  =frac(alpha_i^(3/2),sqrt(u_i))<=1/8.
$
Thus $A=2$ also works for the strengths, for
every orientation of the odd charges and every
allowed $sigma,D$.

Theorem 2 and page twenty-five now give
$
                     exp(n^(2/3+gamma+o(1)))
$
for the maximum count over those choices with
probability at least $1-n^(-2)$ over the scaled
weights. The fixed geometric data here include
a quartet of four unpaired nodes with zero sum.

#pagebreak()
= A restriction of the test

On the deterministic arrays of page twenty-five take all
$alpha_i$ equal to a fixed $alpha in [1/8,1/4]$.
For the unperturbed progression of step $Delta$
one has
$
 H_i=frac(alpha,Delta)
          (sum_(k=1)^(m-i) frac(1,k)-sum_(k=1)^(i-1) frac(1,k)),
       quad H_(i j)=H_i+H_j .
$
The allowed perturbations change each $H_i$
by $O(n^(-2))$, by summing the individual errors
$O(n^(-2)/abs(k-i)^2)$ at $k!=i$. The identity
for $H_(i j)$ persists. Thus $Lambda$ is comparable
with $n log n$, by using two labels at the same
end, and adjacent differences of $H_i$ in the
middle half are bounded.

Take two disjoint middle intervals of indices,
each containing a small constant times $n rho$
consecutive indices, when $n rho$ is sufficiently
large. All their cross pairs in a fixed order
fit in a single cube, since the widths of the
first two coordinates are at most $rho$ for a
small enough constant, and the third has width
$O(rho/(log n))$. Hence $K$ must be at least
a constant times $(n rho)^2$. This forces
$L$ at least a constant times $n log n$.
For bounded $n rho$ the same conclusion follows
from $K>=1$.

Thus size and gap bounds alone do not give the
cube hypothesis at a useful scale. The argument
also requires the specified small positive
amplitude. It leaves the general count with
arbitrary signed strengths open.
