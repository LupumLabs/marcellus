#set document(title: "Dual axial growth and local nodal area for Coulomb fields")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let line = link("maxwell-line-growth.typ")[Line counts with multiplicity and growth]
#let residue = link("maxwell-residue-packing.typ")[Near-linear packing by projected Coulomb moments]
#let lp = math.op("log⁺")
#let area = math.cal("H")

= Dual axial growth and local nodal area

Let $u$ be a unit vector in $RR^3$, $E_(p)(y)=u dot (y-p)/norm(y-p)^3$
and $B_s=B(0,s)$. For a sufficiently large absolute $R$, consider
$
  f(y)=sum_(i=1)^M q_i E_(p_i)(y) + h(y)
$
with arbitrary real coefficients, and $h$ real harmonic and bounded
by $A>=1$ on $B_R$. The singular sites can be anywhere. We allow
in addition one cluster contribution
$
    sum_(p in P) Q_p E_(p)(y), quad
    sum_(p in P) abs(Q_p)<=A, quad P subset B(w,(c eta)^C),
$
where $P$ is finite, $0<eta<=1$, $c>0$ is a small absolute constant
and $C$ a large one. Without the cluster ignore all conditions on $w$.

*Theorem.* Suppose at $x in B_1$ we have $abs(f(x))>=delta>0$ and
all distances to $p_i,w$ are at least $eta$. Then the nodal area
off the poles satisfies
$
  area^2 {y in B_1 : f(y)=0, norm(y-w)>=eta}
    <= C' (M+log^2(2/eta)+lp(A/delta)
       +sum_i lp(1/norm(x-p_i))) . quad (1)
$
Here $lp(t)=max(0,log t)$. The sum of logarithms is intentionally
evaluated at one point. In particular (1) costs
$O(M+1+lp(A/delta))$ at fixed clearance. The number of sites in
the cluster does not enter the bound.

The proof gives a real interpolation inequality for Coulomb profiles
with an analytic remainder and arbitrarily clustered interpolation
nodes. It uses the dual potential of
#link("https://arxiv.org/pdf/2609.00336#page=2")[Oliveira, Theorem 2],
the axial index identity in #line and a quantitative estimate for
the dual field in the meridian plane. The final application to
packing is on the last two pages. These are paper proofs.

#pagebreak()
= A line interpolation inequality

Fix $0<alpha<1$ and $0<beta<1$. Constants through the proof of
the line result may depend on these two numbers. With unit
direction $e$, write
$
  f(t)=sum_i frac(A_i+B_i t, ((t-a_i)^2+b_i^2)^(3/2))
         + h(t) + sum_(p in P) Q_p E_(p)(t e) .
$
Here $a_i$ and the coefficients are real, $b_i>0$ and $i$ runs
from one to $M$. Take $h$ holomorphic and bounded by $A>=1$ in
$abs(t)<R_0$ for a sufficiently large fixed $R_0$, real on the
real interval. Use the same cluster convention as on page one,
with $w$ off the line. Suppose
$
   abs(f(0))>=delta>0, quad
   d_i=norm((a_i,b_i)), quad norm(w)>=eta .
$
For distinct nodes $t_1,dots,t_n$ in $[alpha,1]$ require
$norm(t_j e-w)>=eta$. Put $eta_0=min({eta} union {d_i : 1<=i<=M})$
and write
$
   D= M+log^2(2/eta_0)+lp(A/delta)+sum_i lp(1/d_i).
$

*Claim.* For $n>=C D$ the values $f(t_j)$ cannot all vanish.
If also $abs(t_j-t_l)>=beta/n$ for $j!=l$, then
$
                  max_j abs(f(t_j))>=delta exp(-C' n). quad (2)
$
The point of the first assertion is that it allows the nodes to
approach one another arbitrarily closely. Only the second assertion
requires the separation. Our proof will use the second assertion to
spread lower bounds to several observation points before using
the first assertion along rays from those points.

We prove auxiliary estimates with absolute or fixed constants
denoted by $C,c$ which can change between occurrences. The
threshold on $n$, the size of $R_0$ and the smallness of the cluster
will be chosen after these estimates. The bounds on $h$ and the
cluster mass need no comparison with the coefficients $A_i,B_i$.

#pagebreak()
= The dual field and its indices

Put $t_0=0$. For real weights $lambda_j$ on the nodes $t_0,dots,t_n$
consider the three-dimensional potential
$
   U(y)=sum_(j=0)^n frac(lambda_j,norm(y-t_j e)).
$
Identify its meridian plane with $z=a+"i" b$, where $a$ measures
displacement along $e$ and $b$ is signed transverse displacement.
Write $G=U_a-"i" U_b$. It has the same modulus as the full gradient.
Away from the active poles,
$
 U_(a a)+U_(b b)+U_b/b=0, quad
 overline(partial) G=-U_b/(2 b), quad overline(partial)=(partial_a+"i" partial_b)/2 .
$
The quotients extend at ordinary axis points by evenness.

We use the following facts from pages two and three of #line.
At a zero of the meridional gradient its first nonzero Taylor term
has a degree $m>=1$. The real gradient winds $-m$ there and is
nonzero on sufficiently small punctured disks. Off the axis the
leading term of $G$ is a nonzero multiple of $(z-z_*)^m$. Each
active pole has gradient winding one. For nonzero weights, meaning
a vector not identically zero, we have
$
   sum_("gradient zeros") m =
     #text("number of active poles") - 1 - ell, quad (3)
$
where $ell$ is the first nonzero moment order
$sum_j lambda_j t_j^ell !=0$. In fact the leading term at infinity
is the exterior Legendre mode of this degree with gradient winding
$1+ell$. Subtracting the windings at the poles gives (3).

There will be prescribed zeros off the axis accounting for the
entire right side of (3). In particular none of the nodes then has
zero weight and there are no gradient zeros on the axis. The next
estimates apply to such fields. They do not require quantitative
separation among $t_1,dots,t_n$. We assume $n>=1$.


#pagebreak()
= Comparing exterior moments to one residue

Let $v$ run through the zeros of $G$ with multiplicities $m$,
all off the axis. Set
$
  mu=max_(0<=j<=n) abs(sum_(l=0)^n lambda_l t_l^j), quad
  d=min({1} union { abs(v) : G(v)=0 }) .
$
The main dual estimate is
$
    log frac(mu,abs(lambda_0))
       <= C (n + log^2(2/d)+sum_v lp(1/abs(v))). quad (4)
$
By Vandermonde $mu>0$. Repeated zeros enter repeatedly on the
right. A separate estimate will control $G$ near an excluded
cluster. We first give a bound on a small disk about $t_0$.

== Recurrence and a circle estimate

If $s_j in [-1,1]$ and $c_k=sum_(j=1)^m w_j s_j^k$, then
$
     abs(c_k)<=2^(C(m+k)) max_(0<=i<m) abs(c_i). quad (5)
$
Indeed multiply the generating series by $product_j (1-s_j z)$.
The result is a polynomial of degree below $m$, with coefficients
bounded by $2^m$ times the initial maximum. The reciprocal product
has coefficients bounded by $binom(m+k-1,k)$, proving (5).

Consider any regular axial potential $V$ of $n$ distinct poles at
positive axis distances $r_j>=1$, with signed weights $w_j$.
Regular here means that the open unit ball contains no poles.
At radius $r<1$ and polar angle $theta$ its expansion is
$
 V(r,theta)=sum_(k>=0) c_k r^k P_(k)(cos theta),
      quad c_k=sum_j w_j r_j^(-k-1),
$
where $P_k$ is the Legendre polynomial. Write
$B=max_(1<=k<=n) abs(c_k)$. By (5) applied to the shifted
sequence, $abs(c_k)<=2^(C(n+k)) B$ for $k>=1$.

#pagebreak()
= A small disk about the pole

For some fixed small $s>0$ we have
$
  max_(r<=s) norm(nabla V)<=exp(C n) B, quad
  min_(r=r_*) norm(nabla V)>=exp(-C n) B
$
for some $s<r_*<5s/4$. For the upper bound use the series and
the derivative bound $C 4^k$ on the unit ball for the homogeneous
mode of degree $k$. This follows from the interior derivative
estimate on the ball of radius two and $abs(P_k)<=1$ on $[-1,1]$.

For the lower bound truncate at degree $2n$ and substitute
$y=s Y$. The polynomial circle lemma, formula (6) of #line with
exponent one, bounds the minimum gradient in $Y$ on some circle
of radius between one and $5/4$ below by $C_1^(-n) s^n B$.
Here the zero polynomial is harmless and otherwise we use that
one of the first $n$ nonconstant coefficients has this size before
the factor $C_1^(-n)$. The differentiated tail on this annulus
is at most $C_2^n s^(2n+1) B$ for all sufficiently small $s$, by
the preceding coefficient and derivative bounds. Fix $s$ small
enough that the tail costs at most half the lower estimate.
Return to the original variable to obtain the claim.

Apply this to the regular part of $U$ after scaling the disk of
radius $r_0=alpha d/4$ to radius one. All its other poles are now
beyond radius one. In these coordinates the full potential is
$lambda_0/(r_0 r)+V$. The real gradient on the selected circle
has winding one because there are no zeros in the punctured disk.
If the regular gradient strictly dominated the central field on the
circle, the winding would be nonpositive by homotopy and the
negative indices of all regular zeros. Thus
$exp(-C n) B<=abs(lambda_0)/(r_0 s^2)$. Combining both estimates
and undoing the scaling gives
$
  abs(G(z))<= exp(C n) abs(lambda_0) d^(-2)
       quad #text("for") quad s r_0/2<=abs(z)<=s r_0 . quad (6)
$

#pagebreak()
= A complex logarithm of the corrected field

Outside zeros and poles define
$
    W(z)=G(z) product_(j=0)^n (z-t_j)
           product_v frac(1+abs(v),z-v) .
$
At each off-axis zero the leading term of $G$ shows that $W$
extends continuously and without zeros. At each pole $t_j$,
$G$ has leading term $-lambda_j/((z-t_j) abs(z-t_j))$, so $W$
has winding zero there too. Thus it has a continuous logarithm
$L$ on the punctured plane, including the removed zeros and
excluding the poles. Indeed the winding vanishes around each
puncture, which suffices by the winding criterion for a logarithm.
At a pole $L(z)=-log abs(z-t_j)+O(1)$ with fixed configuration.

Choose an outer radius $8<R<9$ avoiding the zero radii and with
$
    sum_v lp(frac(1+abs(v), abs(R-abs(v))))<=C n.
$
This follows by integrating in $R$, since each term has bounded
integral and (3) counts at most $n$ terms. Define the holomorphic
function $J$ by the Cauchy integral of $L$ on this circle. Then
for $abs(z)<R$ away from poles and zeros,
$
    abs(L(z)-J(z))<= C integral_(abs(w)<R)
            frac(g(w),abs(w-z)) dif "area"(w), quad
    g(w)=frac(abs(U_(b)(w)),abs(b) abs(G(w))) . quad (7)
$
Here $b=Im w$ and values on null sets are immaterial.
Indeed $abs(overline(partial) L)=g/2$ off the exceptional points.
Use Cauchy–Pompeiu on the disk with small circles excised at those
points. The contour integrals there vanish in the limit by the stated
behavior of $L$. The integrability needed in this argument also
follows from the next estimate. We will only need (7) away from
the exceptional points.


#pagebreak()
= An integrable bound across the axis

There is a set $X subset RR$ with $1<=abs(X)<=C n^2$ such that
for $w=a+"i" b$ we have almost everywhere
$
      g(w)<= C min(1/abs(b), n/"dist"(a,X)). quad (8)
$
For each interval of the axis complementary to the poles, write
$H(a)=U(a,0)$ as its rational function, a signed sum of simple
fractions. The derivative $H'$ has denominator
$product_j (a-t_j)^2$ and nonzero numerator of degree at most
$2n$. Include in $X$ all poles and the real parts of the numerator
roots for all these intervals.

Put $l="dist"(a,X)>0$. On $abs(z-a)<=l/2$ the logarithmic
derivative of this rational $H'$ is bounded by $C n/l$, by factoring
the two polynomials. Thus for $abs(b)<=c l/n$ we have
$
   H'(a+"i" b cos theta)=H'(a) (1+O(n abs(b)/l))
$
uniformly. The axisymmetric harmonic extension here is
$
  U(a,b)=frac(1,pi) integral_0^pi H(a+"i" b cos theta) dif theta .
$
For each fraction this follows by expanding at $b=0$, since the
average of $cos^(2k) theta$ is $4^(-k) binom(2k,k)$ and the odd
moments vanish. The expansions apply in a neighborhood because
$abs(b)$ is smaller than the distance to every pole.
Differentiating, $U_a$ averages $H'$ and $U_b$ averages
$"i" cos theta$ times $H'$. Consequently $abs(U_a)>=abs(H'(a))/2$
and $abs(U_b)<=C n abs(b H'(a))/l$ for small enough $c$.
This proves (8) there. Elsewhere the bound $g<=1/abs(b)$ suffices.

#pagebreak()
= Cauchy integrals on selected circles

On every disk of radius $r$ the integral of $g$ is at most
$C r log(2n)$. Indeed integrate (8) first along a vertical segment
of length at most $2r$, bounding its integral by the centered one.
The result is at most
$
   C (log(2n)+lp(r/"dist"(a,X))) .
$
The average of the second term on any interval of length $2r$ is
$O(log(2n))$, since the fraction where it exceeds $t>=0$ is at most
$min(1,abs(X) exp(-t))$. This proves the disk estimate.

If $"dist"(z,X)>=epsilon$ with $0<epsilon<=1$, use (8) to bound
$g<=C n/epsilon$ within distance $epsilon/(2n)$ of $z$. Indeed
at least one of the vertical or horizontal distances from $X$
remains bounded below by a constant times $epsilon$. This part of
the integral in (7) costs $O(1)$. On the remaining concentric
dyadic annuli up to radius eighteen the disk estimate applies,
giving
$
   abs(L(z)-J(z)) <= C log(2n) log(2n/epsilon)
              <= C' (n+log^2(2/epsilon)). quad (9)
$

In any interval of radii $[r,2r]$, $0<r<=1$, about any center
$z_0$, we can choose a circle staying at distance at least
$c r/n^2$ from all of $X$ and avoiding all gradient zeros.
For each member $a$ of $X$ remove a radius interval of length
$2c r/n^2$ about $abs(a-z_0)$, then remove finitely many zero
radii. Thus (9) costs at most $C(n+log^2(2/r))$ on this entire
circle when it lies inside the outer disk. The same conclusion with
cost $C n$ holds on a suitably chosen circle about zero of radius
between three and four, using the same deletion argument.

#pagebreak()
= Normalizing by the exterior moments

On $2<=abs(z)<=9$ we have $abs(G(z))<=exp(C n) mu$. To see this,
expand $U$ at infinity into terms
$
    m_j r^(-j-1) P_(j)(cos theta), quad
      m_j=sum_l lambda_l t_l^j, quad r=abs(z).
$
For convergence of a uniform bound here, refine (5) directly.
The reciprocal generating denominator has coefficient of order
$j$ bounded by $binom(n+j,j)<=(3/2)^j 3^(n+1)$ by summing at
$2/3$. Thus $abs(m_j)<=exp(C n) (3/2)^j mu$.
This bounds $U$ for $r>=7/4$, and the interior derivative bound
in three dimensions gives the claim. The same estimates hold at
all larger radii too.

On any sphere of radius three to four the maximum of $abs(G)$
is at least $exp(-C n) mu$. The radial derivative has Legendre
coefficient $-(j+1) m_j r^(-j-2)$, so use the index $j<=n$
attaining $mu$ and orthogonality with the Legendre norm
$1/sqrt(2j+1)$ for uniform probability on $[-1,1]$.
The sphere maximum equals the meridian circle maximum.

By the choice of the outer radius and the upper bound for $G$,
$Re J<=log mu+C n$ on the disk. Indeed $Re L=log abs(W)$ on
the boundary and the real part of the Cauchy integral approaches
these values up to its Cauchy–Pompeiu error. On approaching the
boundary this error can be bounded by $C n$ as follows.
Choose the outer radius also at distance $c/n^2$ from all radii
of $X$. This is possible by the same deletions and averaging the
logarithms over the remaining set of positive length. Formula (9)
now applies in an inner collar, where continuity of $L$ and the
maximum principle give the desired bound on the disk.


#pagebreak()
= Proof of the dual estimate

Choose a circle of radius between three and four as on page eight.
At the point where $abs(G)$ attains its maximum on that circle,
$Re L>=log mu-C n$. Indeed each factor $abs(z-t_j)$ is at least
two, and $(1+abs(v))/abs(z-v)>=1/4$. Thus (9) gives
$Re J>=log mu-C' n$ at the same point. By Harnack on the positive
harmonic difference from the upper bound on page nine,
$
       abs(Re J(z)-log mu)<= C n, quad abs(z)<=6 .
$
Apply (9) on a selected circle of radius between $s r_0/2$ and
$s r_0$ as in (6). There $abs(z)<=d/2$, so
$
   frac(1+abs(v),abs(z-v)) <=4 max(1,1/abs(v)).
$
Also $abs(z-t_j)<=2$. Combining the lower bound on $Re J$ with
(6), (9) and $Re L=log abs(W)$ yields
$
   log mu &<= Re L(z)+C (n+log^2(2/d)) \
          &<= log abs(lambda_0)+C' (n+log^2(2/d))
                         +sum_v lp(1/abs(v)).
$
This is (4).

== An upper bound away from the nodes

On a selected circle of radius between $r$ and $2r$, $0<r<=1$,
contained in $abs(z)<=6$, the upper bound on $Re J$ gives
$
   abs(G(z))<=mu exp(C(n+log^2(2/r)))
                 product_(j=0)^n max(1,1/abs(z-t_j)). quad (10)
$
Here $abs(z-v)/(1+abs(v))<=6$. This estimate on a circle suffices
for the additional cluster of the line inequality. It is essential
to keep the individual distances to the nodes in (10).

#pagebreak()
= A vanishing jet near the cluster

Suppose the cluster is present. Write $z_w$ for the meridian point
of $w$ with positive transverse coordinate. Put
$
 d_0=min(1,norm(w)), quad d_I=min(1,min_(j>=1) norm(w-t_j e)), \
 L_0=log(2/d_0), quad L_I=log(2/d_I).
$
Here $d_0$ is a distance to the node zero, separate from the
profile distances $d_i$ on page two. Both distances are at least
$eta$. Since $t_j>=alpha$ for $j>=1$, at least one is at least
$alpha/2$. In particular
$
                     L_0 L_I <= C log(2/eta). quad (11)
$

Take $r=eta/16$. If $abs(z_w)<=4$, apply (10) on a selected circle
centered at $z_w$ of radius between $r$ and $2r$. Its distances
to the nodes are at least half the respective distances at $z_w$.
If $abs(z_w)>4$, use the exterior estimate on page nine.
In either case we obtain
$
   sup_(B(w,r)) norm(nabla U) <=
     mu exp(C (n L_I + log^2(2/eta))). quad (12)
$
Indeed revolve the open meridian disk about the axis, allowing
reflected points. The resulting open set contains $B(w,r)$,
since projection onto the closed upper meridian half-plane is
distance nonincreasing relative to $w$. Its boundary comes from
the circle, and it contains no poles even on its closure. The
maximum principle applies componentwise, or to the squared norm.

If $G$ vanishes to order at least $k$ at $z_w$, so does the full
gradient at $w$, since $w$ is off the axis and the rotation back to
three coordinates is smooth locally. For $h_c<=eta/64$ the harmonic
expansion of each component in (12) gives
$
  sup_(B(w,h_c)) norm(nabla U)
    <=mu exp(C(n L_I+log^2(2/eta))) (C' h_c/eta)^k . quad (13)
$
For instance sum the bounds $(2j+1)(h_c/r)^j$ for $j>=k$ from
spherical harmonic projection, absorbing the linear factor
in the constant to the power $k>=1$.

#pagebreak()
= Choosing the interpolation weights

Fix the $n$ interpolation nodes on page two, with $n>=C D$ for
a sufficiently large constant. Combine equal pairs $(a_i,b_i)$.
When the cluster is present put
$
                  k=floor(n/(16 L_0)).
$
In this case $n/(32 L_0)<=k<=n/8$, since $n$ is large compared
to $log^2(2/eta)$ and $L_0>=log 2$. Omit from the list of profiles
the pair coinciding with $z_w$ if any. Without the cluster put
$k=0$ and drop all conditions involving $z_w$. Let $M'$ be the
remaining number of distinct pairs and set $m=n-2M'-2k>=n/2$.

Choose a nonzero real vector $lambda$ satisfying the following
$n$ homogeneous real linear constraints. Each complex condition
counts twice.
$
  G(a_i+"i" b_i) &= 0 quad #text("at each remaining profile"), \
  partial_a^j G(z_w) &=0 quad (0<=j<k), \
  sum_(l=0)^n lambda_l t_l^j &=0 quad (0<=j<m).
$
The second line forces order at least $k$ because the first nonzero
term at an off-axis zero has the form $c(z-z_w)^j$ for its order $j$.
Reflection gives the same orders below the axis. Thus the prescribed
negative indices sum to at least $2M'+2k=n-m$. By (3) this is the
entire budget. Every node is active, $ell=m$ and precisely the listed
zeros and reflections occur with the stated multiplicities.
This also justifies all hypotheses in (4) and (10).

The first two lines annihilate every individual profile, including
any omitted pair coinciding with $z_w$. Indeed $U_a$ and $U_b$
at $(a_i,b_i)$ test respectively the linear numerator $t-a_i$
and the constant $-b_i$. In (4), $d>=eta_0$ and the contribution
of the cluster pair to the logarithmic sum is at most $2k L_0$.
The remaining terms are bounded by the definition of $D$. Hence
$
                          mu<=abs(lambda_0) exp(C n). quad (14)
$


#pagebreak()
= The analytic remainder and the cluster

Write $h(t)=sum_j c_j t^j$ and recall $abs(c_j)<=A R_0^(-j)$.
By (14), the exterior recurrence on page nine and $m>=n/2$,
$
  abs(sum_l lambda_l h(t_l))
    <= A abs(lambda_0) exp(C n) sum_(j>=m) (3/(2R_0))^j
    <= delta abs(lambda_0)/4
$
for a sufficiently large fixed $R_0$, since $lp(A/delta)<=n$.

For a site $p$ of the cluster,
$sum_l lambda_l E_(p)(t_l e) = u dot nabla U(p)$.
Thus (13) and (14) bound the absolute contribution of the entire
cluster by
$
      A abs(lambda_0) exp(C_1 n L_I) (C_2 h_c/eta)^k .
$
Choose $h_c=(c eta)^C$ with $C$ sufficiently large and $c$
sufficiently small. By (11) this ensures
$
  log(eta/(C_2 h_c)) >= 32 (C_1+10) L_0 L_I .
$
The lower bound on $k$ now makes the cluster contribution at most
$delta abs(lambda_0)/4$. Both choices are uniform in $n$ and all
site, node and charge data. It follows that
$
       abs(sum_(j=1)^n lambda_j f(t_j)) >= delta abs(lambda_0)/2 .
$
This proves the assertion about zeros.

If the $n$ nodes are separated by $beta/n$, include $t_0=0$ and
decrease $beta$ to at most $alpha$. Every Lagrange basis polynomial
has coefficient sum in absolute value at most $exp(C n)$. Indeed
the numerator costs at most $2^n$ and the denominator at the
$j$th point in increasing order, starting at zero, costs at least
$(beta/n)^n j! (n-j)!>=exp(-C n)$. Testing each such polynomial
against the moments through degree $n$ gives
$abs(lambda_j)<=exp(C n) mu$. By (14) this proves (2).

#pagebreak()
= Observation points for the area bound

Return to the hypotheses of (1) and denote the quantity in parentheses
there by $D$. Take four vertices of a fixed regular tetrahedron
centered at zero with circumradius three. Around each take a ball
of a fixed small radius $rho$. All possible choices of one point
in each ball still give a tetrahedron of volume bounded below.

On a ray from $x$ let the line variable be the distance divided by
eight. The target balls are reached only in $[alpha,1]$ for a fixed
$alpha>0$. The same holds on rays from any target ball to $B_1$.
The harmonic function $h$ restricts to a holomorphic function of
this line variable bounded by $C A$ on $abs(t)<R_0$ when $R$ is
large enough. Indeed expand at the ray origin on the sphere of
radius $32 R_0$. Spherical harmonic projection bounds the degree
$j$ term there by $(2j+1) A$, gaining $4^(-j)$ on the stated disk.
For instance take $R>32 R_0+5$.

The sites give exactly the required profiles on every ray line
missing their centers. After translation and division of the coordinates by eight, each
cluster charge is divided by $64$. All distances at the starting
point are divided by eight. These constant factors can be
absorbed by reducing $c$ and increasing $C,R$ in (1) once the
fixed line parameters are chosen. Almost all directions avoid all
sites and the cluster center.

We claim that in each target ball the set with
$
                    abs(f)>=delta exp(-C' D) quad (15)
$
occupies at least half the volume. Otherwise remove a fixed small
ball about $w$ of volume at most one quarter of a target ball.
The remaining set where (15) fails has a ray from $x$ meeting it
in a fixed positive length of line parameters, by polar coordinates.
The ray can avoid the exceptional directions. In this set choose
$n=ceil(C_0 D)$ nodes separated by $beta/n$ for fixed small
$beta>0$, by successive interval deletion. Use this $beta$ in the
line estimates, then fix $C_0$ large and finally $C'$ large. Formula
(2) contradicts the choice of nodes. This proves the claim.

#pagebreak()
= Area by radial projections

In each target ball choose a point $a$ satisfying (15) and
$
   sum_i lp(1/norm(a-p_i))<=C M, quad
   min_i norm(a-p_i)>=c/(M+1), quad norm(a-w)>=c .
$
Ignore the minimum when $M=0$. The logarithmic bound fails on
at most one eighth of the volume for sufficiently large $C$, by
integrability of $lp(1/norm(y))$ and averaging. The two distance
conditions fail on at most one eighth of the volume together for
small enough $c$, by summing volumes. In particular $f$ is defined
at the chosen point.

On almost every ray from $a$, the number of zeros in the part of
$B_1$ under consideration is at most $C D$. Indeed apply the zero
assertion on page two to any finite selection of them, with cluster clearance
$(c_0 eta)/8$ in both applications of the line result, where
$c_0<=1$ is a fixed positive constant smaller than $c$ above and
the radius deleted on page fourteen. Reduce the allowed cluster
radius in (1) accordingly. The new $eta_0$ is at least a fixed multiple of
$min(eta,1/(M+1))$. The term $log^2(2(M+1))$ is bounded by
$C(1+M)$, and (15) controls the ratio of amplitudes. The distinction
between the two clearance parameters on page two lets us keep
the cluster radius independent of the number of individual profiles.

The analytic zero set off the poles is covered by countably many
smooth surface charts, by taking derivatives at the first nonzero
Taylor order. This uses connectedness after removing finitely many
points and the positive value of $abs(f)$ at $x$. Partition it into
measurable pieces of these charts. At a point $y$ with chart normal
$nu$ of length one the area factor of radial projection from $a$
onto the unit sphere is
$
                  frac(abs(nu dot (y-a)),norm(y-a)^3).
$
Among the four choices of $a$ the sum of these factors is bounded
below by a fixed positive constant, by the uniform nondegeneracy
of the tetrahedra. The #link("https://lwmath.github.io/files/Simon_GMT.pdf#page=71")[area formula]
and the ray bound give (1).


#pagebreak()
= Application to disjoint balls at equilibria

Use the notation of #residue for $N>=2$ distinct sites and
nonzero signed charges. At a root $x$ off the sites write
$
   d_i=norm(x-p_i), quad d=min_i d_i, quad
   B=sum_i abs(q_i)/d_i, quad A=sum_i q_i/d_i^3, \
   L=sqrt(B/abs(A)), quad sigma=d/L .
$
Require $A!=0$ at the roots under consideration. Take a finite
selection of pairwise disjoint open balls of radii $0<r_x<=d(x)/2$
at these roots. For $0<eta<=1$ put $J=log(2/eta)$. Then
$
    sum_(sigma(x)>=eta) (r_x/L(x))^2
         <= C N (J^2 log(2N)+J^3). quad (16)
$
This holds for the entire selection at once, irrespective of the
smallest radius. In particular it costs $O_(eta)(N log(2N))$ for
a fixed lower bound on $sigma$.

Use grouping by $s<=L<2s$ from pages twelve to fifteen of the
companion note. It gives at most $C N J$ occupied groups with
the stated lower bound on $sigma$. Work in the coordinates of one
group, with $s=1$ and net point zero. All its centers are in $B_4$,
the balls in $B_5$, and $eta<=d<=2$ at the centers. Keep the sites
of $B_H$, where $H$ is a sufficiently large absolute constant.
From them exclude a maximum size cluster in a closed ball of
radius $h=(c eta)^C$ centered at one of these sites $w$. Let $M_g$
be the number left in the group.

The counting estimate (13) in the companion note applies with these
constants as well. Telescoping now has lag $ceil(log_(2)(8H/h))<=C' J$,
so
$
                   sum_g M_g <= C N J log(2N).
$
We prove a cost bound $C(M_g+J)J$ in each group, giving (16).

#pagebreak()
= A field component with sufficient amplitude

Normalize $B(x)=1$ at any center $x$ in the group by a common
positive charge rescaling. The field component from the sites
outside $B_H$ is harmonic and bounded by a constant on $B_(8R)$
for $H$ sufficiently large compared to $R$ in (1). Indeed each
distance there is at least half the distance from that site to $x$
and at least one. The cluster has absolute charge sum at most
$H+4$. Choose $H$ also large enough and $h$ small enough to apply
the projected moment estimate (6) of #residue at $x$, with
$tau=1/4$ and $M=M_g$. This is possible since $L<2$, $d>=eta$
and $sigma>=eta$. Thus at some point $x'$ in $B(x,d/4)$ a coordinate
component of the physical field has absolute value at least
$
                   delta=exp(-C(M_g+J) J).
$
All distances there to sites are at least $3 eta/4$.

Apply (1) to that component with space rescaled by eight and
clearance $eta/16$. Every selected ball is at distance at least
$eta/2$ from $w$ in the original group coordinates. The cluster
hypothesis holds by choosing $h$ strictly smaller than eight times
the radius allowed by (1). The sum of the logarithmic
losses is at most $C M_g J$. Hence the total nodal area of this
component inside the selected balls is at most $C(M_g+J)J$.
By #link("https://sites.math.washington.edu/~blwilson/Nodal/LogunovYauconjecture.pdf#page=3")[Logunov, Theorem 1.2],
each ball contributes at least $c r_x^2$ since its center is a
zero and the component is harmonic and nontrivial on the ball. Disjointness
and $L>=1$ give the required estimate.

At $eta=1/N$ the order in (16) matches the general bound of the
companion note. The improvement for larger $eta$ comes from
controlling the nodal area of the full field directly, with variable
cluster radius. The examples of #link("maxwell-entropy.typ")[Sharpness
of the local site count] show why the retained counts can still be
expensive. Neither result counts roots without a size weight.
