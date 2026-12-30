#set document(title: "An angular jet estimate for one probe on a conic")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.73in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let cp = link("maxwell-complex-planes.typ")[complex plane argument]
#let jp = link("maxwell-jet-product.typ")[jet product theorem]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair theorem]
#let op = link("maxwell-one-probe.typ")[one-probe estimate]
#let ii = math.upright("i")
#let dd = math.upright("d")
#let card = math.op("card")
#let grad = math.nabla
#let dist = math.op("dist")
#let tr = math.op("tr")

= One probe on a conic

Put a variable charge at zero, the probe. In a plane
through zero take $n>=1$ fixed sites $p_i$. Use orthonormal
coordinates and identify this plane with $RR^2$. Assume
$L>=log(n+2)$ and
$
 norm(p_i)<=2, quad
 min_(0<=i<j<=n) norm(p_i-p_j)>=e^(-L), quad p_0=0 .
$
Suppose all $n+1$ points are on one conic. Precisely, set
$ell_i=(-2p_i,1)$ for $0<=i<=n$. Require a real symmetric
three by three matrix $S$ with
$
 norm(S)<=1, quad sigma_min (S)>=e^(-L), quad
              ell_i^top S ell_i=0 quad (0<=i<=n).            quad (1)
$
This includes circles. We impose no four-site condition.

Take real strengths $abs(q_i)<=1$, $1<=i<=n$, with
$max_i abs(q_i)>=e^(-L)$. Write $x=(B,z)$ with $B in RR^2$ and $z in RR$.
Independently of the probe charge, consider the angular equations defined by
$
 h(x)=x times sum_(i=1)^n q_i
               frac(x-(p_i,0),norm(x-(p_i,0))^3).
$
We give a uniform transverse test for $h$ at every real
center with
$
 norm(x)<=e^L, quad min_(1<=i<=n) norm(x-(p_i,0))>=e^(-L).
                                                               quad (2)
$
The probe itself is allowed as a center.

#pagebreak()
= Two estimates

Use local holomorphic germs at a center $x$ satisfying
(2). For a list $f$, a frame $E$ with two orthonormal
columns and an order $j$, form the matrix of ordinary
coefficients through degree $j$ in two variables $w$ of
$
                  w^alpha f_l (x+E w), quad abs(alpha)<=j .    quad (3)
$
Put $N_j=binom(j+2,2)$. Unspecified constants $C$ are
absolute and can increase. We call a lower bound *visible*
if it is at least $exp(-(n+2)^C L)$.

*Jet theorem.* There are integers $K',q'<=(n+2)^C$,
$q'>=K'(K'+6)$, depending only on $n$, such that (3) for
$h$ at order $q'$ has a visible minor of size $N_(q')-K'$
in some real frame. This holds even with arbitrary choices
of the local square roots at the fixed sites.

*Cover theorem.* Put $D=(n+2)^C$ for a sufficiently large
absolute $C$. For $T>=0$ let $epsilon=exp(-T/D)$. The
points (2) with $norm(h(x))<=exp(-T)$ can be covered by
$
                  exp(D L) (1+T)^C epsilon^(-1)              quad (4)
$
balls of radius $epsilon$. In particular under any
$U$-Lipschitz map to a plane the image has outer area
at most $U^2 exp(2D L-T/(2D))$ after increasing $C$.
This applies to every orthogonal projection. Use the
physical positive roots here.

Both results are on paper. The estimates concern the
angular equations before imposing the remaining scalar
equation for the varying strength. They do not count the
equilibria at any prescribed value of that strength.

#pagebreak()
= Independent variables for the squared distances

Write
$
 y=(B,c), quad c=B dot B+z^2, quad
 L_i (y)=ell_i dot y+norm(p_i)^2, \
 W(y)=sum_(i=1)^n q_i L_i (y)^(-1/2), quad
 A=grad_B W=sum_(i=1)^n q_i p_i L_i^(-3/2).
$
In $W$ we take three independent complex variables, with
bilinear dots and Hermitian norms. At $y_0=y(x)$ in (2),
on a ball of radius $exp(-C_0 L)$ for $C_0$ large enough,
the $L_i$ stay within half their initial moduli. Fix any
local branches. All $L_i$, their reciprocals, $W,A$ and
their fixed order derivatives are bounded by $exp(C L)$
there with $C$ depending only on the order. Taylor
coefficients of order $j$ at the center have modulus
at most $exp(C(j+1)L)$ by Cauchy. We have
$
 h(x)=(z A_2,-z A_1,B_2 A_1-B_1 A_2), quad A=A(y(x)).
$
Most importantly
$
      tr(S grad^2 W)=0, quad tr(S grad^2 A_j)=0, quad S_(33)=0 .
                                                               quad (5)
$
The first two follow by differentiating functions of
affine forms in (1), the last by the probe relation.

We prove the jet test for $A$ in $y$ first. A surface on
which both entries are tiny would have a nearly null
normal for (5). For a simple scalar root this uses the
last equality in (5). On each resulting nearly straight
line the two sums would nearly cancel in a group of
labels. The directions of all such lines are restricted
by rational functions on a conic.

#pagebreak()
= Geometry and scales

Let $J="diag"(1,1,-1)$. Negate $S$ if necessary and
write $S=R^top J R$ where $R$ is real, $norm(R)<=1$,
$norm(R^(-1))<=e^(L/2)$. This is possible by (1) since
$ell_0$ is null. Parametrize the null conic using
$
        U(a)=(a_1^2-a_2^2,2a_1 a_2,a_1^2+a_2^2).
$
For unit $a$ in $CC^2$, $norm(U(a))$ is between two
positive absolute constants. The identity
$
              U(a)^top J U(b)=-2 det(a,b)^2                 quad (6)
$
holds over $CC$. Every nonzero null vector is a multiple
of some $U(a)$ by factoring a symmetric rank-one two by
two matrix, using the sums and differences of the first
and last entries and the middle entry. For real null
vectors one may take real $a$.

Write $R ell_i=gamma_i U(a_i)$ with $a_i$ real unit,
$exp(-C L)<=abs(gamma_i)<=C$. Projective separations
$abs(det(a_i,a_j))$ are at least $exp(-C L)$ for $i!=j$.
Indeed the wedge of $ell_i,ell_j$ has norm at least
$2 norm(p_i-p_j)$, and $R$ loses at most $e^L$ in
this lower bound. The wedge of $U(a_i),U(a_j)$ is at
most $C abs(det(a_i,a_j))$ by choosing the closer sign.
Any three $ell_i$ have determinant of modulus at least
$exp(-C L)$ since the determinant of three $U$ columns
is up to sign four times the three pair determinants
multiplied together. In particular any two nonprobe
$p_i,p_j$ are quantitatively independent by using $ell_0$.

Use a sufficiently large absolute integer $C_1$ and set
$
             M=C_1 (n+2), quad eta_j=exp(-M^j L).
$

#pagebreak()
= The scalar cylinder

At $y_0$ choose a real unit vector $e$ such that the
slopes $b_i=frac(ell_i dot e,L_i (y_0))$ have mutual gaps at
least $exp(-C L)$. Indeed the real vectors $ell_i/L_i$
have this much separation by the wedge bounds. Avoid
small equatorial bands on the unit sphere, shrinking the
gaps by a further factor of order $(n+2)^(-2)$.

Along this line the coefficients of $A$ divided by
$binom(-3/2,k)$ are
$
                  sum_i q_i p_i L_i (y_0)^(-3/2) b_i^k .
$
One vector coefficient before taking moments has norm
at least $exp(-C L)$ by the marked strength. The inverse
Vandermonde matrix for $0<=k<n$ has entries bounded by
$exp(C n L)$ by polynomial interpolation. Thus one
coordinate $a$ of $A$ has a coefficient of modulus
at least $eta_2$ before order $n$.

Use orthonormal centered coordinates $(t,u)$ with $t$
in direction $e$. The initial cylinder construction on
page nine of the #cp applies verbatim with $m=n$ and
this scalar $a$. In particular, for some
$eta_5<=r<=eta_3$ we have
$
 abs(a(t,u))>=eta_8
   quad (r/8<=abs(t)<=2r, quad norm(u)<=eta_10).             quad (7)
$
In each such fiber there are $k<2n$ roots in $abs(t)<r$
with multiplicity. The construction uses a radius where
one of the terms through degree $2n-1$ dominates on
the annulus, then the first derivative bound to move
$u$. Only the initial coefficient and Cauchy bounds are
needed. The case $k=0$ immediately gives a visible
constant term by the minimum principle.

#pagebreak()
= A small graph

For $k>=1$ we claim there exists a fiber with
$
 norm(u_*)<=eta_12, quad
 min_(abs(t)<=r) norm(A(t,u_*))>=eta_40.                     quad (8)
$
Suppose this fails. We specify the steps used from
pages ten through thirteen of the #cp.

Truncate $A$ at total order $M^50$, with error below
$eta_48$ also in first derivatives on the cylinder.
Call the truncation $tilde(A)$ and its chosen entry
$tilde(a)$. Equation (5) for each entry still holds,
as its operator is homogeneous with constant coefficients.
The annulus lower bound persists up to a factor of two.

On a complex ball of radius $eta_14$ in $norm(u)<eta_12$
all $k$ inside roots of $tilde(a)$ are holomorphic,
allowing identical repetitions. Indeed avoid the leading
coefficient and discriminant of the squarefree part in
$t$, using the polynomial degree $O(M^100)$ as on page
ten there. The factor after removing these roots has
modulus between $eta_9$ and $eta_9^(-1)$ for $abs(t)<=r$
by (7) and the maximum principle. Failure of (8) gives
a root on each fiber with $norm(tilde(A))<=eta_37$ by
the product bound and the derivative estimate.

On the concentric quarter ball one fixed root
$t=lambda(u)$ has
$
                    norm(tilde(A)(lambda(u),u))<=eta_35.     quad (9)
$
Indeed average the sum of the logarithms of the norms on
the branches after common normalization to at most one.
Use the half ball for the average and the submean bound
on balls of three quarters the radius about each point
of the quarter ball, for the branch with least average.
This loses a fixed volume factor and at most $k$.

#pagebreak()
= A characteristic normal

Write $N=(1,-grad lambda)$ in these coordinates and
$alpha=N^top S N$, rotating $S$ accordingly. Derivatives
of the roots through order two are bounded by
$eta_16^(-1)$ in the quarter ball. We claim
$
             abs(alpha)<=eta_23
$
in the concentric ball of radius $eta_17/2$.

First suppose another root is within $eta_26$ of $lambda$
at the center. The group selection on page twelve of the
#cp gives a group of $b>=2$ entries including $lambda$.
Throughout the ball of radius $eta_17$ their distances
to $lambda$ are at most $delta$, all outside distances
at least $r_1$, with $0<delta<=eta_24 r_1$, $r_1<=1$.
It uses Harnack on the logarithmic gaps between the
distinct holomorphic roots.

In $s=t-lambda(u)$ factor
$
        tilde(a)=D(s,u)(s^b+sum_(j=1)^b E_j (u) s^(b-j)).
$
On the half ball derivatives in $u$ of order $l<=2$
of $E_j$ are bounded by $eta_19^(-1) delta^j$ and those
of $[s^a]D$, $0<=a<=k$, by
$abs(D(0,u)) eta_19^(-1) r_1^(-a-l)$, by the product
bounds on page thirteen there. In the operator from (5)
the coefficient of $partial_s^2$ is $alpha$. All other
coefficients cost at most $C eta_16^(-2)$ by the chain
rule. In degree $b-2$ the main term is
$b(b-1) alpha D(0,u)$. Every error with $p$ derivatives
in $s$ uses $a=j-2+p$, $j>=1$ and at most $2-p$ derivatives
in $u$. Its loss in powers of $r_1$ is at most $j$.
Thus the total error is bounded by
$abs(D(0,u)) eta_20^(-1) delta/r_1$, proving the claim.

#pagebreak()
= A separated scalar root

In the other case all other roots are farther than $eta_26$
at the center. As on page fourteen of the #cp they stay
at distance at least $eta_27$ on the ball of radius
$eta_17$. Thus $abs(partial_t tilde(a))>=eta_29$
on the graph there by the product formula. In the original
$y$ coordinates write $D A$ for the two by three Jacobian
and use $N$ in that frame. By (9) and Cauchy on the
tangential derivatives,
$
       D A=b N^top+O(eta_33), quad b=partial_t A,
                 quad norm(b)>=eta_30.                       quad (10)
$
Here $A$ is the original germ, and all estimates hold
on the half ball.

Write $N_B$ for the first two entries. If
$norm(N_B)<=eta_24$ the claim follows from $S_(33)=0$
and the bound on $N$. Otherwise choose $j<=2$ with
$abs(N_j)>=eta_24/2$ and put $mu=b_j/N_j$.
Symmetry of the first two columns in (10) gives
$b=mu N_B+O(eta_33/eta_24)$, so $abs(mu)>=eta_31$.
The full symmetric Hessian therefore satisfies
$
      grad^2 W=mu N N^top+beta e_3 e_3^top+O(eta_32)
$
for some scalar $beta$. The trace against $S$ and (5)
give $abs(mu alpha)<=C eta_32$, proving the claim.

The second term in the Hessian can be arbitrary here.
Its disappearance from the trace is the reason for
requiring the probe on the same conic.

#pagebreak()
= A short line at every point

Let $u_0$ vary over the concentric ball of radius $eta_17/8$.
Write $y_*$ for the corresponding graph point. On the
ball of radius $eta_17/4$, $norm(grad alpha)<=eta_23^(1/2)$
by Cauchy. Put $V=S N$ and solve in complex time
$
              u'=V_u (u), quad u(0)=u_0 ,
$
where the subscript selects the last two coordinates in
the $(t,u)$ frame. The bounds $C eta_16^(-1)$ for $V$
and its derivative give existence in the indicated ball
for times of modulus at most $eta_18$ by contraction.
Along the path
$
 frac(dd,dd s) lambda(u(s))=V_t-alpha, quad
 frac(dd,dd s) V(u(s))=S (0,frac(1,2) grad alpha).
$
Indeed $grad alpha=-2 (grad^2 lambda) V_u$.
Here $dd$ denotes the ordinary differential.

Consequently with
$
 nu=frac(N(u_0),norm(N(u_0))), quad v=S nu
$
in the original frame, the line $y_*+tau v$ stays within
$C eta_23^(1/2)$ of the graph for $abs(tau)<=eta_18$.
Use time $s=tau/norm(N(u_0))$ and integrate the displayed
identities. By (9) the norm of $A$ on this line disk is
at most $eta_23^(1/3)$. Hence, writing $l_i=L_i (y_*)$,
$b_i=frac(ell_i dot v,l_i)$, we have
$
 norm(sum_i q_i p_i l_i^(-3/2) b_i^k)<=eta_22
                          quad (0<=k<n).                     quad (11)
$
This follows by Cauchy after division by $binom(-3/2,k)$.
We have $norm(nu)=1$, $abs(nu^top S nu)<=eta_23$
and $e^(-L)<=norm(v)<=1$.

#pagebreak()
= A group with nearly equal slopes

Fix a marked label $m$ with $abs(q_m)>=e^(-L)$.
Choose a circle centered at $b_m$ of radius between
$eta_20$ and $2 eta_20$ with distance at least
$eta_20/(4(n+1))$ from every slope. Let $I$ consist of
all labels inside. Then
$
              norm(sum_(i in I) q_i p_i l_i^(-3/2))<=eta_21.
                                                               quad (12)
$
Indeed the rational function with partial fractions
$frac(q_i p_i l_i^(-3/2),w-b_i)$ has the moments in (11)
at infinity. Its numerator after clearing
$product_i (w-b_i)$ is the polynomial part of this
product times the first $n$ terms of its expansion at infinity. On the circle the
numerator has norm at most $exp(C n L) eta_22$ and the
denominator has modulus at least
$(eta_20/(4(n+1)))^n$. Integrate and use the residue
formula. Repeated slopes cause no difficulty.

By the mark and pair independence, (12) requires at
least three labels. For $i in I$ we have
$
        abs(ell_i dot v-b_m l_i)<=exp(C L) eta_20 .
$
Use any three such $ell_i$ and $norm(v)>=e^(-L)$ to get
$abs(b_m)>=exp(-C L)$. Let $y_I$ be the solution of
$L_i (y_I)=0$ for the first three labels of $I$ in
index order. Its norm is at most $exp(C L)$. The same
three rows give
$
            norm(y_*-y_I-v/b_m)<=exp(C L) eta_20 .          quad (13)
$
Proportionality along a ruling really occurs. For a
circle through zero with center $b$, all the forms
$L_i$ vanish at $(b,0)$. On the line from there in a
generic null direction $S nu$ all the forms are nonzero
multiples of the line parameter, by (6) and avoidance
of finitely many directions. We must control the
direction itself.

#pagebreak()
= Directions on the conic

There is a unit $a in CC^2$ and a scalar $gamma$ with
$exp(-C L)<=abs(gamma)<=C$ such that
$
           norm(R nu-gamma U(a))<=eta_22 .
$
For example, one coordinate of $R nu$ has modulus at
least $e^(-L/2)/2$. Correct its square by the signed
defect of the null equation, of modulus at most $eta_23$,
and take the root close to the original coordinate.
Then use the parametrization on page four.

Put $d_i (a)=det(a_i,a)$. By (6), for every $i in I$,
$
         abs(l_i+frac(2 gamma_i gamma d_i (a)^2,b_m))
                                 <=exp(C L) eta_20 .          quad (14)
$
In particular $abs(d_i (a))>=exp(-C L)$ there.
Fix either square root in $k_i=(-2 gamma_i)^(-3/2)$.
For some signs $sigma_i$ on $I$, (12) now gives
$
           norm(sum_(i in I)
             frac(sigma_i q_i p_i k_i,d_i (a)^3))<=eta_20^(1/2).
                                                               quad (15)
$
Indeed divide out a common choice of
$(gamma/b_m)^(-3/2)$ in the approximations from (14).
Each root may take either sign. The error of replacing
the arguments is at most $exp(C L) eta_20$, by local
differentiation on disks small compared with their moduli.

Choose one coordinate $j$ with
$abs((p_m)_j)>=e^(-L)/2$. For any possible $I$ and signs
form the homogeneous polynomial
$
 P(a)=sum_(i in I) sigma_i q_i (p_i)_j k_i
                  product_(l in I, l!=i) d_l (a)^3 .
$
It has degree $d=3(card(I)-1)$, and (15) gives
$abs(P(a))<=eta_20^(1/2)$ since $abs(d_l (a))<=1$.

#pagebreak()
= Why the lines cannot fill a graph

Evaluation at $a_m$ leaves just the marked term. Hence
$
                       abs(P(a_m))>=exp(-C n L).
$
Factor $P$ into $d$ linear forms $det(a'_j,a)$ with unit
$a'_j$, times a constant. The constant has modulus at
least $exp(-C n L)$ by this evaluation. Thus some
$abs(det(a'_j,a))<=eta_19$ at the point in (15), since
$d<=3n$ and $C_1$ is sufficiently large. A unit complex
multiple of $a'_j$ differs from $a$ by at most
$2 eta_19$, by orthogonal projection.

As $v=R^top J R nu$, (13) now puts $y_*$ within
$exp(C L) eta_19$ of one of the fixed complex lines
$
                   y_I+CC R^top J U(a'_j) .                  quad (16)
$
There are at most $3n dot 3^n$ such lines, allowing all
groups containing the mark and all sign choices. This
finite family depends on the data only, once the marked
label and coordinate are fixed. The exponential number
is harmless in the logarithmic precisions.

Project orthogonally in the cylinder coordinates to $u$.
The resulting lines or points and their tubes of the
same radius would cover the ball of radius $eta_17/8$
in $CC^2$. In a ball of radius $r$ a tube of radius
$s<r$ about a complex line has real four-volume at
most $C r^2 s^2$ by Fubini. The sum is too small since
$
          3n dot 3^n exp(C L) eta_19^2 << eta_17^2 .
$
This contradiction proves (8). In particular we needed
neither a bound on how many slopes can coincide nor
continuity of a choice of group as the graph point moves.

#pagebreak()
= A minor in the independent variables

Set
$
       D_0=M^49, quad K_0=binom(D_0+1,2), quad K=2K_0,
                         quad q=K(K+6).
$
In some real frame in $y$ the matrix (3) of $A$ at $y_0$
at order $q$ has a minor of size $N_q-K_0$ and modulus
at least $exp(-q^6 L)$. This is the construction of
pages seventeen through twenty of the #cp. We recall
why its inputs suffice here.

For $k>=1$ use $a$ and the other coordinate of $A$.
At every zero of $a$ over $u_*$ this second coordinate
has modulus at least $eta_40$ by (8). Its product over
the $k$ roots of $a$ inside (7), as a function of $u$,
is therefore at least $eta_44$ in modulus at $u_*$.
The product is holomorphic by the monic fiber polynomial
and belongs to the ideal of the two coordinates with
the multiplier bounds in (11) of that argument. These
facts use only the annular bounds and the division
formula there, with no assumption on the symbol.

The product restricted to some real direction in $u$
has a dominant term of degree at most $M^48$ on a
suitable circle by page nineteen there. Use that term
and the monic polynomial of degree $k$ in $t$ for the
triangular determinant of page twenty. This gives the
claimed minor with all rows of degrees $D_0$ through
$q$. For $k=0$ use $a$ directly as on page five here.

We next transfer the estimate through $c=B dot B+z^2$.
At $z=0$ its differential drops rank, so an argument
using an inverse coordinate change alone would be
insufficient.

#pagebreak()
= Choosing a plane before pulling back

For the rest of the proof write $P=(n+2)^C L$ for
changing bounds with absolute exponents, distinct from
the polynomial on page eleven. All orders used below
are polynomial in $n$. Sizes up to $exp(P)$ persist
throughout any fixed number of the following operations.

+ Form sums and products with polynomially many terms
  or factors, or take determinants of polynomial size.
+ Compose jets of polynomial orders at centered
  coordinates, with coefficients bounded by $exp(P)$.
+ Invert a square matrix of polynomial size with visible
  determinant by the adjugate.

We may take the plane on page thirteen to have a unit
real normal $d$ with
$
                abs(d dot (1,0,2B_1))>=1/2 ,
$
keeping the minor visible. Indeed prescribe a small
fixed cube of pairs of real columns near a frame whose
normal is parallel to $(1,0,2B_1)$. Interpolate the
witness minor on this cube and orthonormalize, as on
pages five and six of the #jp. The determinant is a
polynomial of degree at most $q N_q$ in the columns.
The frame change preserves visibility by Cauchy–Binet.

Use coordinates
$
  (u,w,t)=(x'_2-x_2,x'_3-x_3,d dot (y(x')-y_0))
$
near the original center $x$. They and their inverse
have coefficients of size at most $exp(P)$ through all
our orders. Indeed the last equation solves for the
first displacement with linear coefficient of modulus
at least one half. Its remaining quadratic coefficients
are bounded, and all linear coefficients cost at most
$exp(C L)$. Contraction on a small disk for that
displacement works on an input polydisk of radius
$exp(-C' L)$ for a large absolute $C'$, giving the
coefficient bound by Cauchy.

#pagebreak()
= Degree two without a root separation

On $t=0$ write $Y$ for the two centered coordinates in
the chosen plane of $y$. Complete the minor columns of
page thirteen to an invertible $N_q$ by $N_q$ matrix
by adding $K_0$ monomials for the missing rows. Its
inverse has entries of size at most $exp(P)$. Thus every
monomial through degree $q$ in $Y$ is, to that order,
a combination of the shifted entries of $A$ and those
$K_0$ monomials, with coefficients of this size.

Substitute $Y=Y(u,w)$ at $t=0$. Every monomial through
degree $q$ in $u,w$ can be written
$
                      P_1 (Y)+x'_3 P_2 (Y)
$
with polynomial degrees at most $q$ and coefficients
bounded by $exp(P)$. Indeed expand the centered powers.
The second spatial coordinate is affine in $Y$, as
are $B'$ and $c'$, and
$
                     (x'_3)^2=c'-B' dot B'.
$
This reduction has no denominators. In particular it
works when $x_3=0$.

Use the preceding inverse and truncate to order $q$.
Since $Y(0,0)=0$, the discarded remainders do not enter.
The resulting columns consist of shifted entries of
$A compose y$ in $u,w$ and at most $2K_0$ supplementary
columns, the substituted monomials with and without
the factor $x'_3$. They span all $N_q$ monomials with
coefficients of size at most $exp(P)$, also after expanding
the multipliers of $A compose y$.

By Cauchy–Binet applied to this right inverse some full
minor is visible. Expand along any $N_q-K$ of its
nonsupplementary columns. Since $K=2K_0$, this gives
a visible minor of the required size for the list
$A compose y$ in the coordinates of page fourteen.

#pagebreak()
= The missing test on the site plane

The second list is $(z,h_3)$. Start with an actual center
$(B,0)$ satisfying (2), allowing distances down to
$e^(-L)/2$. In the plane take the complex unit direction
$v=frac(1,sqrt(2)) (1,ii)$ and restrict $h_3$ to $B+t v$.
Write $s_i=norm(B-p_i)^2$, $l_i=q_i s_i^(-3/2)$ with
the chosen roots, and put
$
 b_i=frac(2(B-p_i) dot v,s_i), quad
 a_i=B_2 (p_i)_1-B_1 (p_i)_2, \
 f_i=v_2 (p_i)_1-v_1 (p_i)_2 .
$
The slopes have mutual gaps at least $exp(-C L)$.
Indeed they are $sqrt(2)$ divided by the conjugate
complex differences in the site plane. Also
$abs(f_i)=norm(p_i)/sqrt(2)$.

The coefficients $m_k$ of the restriction divided by
$binom(-1/2,k)$ satisfy
$
 sum_(k>=0) m_k w^(-k-1)
   =sum_i l_i (frac(a_i,w-b_i)
                  +frac(2(b_i a_i-f_i),(w-b_i)^2)).
$
This is the binomial expansion of
$sum_i l_i (a_i+t f_i)(1+b_i t)^(-3/2)$.
A coefficient through degree $2n-1$ has modulus at least
$exp(-C n L)$. Otherwise clear $product_i (w-b_i)^2$
as on page ten and integrate about the marked slope on
a circle of radius $exp(-C_2 L)$ separating it from the
others. Apply this also after multiplication by
$w-b_m$. Both $l_m a_m$ and $2 l_m (b_m a_m-f_m)$
would be smaller than $exp(-C_3 L)$ for arbitrarily
large fixed $C_3$, contradicting the mark and the
bound on $f_m$. Here $abs(binom(-1/2,k))>=2^(-k)$.

#pagebreak()
= Returning to the angular equations

In the frame $(v,e_3)$ write the two variables as $t,w$.
At the planar center use all columns needed to obtain
the monomials containing $w$ from $z=w$. On the remaining
rows we have the univariate restriction of $h_3$. Choose
a radius $r$ with $eta_5<=r<=eta_3$ where one term of
degree $j<2n$ dominates the sum of the other moduli by
a factor of at least two, as on page five. Its weighted
modulus is visible. Use shifts by $t^a$ for
$0<=a<=q-j$ on rows $t^j,...,t^q$. Conjugate this square
block by the diagonal with entries $r^a$. Each row is
diagonally dominant with off-diagonal sum at most half
the modulus of the diagonal coefficient. Thus all
eigenvalues have visible modulus, so the determinant is
visible. This gives defect $j<=K$, which we can increase
to $K$ by determinant expansion.

For $abs(z)<=exp(-P_0)$ with $P_0=(n+2)^(C_4) L$
sufficiently large, the corresponding planar center
has the allowed distances and the minor persists by
translation. Indeed all its first derivatives in the
center cost at most $exp(P)$ by Cauchy on the original
germs and determinant expansion. Otherwise use the
nonzero constant coefficient of the entry $z$ directly.

Apply the #jp with the two lists $A compose y$ and
$(z,h_3)$, multiplicity one, input order $q$ and defect
$K$. The coordinate and list bounds through the output
order hold by the same Cauchy estimates. One may take
$
        J_0=binom(4K^2,2), quad K'=binom(4J_0,2),
                           quad q'=10^6 (K'+2)^2 .
$
Every product is either a signed angular entry or
$h_3$ times an entry of $A compose y$. Expanding the
multipliers and using Cauchy–Binet transfers the visible
minor to (3) for $h$. This proves the jet theorem.

#pagebreak()
= From jets to slices

Fix a real center in (2). By the frame interpolation of
page fourteen the jet theorem works for three planes
with unit normals $d_1,d_2,d_3$ within $1/100$ of the
three coordinate axes respectively. Use a possibly
different frame and minor for each. The three linear
forms $x' mapsto d_i dot (x'-x)$ give coordinates with
both norms of the linear change bounded absolutely.

Apply the #tp separately to each frame, at this one
center, using an orthonormal completion and coordinates
translated to the center. Its order parameter $p$ can
be polynomial in $n$ and its log precision parameter
can be $P$, by the jet theorem and the holomorphic
bounds from (2). Use the pair without perturbation.
It follows that there is a cube of radius $rho=exp(-P)$
in the three linear coordinates with the following
property. For each $i$, on every real slice of the
cube at a fixed $d_i$ coordinate, the points with
$
                     norm(h)<=3 exp(-T)
$
lie within distance
$
               exp(P-T/(n+2)^C)                              quad (17)
$
of at most $(n+2)^C$ points, provided $T>=(n+2)^(C') L$
with $C'$ sufficiently large.

Indeed put the cube inside all three cylinders (3) of
that theorem. Its pair (2) has norm at most $exp(P)$
times $norm(h)$ there. Apply its inverse estimate (5)
in the two transverse coordinates, making the bound
strictly less than one. This excludes an empty complex
fiber at a tested point. Real parts of the resulting
complex roots suffice for the real points. No choice of
a continuous labeling of roots is involved.

#pagebreak()
= A grid in the three linear coordinates

Choose $rho$ uniformly small as above and shrink further
so the double cube is inside a complex chart on which
$h$ has norm at most $exp(P)$. The real region (2) is
covered by at most $exp(P)$ such cubes by ordinary
packing, using a maximal separated family of centers.
The orientations may differ. Use the physical germs.

For large $T$ as in (17), Taylor truncation of $h$ to
degree $O(1+T)$ has uniform error at most $exp(-T)$
on each cube, by Cauchy, after increasing $C'$.
The closed subset of that cube where the polynomial
list has norm at most $2 exp(-T)$ contains the desired
points in it and lies in the set tested on page eighteen.
It has at most $C(1+T)^C$ connected components by the
fixed dimensional real algebraic component bound.
Equivalently one can insert bounded real square root
variables for the six face inequalities and one for
the norm inequality, then use the Milnor bound on the
compact real zero set of the sum of the squared equations
and project back.

Use a grid of mesh $c epsilon$ in the three linear
coordinates with $c$ a small absolute constant. Take
$D$ large enough that (17) is at most $epsilon$ after
increasing the large-$T$ threshold if needed. On each
of the $O(1/epsilon)$ grid planes intersecting the cube,
the closed set meets at most $(n+2)^C$ adjacent grid
cells along that plane, by the slice estimate. Every
remaining occupied cell contains an entire component,
since a connected subset avoiding all grid planes stays
within a single open cell. Each cell fits in a ball
of radius $epsilon$. Summing proves (4). For smaller
$T$ the ordinary three-dimensional ball cover suffices
by increasing $D$ once more. The image area estimate
follows by diameter and absorption of $(1+T)^C$ in the
stated bound.

#pagebreak()
= What the conditioning excludes

The inverse bound in (1) matters even with fixed spacing,
strong fixed charges and two well separated directions
from the probe. Let $a=1/4$, $b=1$. On each of the two
positive coordinate axes of the plane put charges
$sqrt(a),-sqrt(b)$ at distances $a,b$ from zero.
On the sphere $norm(x)^2=a b$, for an axis $e$ and
$t=a,b$ we have
$
            norm(x-t e)^2=t(a+b-2 x dot e).
$
Hence the two contributions to $A$ from each axis
cancel, and $h=0$ on the sphere.

For $0<delta<a/10$ replace the points $(t,0)$ by
$(t,frac(delta t,t-delta))$, and likewise with the two
coordinates exchanged. Together with the probe the
new points are on the nonsingular conic
$
                         X Y=delta (X+Y).
$
Indeed the matrix for the form on $ell$ has zero
diagonal and upper off-diagonal entries
$1/8,delta/4,delta/4$ in row order. Its determinant is
$delta^2/64$. All the spacing, size and chart conditions
on this sphere hold with a common constant $L$ if
one drops only the inverse bound in (1).

The angular field on the whole sphere now has norm at
most $C delta$ by smooth dependence off the sites.
The corresponding angular sublevel projects onto a set containing a disk of radius $sqrt(a b)$ in every plane. As $delta$ tends to zero this
contradicts any uniform decaying area estimate there
with the other parameters fixed. Thus some quantitative
exclusion of this degeneration is needed for the
angular estimate. Any fixed nonsingular conic in fixed coordinates has constant cost in (1).

#pagebreak()
= Extra sites and the scope of the test

Both theorems persist on the same chart if one adds any
finite number of fixed sites, in or out of the plane,
of norm at most two, with total absolute strength at
most $exp(-(n+2)^(C_5) L)$ for a sufficiently large
absolute $C_5$. Require (2) also for distances to these
extra sites. Indeed their contribution on a complex ball
of radius $exp(-C L)$ about any such center has norm at
most $exp(C L)$ times their total absolute strength.
By Cauchy and determinant expansion the change in
the jet minor is bounded by $exp(P)$ times that total.
Choose $C_5$ after this bound. The minor persists and
the proof from page eighteen is unchanged. Here $n$
still counts only the original fixed sites.

For arbitrary outlying strengths the #op applies on
prescribed algebraic loci, including the site plane.
Its line argument for sparse outliers does not directly
apply to a conic. Indeed for a scalar projection
$w(x) dot h(x)$ with polynomial $w$, a fixed-site term
disappears identically when
$
                     w(x) dot (x times (p_i,0)) ≡ 0 .
$
If this holds for two different fixed sites on the
conic, their planar vectors are independent by (1).
At generic $x$ the two cross products span $x^perp$.
Thus $w$ is parallel to $x$ and annihilates the whole
angular field. With $m$ active fixed sites on the conic
a nontrivial projection of this kind retains at least
$m-1$ of them. Their individual radical parities have
difference rank at least $m-2$, too large for a
polynomial cost from that argument for large $m$.

The present proof uses (5) for the full fixed list
before the small perturbation just described. It leaves
open arbitrary signed extra charges of substantial size
and arbitrary planar configurations without a conic.
