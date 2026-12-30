#set document(title: "Covering small Coulomb fields with ten probes")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 15.5pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.8pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let aux = base + "Annulus/Probe/"
#let cr = base + "ComplexRoots/"
#let wc = base + "Annulus/WeakCore/"
#let diag = math.op("diag")

= Covering small Coulomb fields

For $m$ sites in $RR^3$ write
$
 F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3), quad
 abs(q_o)=1, quad abs(q_i)<=1.
$
All signs are allowed. Charges away from the marked site $o$
may vanish. Use the #link(wc+"Scale.lean")[scale] $M$ on page two.
For $0<eta<=1$ put
$
 K&=M^14000, quad D(k) = 2^k dot (k-1)(9(k-1)(k-2)+16)/8, \
 epsilon &= K^(-16) (eta/K^120)^(D(m+10)).
$

*Covering theorem.* All off-site points satisfying
$
             norm(x)<=2 M, quad norm(F(x))<=epsilon
$
lie in at most $D(m+10)$ closed balls of radius $eta$, with
centers satisfying the same tests. In particular a set of such
points with all mutual distances greater than $2 eta$ has
size at most $D(m+10)$.

#link(aux+"Cover.lean")[Lean proves both statements]. It needs
no lower bound on the derivative, on the distance between a
test point and a site, or on the other charge magnitudes.
There is no requirement that the field actually vanish in any
ball. The bound is exponential in $m$. It is useful when a
much larger configuration has a small core of $m$ sites.

#pagebreak()
= One frame for the whole core

Take $M>=max(8,m)$ with $norm(p_i)<=M$. Adjoin the column
$P_infinity=(0,0,1)$ to the lifted columns
$P_i=(1,p_i,norm(p_i)^2)$. On each list $S$ of at most four
distinct columns containing $P_o$ assume
$
 max_(i in S) abs(c_i) <= M norm(sum_(i in S) c_i P_i)_infinity
$
for all complex coefficients. The norm on the right takes
the largest absolute coordinate among the five entries.

#link(aux+"Frame.lean")[Choose ten distinct integers] $t_j$
between $3M$ and $H=M^10$. Append the probe sites
$
                     u(t)=(t,t^2,t^3).
$
Their norms exceed the test radius. We need the marked
condition with constant $K$ on the enlarged array.

For each triple of old columns, repetitions allowed, choose
an affine functional vanishing on them with largest coefficient
of modulus one. Ignore the last coordinate. Its value on a
probe has degree at most three and some coefficient of modulus one.
A #link(aux+"Interpolation.lean")[Vandermonde estimate] for
degree at most nine gives a coefficient bound $H^112$ times
the largest sample at any ten distinct integers in $[0,H]$.
Thus at most nine integers give values below $H^(-115)$ in
modulus. There is room in the interval to avoid all these
integers simultaneously, even after nine insertions.

#pagebreak()
= Insertion and interpolation

For a list containing the new site, let the lifted combination
be $z=a P_"new"+y$ with $y$ using old columns. The chosen
functional for the old columns annihilates $y$ and has norm
at most four. Hence
$
 abs(a)<=4 H^115 norm(z)_infinity, quad
 norm(y)_infinity<= (1+4 H^123) norm(z)_infinity .
$
Here $norm(P_"new")_infinity<=H^8$. The
#link(aux+"Append.lean")[loss per insertion] is at most $H^130$.
Ten insertions cost $M H^1300<=K$, including the original margin.

Fix a test point $x$. Correct the field using only the probes.
Write $d=x-u(t)$ and clear the inverse fifth power of
$norm(d)$ in a unit charge's field and spatial derivative.
The resulting pair is
$
   ( S d, S I - 3 d d^top ), quad
   S=norm(x)^2-2x_1 t+(1-2x_2)t^2-2x_3 t^3+t^4+t^6 .
$
The derivative ends at degree six, with coefficient
$diag(1,1,-2)$. The three force rows have successive leading
degrees seven, eight and nine. This triangular structure
separates control of the force from the choice of a regular
derivative.

#pagebreak()
= An exact zero at the test point

Prescribe moments $b_k=sum_j c_j t_j^k$ for $0<=k<=9$.
Set the first six to zero. Write $f=F(x)$ and prescribe
$
 b_6&=h, quad b_7=f_1+x_1 h, \
 b_8&=f_2+(x_2-1)h, quad b_9=f_3+3x_3 h-b_7 .
$
#link(aux+"Moments.lean")[The added field is] $-f$ and the
added derivative is $h diag(1,1,-2)$. Since this diagonal
direction is invertible, at most three values of $h$ give a
singular derivative. #link(aux+"Perturb.lean")[Choose]
$abs(h)<=epsilon$ outside that finite set.

The Vandermonde determinant at distinct integers has
modulus at least one. Cramer's rule bounds every $abs(c_j)$
by $H^110 M^3 epsilon$. Restoring the fifth powers gives
actual added strengths
$
      c_j norm(x-u(t_j))^5, quad
      abs(c_j) norm(x-u(t_j))^5 <= K epsilon.
$
#link(aux+"Correction.lean")[The full complex lift] is simple
at the prescribed real position with positive distances.
The auxiliary strengths may be complex. They depend on the
test point. The original charges and all sites remain fixed.

Counting these roots on unrelated fibers would give no
bound. We next transfer the measurements to one fiber.

#pagebreak()
= Matching all coordinates together

Consider a polynomial pencil of root systems with simple
degree bounded by $D$, a simple starting root $z$ at zero,
and a maximal reference fiber at one. Let $f_j$ be $k$
holomorphic measurements bounded by $C>0$ at every simple
root over the open disk of radius $R>1$. For each reference
root $w$ write $a_(w j)=(f_(j)(w)-f_(j)(z))/(2k C)$.
For any unit phases $theta_j$ the
#link(cr+"Matching.lean")[scalar product estimate] gives
$
    product_w abs(sum_j a_(w j) theta_j) <= 1/R .
$
The measurement used here vanishes on the starting root.
Other roots may collide there.

*One phase at a time.* The Mahler measure of $a X+b$ is
$max(abs(a),abs(b))$. It is multiplicative and bounded by
the maximum modulus on the unit circle. Thus, holding the
remaining phases fixed, we may retain either the coefficient
or the constant separately for each factor. For a factor
where the coefficient is chosen we discard its dependence
on all remaining phases. #link(cr+"Phases.lean")[Iterating]
gives $product_w max_j abs(a_(w j))<=1/R$.

Consequently #link(cr+"Joint.lean")[one reference root]
matches *every* measurement to error less than $delta$ if
$
    0<delta<=2k C, quad 1/R < (delta/(2k C))^D .
$

#pagebreak()
= Applying the pencil estimate

Use $D=D(m+10)$ and $R=(K^120/eta)^D$. Choose one maximal
reference fiber within $1/(8R)$ in each strength of the
original array padded by zeros. The corrected arrays are
within the same distance since $K epsilon<=1/(8R)$.
Join each corrected array to the common reference by the
affine pencil from zero to one. On the radius-$R$ disk all
strengths stay bounded by two and the marked magnitude stays
at least one half.

For the ten measurements take the signed distance ratios
$r_j/r_o$ at the probes. The #link(wc+"Scale.lean")[marked
estimate] gives $C=K^100$ throughout the disk. These
measurements are analytic wherever the lifted distances are
nonzero. Taking $delta=eta/K^2$ satisfies both inequalities
on page five. Thus every qualifying physical point matches
the ten complex ratios of a *single* reference root.

The finiteness of the reference fiber bounds the number of
measurement vectors even if the set of test points is
infinite. It remains to control the diameter of points
matching a common vector. For this step we use only physical
ratios and the integer nodes fixed on page two.

#pagebreak()
= Inverting the physical measurements

Write $a=norm(x-p_o)^(-2)$ and $b=norm(y-p_o)^(-2)$.
Suppose the ten physical ratios differ by at most $s$
between $x$ and $y$. The ratio at $x$ is at most $M^44 a$
since $norm(x-p_o)<=M^2$ and the probe distance is at
most $M^42$. The differences of the squared ratios thus
have absolute values at most $s M^44 (a+b)$.

These differences are samples of
$
   a norm(x-u(t))^2 - b norm(y-u(t))^2 .
$
The coefficient estimate on page two bounds each coefficient
by $B=M^1164 s (a+b)$. Degrees four and one through three
give $abs(a-b)<=B$ and $abs(a x_i - b y_i)<=B$ for all $i$.
Using
$
 (a+b)(x_i-y_i)=2(a x_i-b y_i)-(a-b)(x_i+y_i)
$
gives #link(aux+"Distances.lean")[the inverse estimate]
$norm(x-y)<=M^1167 s$. The factor $a+b$ cancels, which
allows test points arbitrarily close to the marked site.
With $s=2 delta$ the diameter is at most $eta$. Choose one
test point for each occupied vector to obtain the cover.

At $eta=1/(8M)$, #link(base+"Annulus/Probe.lean")[the
packing bound] applies in particular to points separated by
$1/(2M)$ with residual at most
$1/(K^16 dot (K^128)^(D(m+13)))$.
