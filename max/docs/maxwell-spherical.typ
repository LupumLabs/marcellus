#set document(title: "Exterior Coulomb zeros and signed spherical quadrature")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= How many charges can support a flat exterior zero?

Let $p_i$ lie on the sphere of center $o$ and radius $R>0$ in three
dimensions. The strengths $q_i$ are real, and the list may contain
repetitions and zeros. Write
$
 V(x)=sum_i q_i/norm(x-p_i), quad F=-nabla V.
$
Fix $x$ with $norm(x-o)>R$ and $V(x)!=0$. Let $N$ count the nonzero
strengths and $B$ the indices with $V(x)q_i<0$.

*Exterior theorem (Lean).* Let $d>=0$ be an integer. Suppose the field derivatives of all orders
$0<=j<d$ vanish at $x$. Write $s=floor(d/2)$ and $h=ceil(d/2)$. Then
$
 N >= s^2 + (h-s)(2 floor(s/2)+1), quad B >= ceil(h^2/2). #h(1em) (1)
$
The first bound gains an extra term at every odd cutoff. The second
uses only the charges of sign opposite to the potential. In particular,
there is an order
$
 k < min(2(floor(sqrt(N))+1), 2 floor(sqrt(2B))+1)
$
with $D^k F(x)!=0$ and $D^(k+1) V(x)!=0$. Indeed, if every lower
field derivative vanished, substituting the smaller cutoff in (1)
would contradict the corresponding square-root bound. The least such
$k$ is the field order. At that order the potential is constant through
degree $k$ and its first nonconstant term has degree $k+1$.

For example, vanishing through field order four gives $d=5$ and
requires at least seven active charges, including five of the opposite
sign. For $d=1$ the second estimate rules out an exterior equilibrium
of like-signed charges.

== Position and sign matter

The spherical results in #raw("maxwell-order.typ") give the
other regimes. Inside the sphere, at nonzero potential, the same-sign
charges alone number at least $(floor(d/2)+1)^2$. Outside, a positive
boundary polynomial may have a negative harmonic extension. We recover
a definite test by multiplying by the squared distance to a pole and
separating the angular frequencies.

At zero potential off the sphere the signed rule below has zero mass.
For distinct noncoplanar sites of nonzero strength the support theorem
instead gives $N>=max(3d+2,4d)$. On the sphere, a field zero away from
the sites forces zero potential. Under the same site assumptions its
field order is strictly below $floor(N/2)$.

#pagebreak()
= A signed rule at the exterior point

Let $a=(x-o)/R$, $r=norm(a)>1$, $M=V(x)$, and set
$
 y_i=frac(x-p_i,norm(x-p_i)^2), quad
 u_i=a-frac(norm(x-o)^2-R^2,R)y_i, quad
 w_i=frac(q_i,norm(x-p_i)).
$
Expanding the square using $norm(p_i-o)=R$ gives $norm(u_i)=1$.
For $L(y)=(b+"i"c) dot y$ with $b,c$ real, orthogonal and of equal
length, the complex direction has bilinear square zero. Write $partial_L$ for
the corresponding complex linear combination of real derivatives.
Since $partial_L L(x-p_i)=0$, induction gives
$
 partial_L^j V(x)=(-1)^j product_(l=1)^j (2l-1) sum_i w_i L(y_i)^j .
$
The field hypothesis makes this expression zero for
$1<=j<=d$. The binomial theorem now gives
$
 sum_i w_i L(u_i)^j=M L(a)^j quad (0<=j<=d). #h(1em) (2)
$
*Rule theorem (Lean).* For any finite list of unit nodes with real
weights, (2) for every null form $L$ at $norm(a)>1$ and $M=sum_i w_i!=0$ implies (1) with
$N$ counting $w_i!=0$ and $B$ counting $M w_i<0$. Thus it suffices to
prove the result for rules. Write $S(f)=sum_i w_i f(u_i)$.

== What the null tests determine

Rotate so that $a=r e_3$, write $t=u_3$ and $z=u_1+"i" u_2$.
For every spherical harmonic $Y_j$ of degree $j<=d$ we have
$
 S(Y_j)=M r^j Y_j (e_3). #h(1em) (3)
$
Here is a direct explanation. For a complex parameter $v$ the linear
form $z+2v t-v^2 overline(z)$ is null. The $2j+1$ coefficients of
its $j$th power in $v$ are homogeneous and harmonic. The coefficient
of $v^l$ is nonzero, since distinct monomials in the three independent
variables $z,t,overline(z)$ cannot cancel. Its rotation frequency is
$j-l$, so these coefficients are independent.

A homogeneous harmonic
of degree $j$ is determined by its value and normal derivative on
$t=0$, as the Laplace equation recursively determines the other
coefficients. The dimension is thus at most $(j+1)+j$. This proves
(3) by coefficient comparison in (2).

#pagebreak()
= Latitude moments beyond the sphere

Every polynomial restriction of degree at most $d$ splits into harmonic
layers $0$ through $d$. Indeed the layers are independent by the
distinct spherical Laplace eigenvalues $-j(j+1)$. Their dimensions
sum to $(d+1)^2$, already an upper bound for restrictions by eliminating
$u_3^2$ using the sphere equation. Rotations about $e_3$ preserve
each layer and fix the pole. Thus (3) makes $S$ invariant under these
rotations. A term of frequency $m$ picks up the factor
$exp("i" m theta)$ under rotation through $theta$, so its weighted sum
is zero whenever $m!=0$ and the degree is at most $d$.

== Continuing the interior formula

For a polynomial $p(t)$ of degree at most $d$ write $A_r (p)$ for twice
the value at $r e_3$ of its harmonic polynomial extension from the
sphere. By the layer decomposition this is polynomial in $r$, and
$2 S(p)=M A_r (p)$ at the target. Put
$
 D_r (t)=1+r^2-2r t, quad g_r (v)=v+r(1-v^2)/2.
$
For $0<r<1$, the Poisson formula in the unit ball gives
$
 A_r (p)=(1-r^2) integral_(-1)^1 frac(p(t),D_r (t)^(3/2)) dif t .
$
The factor two in $A_r$ cancels the density $1/2$ of height under
uniform probability on the sphere. Now $g_r (plus.minus 1)=plus.minus 1$
and $D_r (g_r (v))=(1-r v)^2=(g_r' (v))^2$. The substitution $t=g_r (v)$
for $0<r<1$ gives, for $deg p<d$,
$
 A_r (D_r p)=(1-r^2) integral_(-1)^1 p(g_r (v)) dif v . #h(1em) (4)
$
Both sides are polynomials in $r$. Hence (4) holds at the exterior
target too. The same change of variables cannot justify it there, since
$g_r$ turns at $1/r$. Its image is $[-1,(r^2+1)/(2r)]$, extending past $1$.

== Why the height correction matters

On the sphere $abs(z)^2=1-t^2$. At $t=g_r (v)>1$ an odd power of
$1-t^2$ is negative. For $k>=0$ put $delta_k=0$ for even $k$ and
$delta_k=1$ for odd $k$. Then
$
 (1-t)^(delta_k) (1-t^2)^k=(1-t)^(k+delta_k) (1+t)^k >=0
$
on the whole image. It is strictly positive for $-1<t<1$. The single
corrective factor in odd modes costs one degree. The even modes need
no such factor.

#pagebreak()
= A negative form and two dimension counts

For signed frequency $m in ZZ$ write $k=abs(m)$ and set
$Z_m=z^k$ for $m>=0$, $Z_m=overline(z)^k$ otherwise. Choose each
complex polynomial $P_m$ independently subject to
$
 deg P_m < b_k=max(0,floor((d+1-delta_k)/2)-k).
$
A zero width means $P_m=0$. Define
$
 f_m=Z_m P_m (t), quad f=sum_m f_m, quad
 G=sum_m D_r (t)(1-t)^(delta_(abs(m))) overline(f_m).
$
Every product in $f G$ has degree at most $d$. For $d=2s$ a nonzero
$f_m$ has degree at most $s-1$ and the corresponding summand in $G$
at most $s+1$. For $d=2s+1$ the even and odd modes of $f$ have degree
at most $s$ and $s-1$, respectively. In $G$ both have degree at most
$s+1$. Thus every cross term with different frequencies disappears.

For a diagonal term use (4) with
$p_m (t)=(1-t)^(delta_k) (1-t^2)^k abs(P_m (t))^2$. The absolute square
here is the sum of squares of the real and imaginary coefficient
polynomials. By the degree budget $deg p_m<d$. Consequently
$
 M S(f G)=frac(M^2(1-r^2),2) sum_m integral_(-1)^1 p_m (g_r (v)) dif v < 0
$
unless all coefficients vanish. Indeed every integrand is nonnegative,
and a nonzero $P_m$ is nonzero somewhere in $(-1,1)$. That latitude
occurs by continuity of $g_r$. The integral is then strictly positive.

*All active nodes.* Evaluation of $f$ on these nodes is injective, since
vanishing would give $S(f G)=0$. At $d=2s$ the dimension is
$s+2 sum_(k=1)^s (s-k)=s^2$. At $d=2s+1$ the extra coefficients occur
at precisely the even signed frequencies in $[-s,s]$. There are
$2 floor(s/2)+1$ of them.

*Opposite sign alone.* Keep only even frequencies. Now
$f G=D_r abs(f)^2$ and $D_r>= (r-1)^2>0$ at every node. If $f$ vanishes
on the opposite-sign nodes then $M S(f G)>=0$. Thus evaluation there is
injective. Since $b_(2j)=max(0,h-2j)$, the dimension is
$
 h+2 sum_(j=1)^floor(h/2)(h-2j)=ceil(h^2/2).
$
The dimension is $2l^2$ for $h=2l$ and $2l^2+2l+1$ for $h=2l+1$.
This proves (1).

#pagebreak()
= Proof coverage and limits

The Lean modules are under #raw("proofs/Max/Hypotheses/PolyMax").
In #raw("Spatial/Exterior.lean") the main results are
#raw("Spatial.Rule.exterior_bounds"), #raw("Spatial.exterior_bounds")
and #raw("exists_jet_outside_sphere"). They cover the rule, the
physical counts and the joint field and potential jet statement.
#raw("Spatial/Interior.lean") supplies the normalization
#raw("Spatial.sphere_rule"). All bounds allow nonisolated zeros.

== Two details of the formal proof

The modules below live in #raw("Spatial/Exterior/").

- #raw("NullLayer.lean") and #raw("Layer.lean") prove (3) using a
  finite grid in place of the dimension argument on page two. For
  each degree, subtract the appropriately scaled pole evaluation.
  The difference kills the top null powers. Represent its lower
  moments by a polynomial density against area, and subtract this
  density too. Orthogonality preserves the top moments. Finite
  quadrature realizes the adjusted functional as a finite rule
  annihilating all null powers through this degree. Polynomial
  extension then forces it to vanish on every restriction of that
  degree. The subtracted density pairs to zero with the top layer.

- #raw("Transport.lean") and #raw("Latitude.lean") prove (4) by
  continuing an integration-by-parts identity for interior Legendre
  moments. For $deg q<=d$ it reads
  $
    A_r (D_r q'+r q)=(1+r)q(1)-(1-r)q(-1).
  $
  Replace $q$ by $D_r Q$ for $deg Q<d$. The left side becomes
  $A_r (D_r p)$ with $p=D_r Q'-r Q$. Its pullback $p(g_r)$ is the
  derivative of $g_r' Q(g_r)$, giving (4) by the endpoint values.
  The map $Q mapsto p$ is triangular with diagonal $-(2j+1)r$ in
  degree $j$, hence invertible for $r>0$.

#raw("Mode.lean") differentiates axial rotations. #raw("Positivity.lean")
and #raw("Recovery.lean") prove the strict square test.
#raw("Pairing.lean") and #raw("Rank.lean") assemble the form and count
the coefficients. The direct spanning and substitution proofs above
explain the same identities by different routes.

*Scope.* No sharpness or global count of equilibria follows here.
The strict sign requires both $M!=0$ and $r>1$. At the radius
$r=1$, the multiplier $D_r$ vanishes at the pole. A single unit mass
at that pole already satisfies the abstract rule (2) in every degree.
At $M=0$, the factor $M^2$ eliminates the sign test entirely.
