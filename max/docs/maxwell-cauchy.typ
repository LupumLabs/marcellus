#set document(title: "Sharp interpolation for collinear charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Sharp interpolation for collinear charges

Fix $n>=1$ distinct real numbers $a_1<dots<a_n$ and a real exponent
$m>0$. For $x!=0$ write $K_m (x)=op("sgn")(x) abs(x)^(-m)$. Given
nonzero real weights $c_i$, put
$
  f(x) = sum_(i=1)^n c_i K_m (x-a_i), quad
  f_infinity (t) = sum_(i=1)^n c_i K_m (1-t a_i).
$
At a finite point away from the poles, count the analytic order of $f$.
At infinity, count the order of $f_infinity$ at zero. The change of
representative $f(1/t)=K_m (1/t) f_infinity (t)$ explains this convention.
In particular, zero total weight costs at least one order at infinity.

*Theorem.* The sum of all these orders is at most $n-1$. Conversely,
prescribe nonnegative integer orders at finitely many points of the
real projective line away from the poles, with sum $n-1$. There are
nonzero weights attaining exactly these orders and no other zeros.
They are unique up to a common nonzero factor.

For the Coulomb field take $m=2$. The ordinary orders above are the
orders of the full spatial field at the corresponding axial points.
In particular, any $n-1$ distinct points off the sites on the axis
can simultaneously be simple field zeros for suitable signed charges.
If one point is chosen in each bounded gap, the charges can all be
positive. In this case the chosen points form the entire equilibrium
locus in space and all are nondegenerate.

== Cauchy matrices

Take $n$ rows of evaluations of the kernels at ordinary points or
infinity. A point repeated $k$ times contributes derivatives of orders
$0,dots,k-1$ in its chart. The resulting matrix is nonsingular. Indeed
a nonzero null vector, after dropping any zero coefficients, would
violate the theorem. The determinant depends continuously on $m>0$,
so it has the sign it has at $m=1$, the confluent Cauchy case. The
order of the rows and the chosen local coordinates are kept fixed.

The proof below uses only interpolation, Rolle's theorem and signs
of continuous functions on real intervals. This proof
counts the entire isolated locus for Coulomb fields. Rotational
circles of equilibria contribute no isolated points.

== A direct sign test for interlacing

For one point $x_i in (a_i,a_(i+1))$ per bounded gap, let $R_i$
be its row of evaluations. Set $R_0=R_n=0$. The matrix with rows
$R_i-R_(i-1)$ for $1<=i<=n$ has zero column sums. Every off-diagonal
entry is negative by strict decrease on either side of each pole and
the signs in the two end rows.

Any null vector with no zero entries has a common sign. Otherwise
sum the equations over the rows indexed by its positive coordinates.
In every negative coordinate the resulting coefficient is negative.
In every positive coordinate it is positive, since the omitted entries
in that column are negative and its total is zero. The resulting dot
product is strictly positive, a contradiction. This gives the positive
realization as soon as the interpolation theorem is proved.

#pagebreak()
= Charts and a single gap

First prove the bound for any finite sample of ordinary points. Induct
on the number of poles, simultaneously for all $m>0$. A single
summand never vanishes off its pole. If the bound fails, select
distinct sample points $x$ with positive integer orders $k_x$ such that
$
  sum_x k_x=n, quad f^((j))(x)=0 quad (0<=j<k_x).
$
One may truncate the orders to obtain this equality, even in the
presence of an identically zero germ.

== Inverting about a pole

Write $J_b (x)=1/(x-b)$. For $a!=b$ we have
$
  x-a=(x-b)(b-a)(J_b (x)-J_b (a)).
$
Since $K_m$ is multiplicative, after dividing by $K_m (x-b)$ and
changing to $y=J_b (x)$, a pole at $b$ contributes a constant. All
other terms become $c_i K_m (b-a_i) K_m (y-J_b (a_i))$. Both operations
preserve the order at each ordinary sample.

Suppose all sample points lie in one connected component of the
projective line with the poles removed. Choose any pole for $b$.
The component maps to an ordinary interval free of transformed poles.
In particular this works when the original component passes through
infinity. The transformed function has the form
$
  C + sum_(a_i != b) d_i K_m (y-J_b (a_i)), quad d_i != 0.
$
Its derivative on this interval is a sum of $n-1$ kernels of exponent
$m+1$ with nonzero coefficients. Indeed $(K_m)' (v)=-m abs(v)^(-m-1)$
and the sign of each argument is constant throughout the interval.

At the old sample points the derivative retains $k_x-1$ vanishing
conditions, and between each consecutive pair it has a zero by
Rolle's theorem. This gives at least $n-1$ units of order for a sum
with $n-1$ poles, contrary to induction.

== Adding infinity

Once the ordinary bound is proved for all configurations, choose $b$
outside the finite sample and all poles. Inversion then leaves $n$
finite poles and sends the old infinity to $y=0$. Near zero the
transformed sum is $K_m (1+b y) f_infinity (y/(1+b y))$, which has the
required order. Thus the ordinary bound implies the projective one.

#pagebreak()
= Two adjacent points in different gaps

Otherwise there are consecutive samples $r<s$ with a pole $A$ in
$(r,s)$ and a pole $B$ outside $[r,s]$. Indeed two samples in different
projective gaps have poles on both arcs between them. Choose a pole
on their bounded arc and take its nearest sample on either side.
A pole on the complementary arc remains outside.

Lower $k_r$ and $k_s$ by one, keeping the other orders unchanged.
Write $l_x$ for these reduced orders. They impose $n-2$ homogeneous
linear conditions on the weights. Together with the two weights at
$A,B$, their evaluations define a square linear map. Its kernel is
zero. Any nonzero vector there would yield $n-2$ units of vanishing
with at most $n-2$ active poles, violating induction.

Consequently write $f=g+h$ with both summands satisfying the reduced
conditions, $g$ omitting $A$ and $h$ omitting $B$. To do this, solve
for $g$ with coefficient zero at $A$ and the original coefficient
at $B$, then set $h=f-g$. Each summand has a known nonzero coefficient.
Induction forces each to use all $n-1$ permitted poles, to have
exactly the prescribed reduced orders, and to have no other zeros.
In particular $g(A)$ and $h(B)$ are nonzero.

== Clearing the poles

Set $D(v)=op("sgn")(v) abs(v)^m$ with $D(0)=0$. For a sum $g$ on
the poles in $P$ with weights $d_a$, put
$
  N_g (y)=sum_(a in P) d_a product_(b in P, b!=a) D(y-b).
$
This continuous function equals $g(y) product_(a in P) D(y-a)$
off $P$. At each pole exactly one term survives and is nonzero.
Hence $N_g N_h$ is continuous and nowhere zero on $(r,s)$.

Near either endpoint $x$ the quotient $f/g$ tends to zero, since
$f$ vanishes to strictly higher order there. Thus $h/g$ tends to
$-1$, and $g h<0$ just inside both ends. Away from the poles,
$
  N_g (y) N_h (y) D(y-A) D(y-B)
    = g(y) h(y) (product_i D(y-a_i))^2.
$
The two omitted factors together have opposite signs at the two
ends. This forces $N_g N_h$ to change sign inside, a contradiction.

#pagebreak()
= Exact orders and weight signs

The prescribed vanishing conditions are $n-1$ homogeneous linear
equations in $n$ weights. Take a nonzero solution. Omitting a zero
weight would leave at most $n-1$ poles and still $n-1$ units of order,
impossible by the bound. It also excludes any extra vanishing. Two
independent solutions would admit a nonzero combination canceling a
chosen weight, proving uniqueness up to scale.

For increasingly ordered poles, $N_f (a_i)$ has sign
$(-1)^(n-i) op("sgn")(c_i)$. Between consecutive poles this continuous
numerator changes sign exactly at its odd-order zeros. Thus consecutive
weights have the same sign precisely when the total prescribed order
in their open gap is odd. One simple zero in every bounded gap gives
a single common sign, which we may take positive.

== Spatial orders

Place sites at $p_i=o+a_i u$ in three dimensions with $u!=0$, and put
$E_m (v)=v/norm(v)^(m+1)$. Along the axis the field is $f(x) E_m (u)$.
Homogeneity at every real $t!=0$ gives
$
  D^j E_m (t u) = K_m (t) t^(-j) D^j E_m (u).
$
The full order-$j$ derivative of the field at $o+x u$ is therefore
$D^j E_m (u)$ times $sum_i c_i K_m (x-a_i)(x-a_i)^(-j)$.
Multiplying this scalar by $(-1)^j m(m+1) dots (m+j-1)$ gives
$f^((j))(x)$, using the empty product for $j=0$. The tensor
$D^j E_m (u)$ is nonzero by differentiation along $u$. Thus spatial
and axial orders agree. Every off-axis equilibrium belongs to a
circle by rotational symmetry, so the bound includes all isolated
equilibria.

== Positive equilibria

With positive Coulomb charges every equilibrium is a convex combination
of the sites, using weights proportional to $c_i / norm(y-p_i)^3$ at
the equilibrium $y$. Thus all equilibria lie on the axis. There the
spatial derivative is
$
  (sum_i c_i / norm(y-p_i)^3) (I-3 P_u),
$
where $P_u$ denotes orthogonal projection onto the axis direction.
The positive scalar multiplies a map with eigenvalues $1,1,-2$, so
all these equilibria are nondegenerate.

== Formal scope

#raw("PolyMax/Cauchy.lean") imports the Lean proofs. For positive even
integers $m$, #raw("Cauchy.projective_order_bound") proves the bound
and #raw("Cauchy.prescribe_orders") proves exact realization.
For $m=2$, #raw("Cauchy.all_field_orders") and
#raw("Cauchy.prescribe_field_orders") give the spatial statements,
including the scalar order at infinity. For interlacing points,
#raw("Cauchy.positive_realization") gives the entire regular equilibrium
locus for positive weights. The determinant comparison, uniqueness,
general sign rule and real exponents beyond the stated Lean range
are paper arguments.
