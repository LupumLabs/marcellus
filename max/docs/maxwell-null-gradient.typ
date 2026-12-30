#set document(title: "A harmonic form and the bilinear square of its gradient")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let hp = link("maxwell-harmonic-planes.typ")[harmonic plane estimate]
#let ac = link("maxwell-active-shells.typ")[active contact tests]
#let grad = math.nabla
#let disc = math.op("disc")
#let res = math.op("Res")
#let ii = math.upright("i")
#let Re = math.op("Re")

= A form and its gradient square

Let $P$ be a real homogeneous harmonic polynomial
of degree $d>=2$ in three variables, normalized
by $max_(x in RR^3,norm(x)=1) abs(P(x))=1$.
Extend it to complex arguments and put
$
                J=grad P dot grad P
$
using the *bilinear* product. Use Hermitian
norms. Let $e$ be any real maximizing unit vector.

*Theorem.* There is a real unit linear form $L$
with $L e=0$ such that on the complex unit sphere
$
 abs(L y)<=c d^(-5) quad ==>
  max(abs(P(y)),abs(J(y)))>=exp(-C d^2 log d).               quad (1)
$
The positive constants $c,C$ are absolute.
In particular for $d<=n^p$ and $d^2 log n=o(E)$
the cost in negative log size is $o(E)$.
This supplies the outer directional test in
the #ac with a suitable tolerance and power.

The #hp selects a plane for two derivatives
of $P$. We need to prevent cancellation in the
sum of the *squares* of all three derivatives.
We first control the normal to each root graph
and then use harmonicity a second time to
bound the distances between roots. The latter
step sums over a cut separating a closest pair.
These results are on paper.

#pagebreak()
= A monic polynomial

Use real orthonormal coordinates with first
axis $e$, changing sign to have $P(e)=1$.
Write
$
               Q(t,z)=P(t,z,1), quad H(t,z)=J(t,z,1) .
$
Thus $Q$ is monic of degree $d$ in $t$.
We use $d^C$ for polynomial bounds, with
changing absolute constants.

First, for $w in CC^3$,
$
        norm(w)<=c_0 d^(-3) quad ==>
                         abs(P(e+w)-1)<=1/2 .               quad (2)
$
Indeed take real unit vectors $a,b$ along
the real and imaginary parts, using arbitrary
ones for zero parts. The real polynomial
$P(e+(s a+t b)/d)$ has modulus at most $exp(2)$
on the real square $[-1,1]^2$. By the univariate Markov
inequality successively in the two variables,
its derivatives of total order $j$ there are
bounded by $exp(2) d^(2j)$. Taylor summation
at zero with $abs(s),abs(t)<=c_0/d^2$ proves (2).

It follows by homogeneity that all roots
in $t$ for $abs(z)<=2$ have size $<=C d^3$.
All coefficients of $P,Q,J,H$ are at most
$exp(C d)$ by interpolation on a real cube
and multiplication. In particular evaluating
any fixed number of derivatives at polynomially
bounded arguments costs at most $exp(C' d log d)$,
with $C'$ depending on those fixed powers
and orders.

#pagebreak()
= Excluding the two shapes

We recall the orthogonality step of the #hp
with the polynomial size just obtained.
On the real unit sphere, $P$ is orthogonal
to polynomials of degree below $d$, and its
squared integral is at least $exp(-C d)$ by
the coefficient bounds and a cap at $e$.
Thus $P$ has no repeated irreducible factor
over $CC$. A repeated real factor would
give $P=A^2 B$, contradicting orthogonality
against $B$. Use conjugates for complex factors.
Consequently $disc_t Q$ is not identically
zero, by monicity and homogenization.

Write
$
 Q=(t^2+z^2+1)T+A(z)t+B(z), \
              R=B^2+(1+z^2) A^2 .
$
The coefficients here are bounded by
$exp(C d)$ by ordinary division. The remainder
has coefficient maximum at least $exp(-C d)$
by pairing with $P$ on the sphere after
homogenization. On $[-1,1]$ both $abs(A),abs(B)$
are at most $sqrt(R)$. Interpolation gives
$
                 norm(R)_"coef">=exp(-C d),                  quad (3)
$
where the norm is the coefficient maximum.

We also need, for $abs(a)+abs(b)<=d^(C_1)$
and $abs(1+a^2+b^2)<=1/2$,
$
              norm(Q(a z+b,z))_"coef">=exp(-C_2 d log d).   quad (4)
$
Here $C_2$ can depend on $C_1$. The saving
over using exponentially large affine
coefficients will matter in (1).

#pagebreak()
= Two affine divisions

To see (4) write $ell=t-a z-b$ and let the
norm on the left be $epsilon$. Divide first
by $ell$, then divide the quotient by the
polynomial $ell^*$ with conjugate coefficients.
All quotient coefficients are at most
$exp(C d log d)$. Indeed these are monic
divisions of degree at most $d$ by linear
polynomials of coefficient size at most $d^C$.
Each step of synthetic division grows the
bound by at most a polynomial factor.

The first remainder has norm $epsilon$.
At $t=overline(a) z+overline(b)$ the original
polynomial has coefficient maximum $epsilon$
by reality. Thus the second remainder times
$ell$ at this substitution has coefficient
maximum at most $2epsilon$. The imaginary parts
of $a,b$ have squared sum at least $1/2$.
Hence on a real interval of absolute positive
length in $[-1,1]$ the substituted $ell$
has modulus at least an absolute constant.
Interpolation bounds the second remainder by
$epsilon exp(C d)$ in coefficients.

After homogenizing and taking real parts on
the unit sphere, we get
$
 P=abs(ell)^2 W+E, quad
   norm(E)_infinity<=epsilon exp(C d log d)
$
where $ell$ now denotes the homogenization and
$W$ is real homogeneous of degree $d-2$ or zero.
Its norm is at most $exp(C d log d)$.
Orthogonality gives
$
      integral abs(ell)^2 W^2=-integral E W .
$
Since $abs(ell)<=d^C$ there, the lower bound
for the squared integral of $P$ proves (4).

#pagebreak()
= The normal of a root graph

Over any disk with $abs(z)<2$ avoiding the
discriminant, take the holomorphic roots
$lambda_i (z)$ of $Q$ and set
$
  m_i=(1,-lambda_i',z lambda_i'-lambda_i), \
               a_i=m_i dot m_i .
$
By differentiation along the graph and
Euler's identity,
$
 grad P(lambda_i,z,1)=Q_t (lambda_i,z) m_i, \
                 H(lambda_i,z)=Q_t (lambda_i,z)^2 a_i .     quad (5)
$
Writing $lambda=lambda_i$, $a=a_i$, put
$b=(1+z^2)lambda'-z lambda$. We have
$
    a'=2b lambda'', quad
     (1+z^2)a=1+z^2+lambda^2+b^2 .                         quad (6)
$
In particular $a$ cannot vanish identically.
Otherwise $lambda''=0$ identically or $b=0$
identically. In the first case $lambda$ is
affine with a null normal, impossible by (4)
on a fixed disk of inverse polynomial radius. To use
this on an arbitrary smaller disk, note that
an affine identity for a root continues as
a polynomial identity, and the root bound at
$0,1$ gives polynomial coefficient bounds.
In the second case $1+z^2+lambda^2=0$, so
$A lambda+B=0$ and $R$ vanishes identically,
contrary to (3).

Consequently $res_t (Q,H)$ is a nonzero
polynomial in $z$. Indeed the product of
the expressions in (5) is not identically
zero on any such disk. Its degree and that
of $disc_t Q$ are $O(d^2)$ by the
determinant formulas.

#pagebreak()
= A disk with no vanishing normal square

Take $z_0 in [-1/2,1/2]$ at distance at least
$r=c_1 d^(-2)$ from the complex zeros of
$
                    R (disc_t Q) (res_t (Q,H)).
$
This is possible by the total degree bound
and deletion of real intervals, taking $c_1$
sufficiently small. Use the disk of radius
$r$ about $z_0$. Factoring $R$ and using
(3) gives
$
                abs(R(z_0))>=exp(-C d log d) .              quad (7)
$
In fact the maximum on the unit disk is at
most $(1+2/r)^(2d)$ times this value, and at
least the coefficient maximum. On the disk
of radius $3r/4$ all roots and their first
three derivatives are polynomially bounded
by (2) and Cauchy estimates.

We claim, on the disk of radius $r/4$,
$
                         abs(a_i)>=exp(-C d log d)           quad (8)
$
for all roots. Suppose instead that for one
root $abs(a_i)<=exp(-D)$ somewhere there, for
$D=C_* d log d$ with a sufficiently large
absolute $C_*$. By (5) the function $a_i$ is
nonzero throughout our disk. Harnack applied
to $log(d^C/abs(a_i))$ on the disk of radius
$3r/4$ gives $abs(a_i)<=exp(-c D)$ throughout
the disk of radius $r/2$. Cauchy gives the
same bound with reduced $c$ for $abs(a_i')$
on the disk of radius $r/3$.

All bounds in the rest of this step have
constants independent of $C_*$, provided it
is sufficiently large.

#pagebreak()
= Quantitative use of the shapes

With the notation in (6), the product
$b lambda''$ is at most $exp(-c D)$ in
modulus on the smaller disk. On the disk
of radius $r/8$ at least one of the two
factors is uniformly at most $exp(-c' D)$
in modulus. Indeed use circular means of
log moduli at radius $r/4$. One mean is
at most $-c''D$, and its log modulus has
upper bound $C log d$. Use the Poisson
upper bound and the lower bound for the
Poisson kernel on the half disk. Zero
factors cause no problem.

If it is $b$ that is small, (6) gives
$abs(1+z^2+lambda^2)<=exp(-c D)$ there.
At $z_0$ division on page three gives
$
 abs(A lambda+B)<=exp(C d log d-c D)
$
using the polynomial root bound. The identity
$
 R=(B+A lambda)(B-A lambda)+A^2 (1+z^2+lambda^2)
$
contradicts (7).

If $lambda''$ is small, take the affine
Taylor approximation $l(z)=a_0 z+b_0$ at
$z_0$. Its coefficients are polynomially
bounded and $abs(1+a_0^2+b_0^2)<=1/2$ by
the value of $a_i$ at $z_0$. On the disk
of radius $r/8$ the two root functions
$lambda,l$ differ by at most $exp(-c D)$.
Thus $abs(Q(l(z),z))<=exp(C d log d-c D)$.
Cauchy and translation from this disk cost at
most $exp(C' d log d)$ in coefficient size.
This contradicts (4), proving (8).

#pagebreak()
= The interaction between roots

We now control the gaps *without* a further
selection of scales. Use any $z$ with
$abs(z-z_0)<=r/8$ and put
$
     Delta=min_(i!=j) abs(lambda_i-lambda_j), quad
                          W=1+log^+ (1/Delta) .
$
All functions in the next equations use
this $z$. Each difference $g=lambda_i-lambda_j$
is nonvanishing holomorphic and has polynomial
upper bound on the disk of radius $r/2$.
The interior gradient bound for the positive
harmonic $log(d^C/abs(g))$ gives
$
               abs(g'/g)<=d^C W .
$
It follows from page five that
$
  abs(m_i dot m_j-a_i)<=d^C W abs(lambda_i-lambda_j).        quad (9)
$

Near $(lambda_i,z,1)$ write
$
   P(x,y,w)=product_j S_j (x,y,w), quad
                S_j=x-w lambda_j (y/w) .
$
This is the monic factorization by homogeneity.
At the point in question $grad S_j=m_j$ and
$
       nabla^2 S_i=-(1+z^2)lambda_i''
$
where $nabla^2$ denotes the Laplacian.
Apply the Laplacian to the product and divide
by the product of the nonvanishing factors.
Harmonicity gives the exact identity
$
  2 sum_(j!=i) frac(m_i dot m_j,lambda_i-lambda_j)
                           =(1+z^2) lambda_i'' .            quad (10)
$

#pagebreak()
= Summing across a cut

By (8) through (10),
$
 E_i=sum_(j!=i) frac(1,lambda_i-lambda_j), quad
             abs(E_i)<=exp(C d log d) W .                    quad (11)
$
Take a closest pair. Rotate their difference
to the positive real axis, or equivalently
choose a unit complex number $u$ so that
$overline(u)(lambda_p-lambda_q)=Delta$.
Let $I$ be the indices on the upper side
of a cut in $Re(overline(u) lambda_i)$ strictly
between the values at $p$ and $q$, avoiding
all values. Then
$
  Re sum_(i in I) u E_i
     = sum_(i in I,j in.not I) Re frac(u,lambda_i-lambda_j)
                                      >=1/Delta .             quad (12)
$
The internal terms cancel, all cross terms
have positive real part, and the closest pair
alone gives the right side. Thus
$
            1/Delta<=d exp(C d log d) (1+log^+(1/Delta)) .
$
Taking logarithms or bounding the last factor
by $C max(1,Delta^(-1/2))$ yields
$
                        Delta>=exp(-C d log d).              quad (13)
$
This holds throughout the disk of radius
$r/8$. In particular at each root
$
 abs(Q_t (lambda_i,z))>=exp(-C d^2 log d), \
 abs(H(lambda_i,z))>=exp(-C d^2 log d)                       quad (14)
$
by the product formula and (5), (8).
The individual derivative in (14) only
uses $d-1$ gaps even when many roots are
close together.

#pagebreak()
= From a root to a plane

For any complex $t$ and a nearest root
$lambda_i$ the other factors in $Q(t,z)$
have modulus at least $Delta/2$, by the
triangle inequality. If the nearest distance
is at least $exp(-C_3 d^2 log d)$ then
$
                abs(Q(t,z))>=exp(-C_4 d^2 log d)
$
by (13). Otherwise use (14) and the derivative
bound on page two to get the same estimate
for $abs(H(t,z))$, taking $C_3$ sufficiently
large before $C_4$. This holds uniformly
for $abs(z-z_0)<=r/8$.

Take
$
                 L y=frac(y_2-z_0 y_3,sqrt(1+z_0^2)) .
$
Suppose $norm(y)=1$, $abs(L y)<=c d^(-5)$.
If $abs(y_3)>=c_2 d^(-3)$, choose $c$ small
enough relative to $c_2,c_1$ to get
$abs(y_2/y_3-z_0)<=r/8$. Apply the preceding
bounds with $t=y_1/y_3$, $z=y_2/y_3$.
Homogenizing costs at most $exp(C d log d)$
since the degrees are $d,2d-2$.

In the remaining case $abs(y_3)<c_2 d^(-3)$,
also $abs(y_2)<=2 c_2 d^(-3)$. Take $c_2$
sufficiently small for (2) at $y/y_1$.
Since $abs(y_1)>=1/2$ this yields
$abs(P(y))>=2^(-d-1)$. This proves (1).
The width was obtained by avoiding the zeros
of univariate polynomials before estimating
the size of the pair.

#pagebreak()
= Consequences for the two tests

The restriction to the complex plane $L y=0$
has only the origin as a common affine zero
of $P,J$. Its intersection multiplicity is
$d(2d-2)$ by homogeneity and Bézout. For
$2<=d<=n^p$ with fixed $p>=1$, one can use
$2p$ in place of $p$ in the band of (10) of
the #ac since $n^(-8p)<=c d^(-5)$ for large
$n$. If $d^2 log n=o(E)$ we can require
$
       0<tau<=exp(-C'(d^2 log d+p log n)), \
                        log(1/tau)=o(E)
$
with sufficiently large $C'$. Then (1)
supplies that test. The approximation of
the actual normalized potential to tolerance
$tau^20$ in (9) there is still needed. The
theorem does not imply the separate inner
mode hypothesis (11) there.

There is also an improvement for the
discriminant in (1) of the #hp. Take
$f=(0,z_0,1)/sqrt(1+z_0^2)$. The roots of
$P(t e+f)$ are those at $z_0$ divided by
$sqrt(1+z_0^2)$. Thus (13) gives
$
             abs(disc_t P(t e+f))>=exp(-C d^3 log d) .
$
At $t=plus.minus ii$, the squared modulus
is $(1+z_0^2)^(-d) R(z_0)$ by the division
on page three. This is at least
$exp(-C d log d)$ by (7). No discriminant
lower bound was used to obtain (13).
