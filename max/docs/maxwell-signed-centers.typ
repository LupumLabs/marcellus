#set document(title: "A signed obstruction at many Coulomb centers")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let pd = link("maxwell-positive-dispersion.typ")[positive dispersion argument]
#let ord = link("maxwell-order.typ")[field order bound]
#let ii = math.upright("i")
#let grad = math.nabla

= One exterior list at many weak centers

For positive exterior charges several
geometric tests give a detectable harmonic
moment at order $o(n)$. With arbitrary signs,
even comparable strengths on the exterior
list and polynomial margins for the whole
array allow failure at a linear number of
centers. The same list works at all of them.

Fix $B>=3$ and $0<alpha<=1/2$. Take sufficiently large odd
integers $m,M$ tending to infinity with
$
         n=m+M, quad m<=M, quad m/n -> alpha .
$
There are $n$ distinct sites of norm at most
one carrying nonzero real charges with
$max_i abs(q_i)=1$. Each choice of four
columns among
$
            (1,p_i,norm(p_i)^2), quad (0,0,1)
$
has least singular value at least $n^(-A)$
for some fixed $A=A(B)$. The middle entry
of the last column is a zero three-vector.

There is an exterior set $S$ of $m$ sites
with $1/8<=abs(q_i)<=1$ on $S$, including
a strongest site. All other charges are at
most $e^(-n^2)$ in magnitude. We give the
moment failure and the real equilibria next.
These are paper constructions.

#pagebreak()
= Moment failure at real starts

Write $d=(m-1)/2$ and
$
 V_(T)(x)=sum_(i in T) frac(q_i,norm(x-p_i)), quad
 F_(T)(x)=-grad V_(T)(x).
$
At each weak label $j$ outside $S$ there is
a regular equilibrium $x_j$ of the whole
array with
$
   norm(x_j-p_j)=exp(-n^2/2+O_(B)(n log n)).
$
The $M$ equilibria are distinct. At *either*
$y=p_j$ or $y=x_j$, and for $T=S$ or $T$ all
labels other than $j$, put
$
     D_i=norm(p_i-y), quad b_i=frac(p_i-y,D_i^2).
$
For every fixed $0<delta<1$, all sufficiently
large $n$ and $0<=k<=(1-delta)d$,
$
 sup_(z dot z=0, norm(z)=1)
 abs(sum_(i in T) frac(q_i,D_i) (z dot b_i)^k)
                         <=exp(-c n log n),                 quad (1)
$
where $c>0$ can depend on $alpha,B,delta$.
The corresponding ordinary Taylor coefficients
have the same bound with a change of $c$.

Multiplying the inverse sites by any
$0<R<=1$ only strengthens (1). Thus the
moment hypothesis on page two of the #sl
can fail for $E=epsilon n log(n+2)$ with any
fixed $epsilon>0$, simultaneously at all the
weak sites.

In addition, zero is an isolated equilibrium
of the whole array of field order $d-1$.
At zero no label is deleted.

#pagebreak()
= Positions and margins

For $t>=1$ put
$
  a(t)=2(t,t^2,0), quad p(t)=frac(a(t),norm(a(t))^2),
                    quad D(t)=norm(p(t)).
$
Use the $m$ Chebyshev extrema on $[1,2]$
as strong parameters, in decreasing order
$
     t_j=frac(3+cos(pi j/(m-1)),2), quad 0<=j<m.
$
Use the $M$ analogous parameters on
$[n^B,2n^B]$, multiplying the formula with
$m$ changed to $M$ by $n^B$. The two lists
are indexed separately. Within and between
them distinct parameters differ by at least
$c_0 n^(-2)$ with absolute $c_0>0$, by the
cosine difference formula.

Multiplying a finite column by $4(t^2+t^4)$
gives
$
                  (4(t^2+t^4),2t,2t^2,0,1).
$
Drop the identically zero coordinate. For
four finite columns the absolute determinant
is $16$ times the absolute Vandermonde times
the sum of the four parameters. For three
finite columns and the last column it is
$16$ times the absolute Vandermonde of the
three parameters, times their product and
their sum. Indeed, subtract the quadratic
part of the first row. The powers are then
$0,1,2,4$ or, after factoring out the parameters
in the second calculation, $0,1,3$.
Each alternant is the Vandermonde times the
sum by degree and leading coefficient.

#pagebreak()
= Strengths and cancellations

Returning to the original columns costs at
most $C n^(16B)$ in the determinant. The
other singular values are bounded above by
an absolute constant. Thus one can take
$A=16B+20$ for large $n$. In particular
the sites have inverse polynomial gaps,
also seen from
$
  norm(p(t)-p(s))=frac(norm(a(t)-a(s)),norm(a(t)) norm(a(s))).
$

On either list let $lambda_j=(-1)^j$ with
the two endpoint weights halved. Put
$
  H=max_(j in S) D(t_j) abs(lambda_j), quad
  q_j=cases(
      D(t_j) lambda_j/H & "on the strong list",
      e^(-n^2) D(t_j) lambda_j & "on the weak list".
  )
$
The strong lower bound follows from
$frac(D(2),2 D(1))>1/8$. On the weak list
$D(t_j)$ lies between fixed positive
multiples of $n^(-2B)$.

For either list of size $l$ on $[U,2U]$,
$
 sum_j lambda_j t_j^k=0 quad (0<=k<l-1),
$
$
 J_(l)(U)=sum_j lambda_j t_j^(l-1)
                 =(l-1)2^(3-2l) U^(l-1).                 quad (2)
$
Indeed the endpoint-weighted cosine sums
with the alternating sign vanish on frequencies
zero through $l-2$ by the geometric sum on the
doubled grid. Frequency $l-1$ gives $l-1$.
The top cosine coefficient of the power is
$2^(3-2l) U^(l-1)$ by the binomial formula.

#pagebreak()
= The leading term at zero

For a real unit vector $omega$ write
$
 Z_(k)(omega,a)=norm(a)^k P_(k)(frac(omega dot a,norm(a)))
$
with the Legendre normalization $P_(k)(1)=1$.
The degree $k$ term of $V_(S)(r omega)$ is
$
      frac(r^k,H) sum_(j in S) lambda_j Z_(k)(omega,a(t_j)).
$
This follows from the Legendre generating
function and inversion. Also
$
    Z_(k)(omega,a)=integral ((omega+ii v) dot a)^k dif v     quad (3)
$
for uniform probability on the transverse
unit circle. The right side is zonal harmonic
of degree $k$ with value one at $a=omega$.
It is a polynomial of degree at most $2k$
in $t$ for $a=a(t)$.

Thus (2) kills all orders below $d$, and
the leading term is
$
      L r^d P_(d)(omega_2), quad L=2^d J_(m)(1)/H>0.          quad (4)
$
Only the quadratic term of $a(t)$ enters
the highest power. The weak list has the
same cancellation up to its corresponding
order $(M-1)/2>=d$, with positive leading
coefficient. In particular no cancellation
of (4) is possible between lists.

The gradient of the leading solid harmonic
is nonzero on the unit sphere. The radial
derivative suffices away from zeros of
$P_d$, and these zeros are simple and interior,
so the angular derivative suffices there.
Compactness and the higher Taylor terms now
give isolation at zero and the stated field
order, in the convention of the #ord.


#pagebreak()
= A lower bound for the background force

At a weak site $p_j=r omega$ we have
$r$ comparable to $n^(-2B)$ and
$omega_2=1-O(n^(-2B))$. By the polynomial
Markov inequality and $abs(P_d)<=1$ on
$[-1,1]$, $P_(d)(omega_2)>=1/2$ for large $n$.
We must compare the higher terms to (4)
even though $L$ can be exponentially small.

Write $h_k$ for the complete homogeneous
symmetric polynomial of degree $k$ on the
strong nodes. Then
$
       sum_(j in S) lambda_j t_j^(m-1+k)=J_(m)(1) h_k,
       quad 0<=h_k<=(2m)^k.
$
Indeed $sum_j lambda_j/(1-t_j z)$ has
numerator $J_(m)(1) z^(m-1)$ over the common
denominator by (2). Expand the reciprocal
product. The bound follows by including
ordered products.

In (3) the coefficient of $t^(2l-b)$ in
$Z_(l)(omega,a(t))$ has modulus at most
$2^l binom(l,b)$ for $0<=b<=l$, since each
coordinate of $omega+ii v$ has modulus at
most one. At $l=d+k$, $k>=1$, only $b<=2k$
can survive summation. The absolute degree
$l$ coefficient of $V_(S)(r omega)$ divided
by $L$ is therefore at most
$
   2^k sum_(b=0)^(min(l,2k)) binom(l,b) (2m)^(2k-b)
                                       <= (C n)^(2k).
$
For $k<=d$ use $binom(l,b)<=m^b$ and for
$k>d$ use $binom(l,b)<=2^(2k)$.

#pagebreak()
= A simple root beside each weak pole

The radial derivative from all higher terms
in units of $d L r^(d-1)$ is bounded by
$
                 sum_(k>=1) (1+k)((C n)^2 r)^k=o(1).
$
Since $L>=e^(-C n)$ by (2), it follows that
$
       norm(F_(S)(p_j))>=exp(-C_B n log n).
$
Every other weak site contributes
$exp(-n^2+O_(B)(log n))$ at most by the
site gaps. Denote the field excluding $j$
by $G$ and write $g=norm(G(p_j))$. Thus
$g>=exp(-C_B n log n)$ after changing the
constant. Both $G$ and its first derivatives
are bounded by fixed powers of $n$ on a ball
of half the minimum site gap about $p_j$.

Set $rho=sqrt(abs(q_j)/g)$, $e=G(p_j)/g$
and $sigma=q_j/abs(q_j)$. At $p_j+rho Y$
the full field divided by $g$ is
$
               e+sigma frac(Y,norm(Y)^3)+o(1)
$
in $C^1$ on $1/2<norm(Y)<2$. Indeed
$rho=exp(-n^2/2+O_(B)(n log n))$ and the
error costs at most $rho n^(C_B)/g$.
The displayed main part has a zero at
$-sigma e$ with derivative having eigenvalues
$sigma,sigma,-2sigma$. On a sufficiently
small fixed closed ball around this zero
the map subtracting the field divided by
$g$ times the inverse of that fixed derivative
is a contraction into the ball, uniformly by
rotation. This proves existence and regularity,
and the balls at the different poles are
disjoint in physical space.

#pagebreak()
= Small coefficients after translation

It remains to check (1) also at the displaced
points. The strong potential has a holomorphic
extension to a fixed polydisk about zero with
bound $C n$, by the fixed positive distances
of those sites and the square root branch
positive at zero. Its Taylor expansion starts
at degree $d$. On any polydisk of radius
$C_0 n^(-2B)$ at zero, with $C_0$ fixed, this
gives the bound
$
                   C n (C_1 n^(-2B))^d
$
for large $n$. Indeed Cauchy estimates on
the fixed polydisk give geometric bounds on
the coefficients and the number of monomials
per degree is quadratic.

Choose $C_0$ large so that every indicated
$y$ has a polydisk of radius $n^(-2B)$
inside this one. Taylor coefficients at $y$
of order $k$ therefore have upper bound
$
               C n C_1^d n^(-2B(d-k)).
$
For the other weak charges use polydisks of
a sufficiently small fixed multiple of the
minimum site gap, again extending from the
positive square roots there. Their contribution
to any coefficient through degree $d$ has
bound $exp(-n^2+O_(B)(n log n))$.

For a null unit $z$ the coefficient at $s^k$
of $V_(T)(y+s z)$ is
$
             2^(-k) binom(2k,k)
             sum_(i in T) frac(q_i,D_i) (z dot b_i)^k.
$
This follows by expanding the reciprocal
square root with its quadratic term in $s$
absent. The multiplier is at least one and
summing ordinary coefficients costs only a
quadratic factor. This proves (1).

#pagebreak()
= Scope of the obstruction

In the notation of the #pd the $M$ weak
labels are within $O(n^(-2B))$ of every
one of the displayed real starts. For any
fixed positive exponent defining a polynomial
strength floor, the nearest site above the
floor stays at distance bounded below.
Thus a linear number of weak sites in a small
ball can be tested against the *same* strong
exterior without obtaining the desired
moment. The strong list has no small charges,
but has both signs.

For $x_j$ the field of the nearest pole itself
cancels the background. Its higher derivatives
need not be small. For instance its first
field derivative has norm comparable to
$abs(q_j) rho^(-3)$, which grows exponentially.
The estimate at $x_j$ concerns lists omitting
that pole. The high-order equilibrium at zero
is a separate statement with all poles present.

This is an obstruction to a uniform local
moment test, including at actual real
solutions. It gives a linear population of
distinct regular solutions. It does not
give an exponential lower bound for the
number of equilibria. Nor does it contradict
the #sl, whose moment hypothesis is an
input.
