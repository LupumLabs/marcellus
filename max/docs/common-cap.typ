#set document(title: "Common caps at half radius")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.64em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Common caps at half radius

*Theorem.* Let $mu,nu$ be finite nonnegative measures on $[-1,b]$ with
$0<=b<=1$ and combined mass one. Either measure can be zero. For an
integer $D>=1$ and the Legendre polynomials with $P_j (1)=1$, suppose
$
  mu(P_j) + 2^(-j) nu(P_j) = 0 quad (1<=j<=D).
$
Then $D(1-b)<2^143$. In particular, for $theta=arccos b$,
$D theta^2=O(1)$. The constant is deliberately loose. The result
applies to physical radii 1 and $1/2$. It gives no uniform constant
as the inner radius approaches one.

The proof uses the inner gap to find a Taylor coefficient of moderate
order. A power of a Fejér kernel then suppresses the outer support.
Both the kernel and its product with a local approximation must
reproduce the moments of the same positive outer measure.

== The inequality from positive completion

Write $w(dif x)=dif x/2$ on $[-1,1]$ and use its $L^2$ norm. Put
$
  f = 1 - sum_(j=0)^D (2j+1) 2^(-j) nu(P_j) P_j .
$
Orthogonality gives $mu(g)=w(g f)$ for every polynomial of degree at
most $D$, including constants. We do not assume $f>=0$.

Take real polynomials $A,L$ with $deg A + deg L <= D$ (using degree
zero for the zero polynomial), $L>=0$ and $A<=s$ on $[-1,b]$. Only
the two tests $A L$ and $L$ need to fit the budget. We have
$
  w(A L f) = mu(A L) <= s mu(L) = s w(L f).
$
In fact the difference of the two squared norms below is
$2 w(A L f)-w((L f)^2) <= s^2-w((L f-s)^2)$. Hence
$
  norm(A)_2^2 <= s^2 + norm(A-L f)_2^2. quad (1)
$
An approximation to $L f$ that is small on the outer support must
therefore be small in norm. No division by the outer mass is needed.
Lean checks (1) in #raw("CommonCapLocalization") and the full theorem
in #raw("CommonCapHalf"), including the angular bound and the projection
of finite spherical rules in three dimensions. The proof below gives
the sine-vector version of the inner estimate.

== What the inner gap costs

Set $h=1-b$. First take $0<h<=2^(-64)$ and $n=ceil(4/sqrt(h))$.
Assume $D>=2n$, since otherwise $D h<10$. The polynomials
$e_j=sqrt(2j+1) P_j$ are orthonormal. Choose $p_0$ of norm one with
coefficients proportional to $sin((j+1) pi/(n+1))$ in this basis for
$0<=j<n$, zero elsewhere. The three-term recurrence gives zero diagonal
and adjacent entries $(j+1)/sqrt((2j+1)(2j+3))>=1/2$ for multiplication
by $x$. All chosen coefficients are positive. Replacing the entries
by $1/2$ gives the sine vector eigenvalue by the sine addition formula.
Thus $w(x p_0^2)>=cos(pi/(n+1))>=1-h/2$.

#pagebreak()
= From the interval to the pole

Put $Q=(x-b) p_0^2$. We have $nu(Q)<=0$, $w(Q)>=h/2$ and
$norm(Q)_2<=2n$ since $abs(P_j)<=1$ on the interval and
$sum_(j=0)^(n-1)(2j+1)=n^2$. In detail, for any polynomial $q$ of
degree below $n$, expansion in the $e_j$ and Cauchy–Schwarz give
$
  abs(q(x)) <= norm(q)_2 sqrt(sum_(j=0)^(n-1) (2j+1) P_j (x)^2)
    <= n norm(q)_2 quad (-1<=x<=1).
$
Apply this to $p_0$ and use $abs(x-b)<=2$ in the norm of $Q$.
On polynomials let $T P_j=2^(-j) P_j$. This preserves the constant
coefficient in the Legendre basis. Orthogonality and $deg Q<=2n-1$ give
$
  h/2 <= w(Q)-nu(Q)=w(f T^(-1) Q)
  <= norm(f)_infinity 2^(2n-1) 2n .
$
In particular $norm(f)_infinity>=2^(-5n)$, using $h>=16/n^2$.
Here the supremum is on the real interval.

== A coefficient of order at most a constant times n

For any polynomial $q$ of degree at most $d$ bounded by one on
$[-1,1]$, we have $abs(q(z))<=rho^d$ on and inside the ellipse
$abs(z-1)+abs(z+1)=rho+rho^(-1)$, $rho>1$. Indeed,
$u^d q((u+u^(-1))/2)$ extends to a polynomial bounded by one
on the unit circle. Apply the maximum principle at $abs(u)=1/rho$
and then inside the ellipse.

Every closed disk of radius $R=1/8$ centered on the interval is inside
the ellipse for $rho=7/4$, since $2+2R<rho+rho^(-1)$.
Consequently $abs(f)<=1+sum_(j>=0)(2j+1)(7/8)^j=121<128$ there.
Starting at a real maximizer of $abs(f)$, reach 1 in at most 64 steps
of length at most $R/4$ along the interval. If the previous disk of
radius $R/4$ had supremum $S$, the next disk of radius $R/2$ contains
it. Hadamard's three-circles theorem at the new center with radii
$R/4,R/2,R$ gives a new small-disk supremum at least $S^2/128$.
Thus, for $m=2^68 n$,
$
  max_(abs(t)<=R/4) abs(f(1-t)) >= 2^(-(5n+7)2^64) >= 2^(-m/2).
$
Here $t$ is complex. Write $f(1-t)=sum_j a_j t^j$, extending the
coefficients by zero. Cauchy's estimate gives $abs(a_j)<=128 R^(-j)$.
Some $i<=m$ has $abs(a_i)>=2^(-m)$, since otherwise the small-disk
supremum is at most $2 dot 2^(-m)+(128/3)4^(-m)<2^(-m/2)$ by summing
the two geometric bounds.

== Scale the Taylor polynomial to the actual gap

Take $N=2m$ and define
$
  p(1-t)=sum_(j=0)^N a_j t^j, quad
  M=max_(0<=j<=N) abs(a_j) h^j >= (h/2)^m .
$
This relative scale matters. The coefficient found above may contribute
very little on the missing interval. We will control the error and the
energy relative to the same $M$, even when $M$ is very small.

*Lean variant.* #raw("CommonCapInner") uses the sum of the first $n$
reproducing kernels at one. They are orthogonal for weight $1-x$.
This gives the weaker initial bound $2^(-8n)$, still sufficient for
$m=2^68 n$. #raw("CommonCapAnalytic") propagates smallness from the
pole by the maximum principle on successive annuli.

#pagebreak()
= A polynomial concentrated near the pole

For $x=cos alpha$, $0<=alpha<=pi$, put $t=1-x$ and
$J=ceil(8/sqrt(h))$. Use the polynomial
$
  H(x) = (sin(J alpha/2)/(J sin(alpha/2)))^2, quad H(1)=1,
  quad L=H^k, quad k=10N, quad A=p L .
$
Indeed $H$ is the squared modulus of the average of the first $J$
powers of $e^(i alpha)$, hence a cosine polynomial of degree at most
$J-1$ with $0<=H<=1$. Since $sin^2 (alpha/2)=t/2$,
$H<=h/(32t)$ for $t>0$. For $t<=h/256$ we have
$J alpha/2 <= 9 pi/(2 sqrt(512)) < 1$ by $sin u>=2u/pi$ on
$[0,pi/2]$. Thus $H>=1/2$ there by $sin u>=u-u^3/6$ for $0<=u<=1$.

*Outer support.* For $t>=h$, $abs(p)<= (N+1) M (t/h)^N$. Hence
$abs(A)<s$ there for $s=2^(-25N) M$, since $N+1<=2^N$ and $k=10N$.

*Approximation error.* When $0<=t<=R/2$, the Taylor tail is at most
$256(t/R)^(N+1)$. Multiplying by $L$ and splitting at $t=h$ bounds
the error by $256(h/R)^(N+1)$ since $k>=N+1$. For $t>=R/2$ bound
$f$ by 128 and each Taylor term by $128(2t/R)^N$. Then
$
  abs((f-p)L) <= 128(N+2) 2^N 32^(-k)
    (h/R)^N (h/t)^(k-N) <= 256 (h/R)^(N+1)
$
since $(h/t)^(k-N)<=h/t<=2h/R$ and $(N+2)2^N 32^(-k)<=1$.
In both cases
$
  abs(A-L f) <= 256 (8h)^(N+1) < s
$
since dividing the middle term by $M>=(h/2)^(N/2)$ gives at most
$2^(11+7N/2) h^(1+N/2) <= 2^(-53-57N/2)$.

*Energy near the pole.* Let $B$ be the supremum of $abs(p(1-t))$
on $[0,h/256]$. In the coordinate $z=512 t/h-1$ this interval
becomes $[-1,1]$. The circle $abs(t)=h$ maps into $abs(z)<=513$,
inside the ellipse for $rho=2048$. The polynomial bound on page two
and Cauchy's estimate imply $M<=2^(11N) B$. Rescaling the orthonormal
evaluation estimate from page two to this interval now gives
$
  norm(A)_2 >= 2^(-k) sqrt(h/512) B/(N+1)
  >= 2^(-23N) M > 2s ,
$
since $sqrt(h/512)>=1/(8n)>=2^(-N)$ and $N+1<=2^N$.
Thus (1) would give $4s^2<norm(A)_2^2<=2s^2$ whenever both tests fit.

*Degree count.* Necessarily $D<N+2k(J-1)$. Using $J-1<8/sqrt(h)$
and $N=2^69 n<=2^69 dot 5/sqrt(h)$ yields $D h<2^79$.
If $h>2^(-64)$ enlarge the allowed interval to $[-1,1-2^(-64)]$.
Then $D<2^143$ and $h<=1$. Finally $h=0$ is immediate, and
$1-cos theta>=2 theta^2/pi^2$ gives the angular claim.

*Lean variant.* The kernel uses $floor(8/sqrt(h))+1$ and the Chebyshev
recurrence. #raw("CommonCapKernel") takes the Cauchy circle of radius
$h/2$ with $rho=1024$, giving the same $2^(11N)$ factor.
#raw("CommonCapTaylor") bounds the global error by $512 (8h)^(N+1)$,
which still fits the budget $s$.
