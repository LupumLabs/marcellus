#set document(title: "Directional doubling and Coulomb counts under cancellation")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.98em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Counting Coulomb zeros under cancellation

For $N>=1$ distinct sites $p_i in RR^3$ with nonzero signed charges $q_i$, define off the sites
$
  d(x)=min_i norm(x-p_i), quad
  F(x)=sum_i q_i (x-p_i)/norm(x-p_i)^3, quad
  W_b (x,r)=max_(norm(h)<=r) abs(b dot F(x+h))
$
for $0<r<d(x)$ and real $b$. For $b!=0$ this maximum is positive.
Otherwise analyticity on the connected complement gives an identically
zero component, impossible near a site along $b$.

*Directional doubling.* For every $x,b$ and $0<r<=d(x)/8$,
$
  W_b (x,2r) <= 2^(16N) W_b (x,r). quad (1)
$
This includes arbitrarily small balls, with no separation or arithmetic
assumptions on the sites or charges. The linear order of the exponent
is necessary even on a line.

*Counting theorem (paper proof).* Fix $0<eta<=1/16$, put $R(x)=eta d(x)$,
and normalize each projection by its maximum on the ball. Write
$
  f_eta (x)=max_(norm(b)=1) frac(abs(b dot F(x)),W_b (x,R(x))).
$
The maxima defining $W_b$ and $f_eta$ vary continuously by compactness,
using $h=R(x) v$ with $norm(v)<=1$. The ratio is homogeneous of degree
zero in $b$, so $f_eta$ is unchanged by any fixed invertible linear
transformation of field values. For $0<tau<=1$, the number of connected
components of $f_eta<tau$ containing zeros is at most
$
  O(N (N log(2/eta)+log(1/tau))^3). quad (2)
$
In particular the same bound counts zeros in disjoint neighborhoods
with $f_eta>=tau$ on their boundaries, taking one per neighborhood.

*Regular roots.* With $0<kappa<=1$, the number of zeros satisfying
$
  R(x) norm(D F(x)^top b) >= kappa W_b (x,R(x)) quad "for every" b quad (3)
$
is $O(N (N log(2/eta)+log(1/kappa))^3)$. This permits both $eta$ and
$kappa$ as small as $exp(-N^k)$ at any fixed $k>0$. It allows components
of the field to differ in size by arbitrary factors. The count of roots
failing (3) at such scales remains open.

#pagebreak()
= Recovering moments from spherical values

Use probability area $sigma$ on the unit sphere. A complex direction
$z=u+ i v$ has real orthonormal parts, so $z dot z=0$ for the bilinear
dot product and $abs(z dot y)<=norm(y)$ for real $y$. Write
$
  Z_j (w,y)=norm(y)^j P_j (w dot y/norm(y)), quad norm(w)=1,
$
using the polynomial continuation at zero and the Legendre polynomial
with $P_j (1)=1$. Two identities transfer size estimates in both directions.
$
  Z_j (w,y)&="avg"_(v perp w, norm(v)=1) ((w+i v) dot y)^j, \
  (2j+1) integral Z_k (w,y)(z dot w)^j dif sigma(w)
    &=delta_(j k)(z dot y)^j. quad (4)
$
For the first, the circular average is homogeneous harmonic in $y$
because every direction is null. It is invariant about $w$ and equals
one at $w$. These properties characterize the zonal harmonic. Indeed the
Laplacian fixes successive coefficients of
$(y_1^2+y_2^2)^l y_3^(j-2l)$ in coordinates with $w=e_3$.
The #link("https://dlmf.nist.gov/18.12.E11")[Legendre generating function]
gives these same harmonic polynomials by expanding
$1/norm(w-y)$ around zero. The second identity follows from the
#link("https://dlmf.nist.gov/14.30.E9")[spherical harmonic addition theorem]
and orthogonality, since $(z dot w)^j$ lies in layer $j$.

== Interior and exterior expansions

Fix a center $a$ and reference radius $t>0$. Write $v_i=p_i-a$.
Suppose every site is either outer with $norm(v_i)>=8t$ or inner with
$norm(v_i)<=t/8$. Use the following weights and nodes for each family.
$
  &"outer" quad c_i=q_i/norm(v_i), quad y_i=t v_i/norm(v_i)^2, \
  &"inner" quad c_i=q_i/t, quad y_i=v_i/t.
$
For $1/2<=s<=2$, the potential at $a+s t w$ is the sum over both
families and $j>=0$ of
$
  s^j sum_("outer") c_i Z_j (w,y_i), quad
  s^(-j-1) sum_("inner") c_i Z_j (w,y_i).
$
This follows by factoring the larger distance out of each kernel.
With only outer sites one can use $0<=s<=2$.

#pagebreak()
= Why cancellations persist into the tail

Apply the source derivative $partial_b$, translating every site by the
same infinitesimal vector $b$ with $a,t$ fixed. It takes the potential
to $b dot F$. Apply it separately to each family's layer and moment
$
  H_j (w)=partial_b sum_i c_i Z_j (w,y_i), quad
  S_j (z)=partial_b sum_i c_i (z dot y_i)^j .
$
Keep the radial factors $s^j$ and $s^(-j-1)$ outside. The series
differentiate locally uniformly. In a small neighborhood the node
norms are below $1/4$, and differentiating the powers in (4) costs
at most a linear factor in $j$ and one lost power. By (4),
$
  norm(H_j)_infinity <= max_z abs(S_j (z)) <= (2j+1) norm(H_j)_2, quad (5)
$
where the norms use the unit sphere. At any fixed $z$ each summand
of $S_j$ is a derivative of $c_i lambda_i^j$ with $lambda_i=z dot y_i$.
For the forward shift $E$ the operator $(E-lambda_i)^2$ kills it,
including when $lambda_i=0$. Indeed applying one factor gives
$c_i (partial_b lambda_i) lambda_i^j$. The commuting product therefore
kills $S$. Pad with zero roots to length $M=2N$.

== An elementary recurrence estimate

For $B>=0$, $rho>0$, suppose $product_(i=1)^M (E-lambda_i)$ kills $S$, all
$abs(lambda_i)<=rho$, and $abs(S_j)<=B rho^j$ for $0<=j<M$. Then
$
  abs(S_j)<=2^(j+M) B rho^j quad (j>=0).
$
For $M=0$ the sequence vanishes. Otherwise
$T=(E-lambda_M)S$ has initial bound $2rho B$ in place of $B$ for
length $M-1$. Apply induction to $T$, then induction on $j$ in
$S_(j+1)=T_j+lambda_M S_j$. The two terms each cost at most
$2^(j+M) B rho^(j+1)$.

Take $B_0$ to be the maximum of $abs(S_j (z))$ over both families,
all directions and $0<=j<M$. Using $rho=1/8$ and $B=8^M B_0$ gives
$norm(H_j)_infinity<=16^M 4^(-j) B_0$. The sum of the absolute
values of all layers from $j=m$ onwards, including radial factors,
is bounded on the indicated range by
$
  8 dot 16^M 2^(-m) B_0. quad (6)
$

#pagebreak()
= Local growth and a common scale on a shell

At $a=x$, use only outer sites with $t<=d(x)/8$. For $0<r<=t$,
project $b dot F$ on the sphere of radius $r$ by (4). This gives
$abs(S_j (z))<= (2j+1)(t/r)^j W_b (x,r)$, since other layers drop out.
With $m=0$ in (6),
$
  W_b (x,2t) <= 2^(8M) (t/r)^(M-1) W_b (x,r). quad (7)
$
Taking $t=r$ gives (1). The argument also works around a zero of any
multiplicity, since neither estimate divides by the value at the center.

*Sharp order.* For $N>=2$ place sites at distinct positive heights
$h_i$ on the third axis. Choose charges with
$sum_i q_i h_i^(-j-1)=0$ for $1<=j<N$. The Vandermonde matrix in
$1/h_i$ shows the nullspace is a line, all entries of a nonzero
solution are nonzero, and the degree-$N$ moment survives. On small
spheres the first nonconstant potential term thus has degree $N$.
Its axial derivative is nonzero on the axis. Consequently
$
  frac(W_(e_3) (0,2r), W_(e_3) (0,r)) -> 2^(N-1).
$

== A finite derivative test

At a regular root $x$ put $R=R(x)$, $J=D F(x)$ and let $T_j$ be the
degree-$j$ Taylor term of $T(h)=J^(-1) F(x+R h)/R$ at zero. Define
$
  B(x)^2=sum_(j=1)^(2N-1) integral norm(T_j (w))^2 dif sigma(w).
$
For $L>=1$, the count with $B(x)<=L$ is
$O(N (N log(2/eta)+log L)^3)$. Indeed at reference radius $R$
each unit projection of $T$ has $B_0<=2M L$ by (5), with constant
term zero. By (6) its maximum on the unit ball is at most $2^(8M) L$.
This is (3) with $kappa=2^(-8M)/L$, by choosing the projection parallel
to $J^top b$. Conversely (3) gives $norm(T)<=1/kappa$ there, hence
$B(x)<=1/kappa$ by orthogonality.

== A quadratic form from the first layers

Use the $O(N)$ open boxes and shells of #raw("maxwell-conditioning.typ"),
page two. On a box centered at $a$, $norm(x-a)<=d(a)/10$, use
$t=d(a)/8$ with only outer sites. On a shell centered at $a$ put
$t=norm(x-a)$. Each inner site has $norm(v_i)<t/10$ and each outer
one $norm(v_i)>10t$, with fixed membership throughout the shell.

For each point $x$ on the piece define the symmetric matrix $G(t)$ by
$
  g_b (t)^2=b^top G(t)b=sum_("families") sum_(j=0)^(M-1) norm(H_j)_2^2.
$
This is quadratic in $b$. On the box $G$ is constant. On a shell each
outer layer scales as $t^j$, each inner one as $t^(-j-1)$, even after
source differentiation. Thus $G$ is a Laurent polynomial with powers
between $-2M$ and $2M$. From (5) we have
$B_0<=2M g_b$ and $g_b<=sqrt(2M) B_0$.

#pagebreak()
= Comparing the quadratic form to the local field

Write $W_b=W_b (x,R(x))$ and set $K=2^(2600M) eta^(-M)$. We claim
$
  K^(-1) W_b <= g_b (t) <= K W_b. quad (8)
$
For the first inequality the ball stays in the radial range of (6).
Indeed on a shell $d(x)<=t$ since $a$ is a site. On a box the
distance to $a$ stays below $d(a)/10+1.1d(a)/16<2t$.
Taking $m=0$ in (6) gives $W_b<=2^(8M) g_b$. In particular $G$
is positive definite.

*Separate the two powers.* Let $U$ be the largest absolute value of
$b dot F$ on the two spheres about $a$ of radii $t,2t$.
Write $P,Q$ for the outer and inner moments at one $j,z$, taking
absent terms to be zero. Projection by (4) bounds both
$
  abs(P+Q), quad abs(2^j P+2^(-j-1) Q)
$
by $(2j+1)U$. Since $2^j-2^(-j-1)>=2^(j-1)$,
$max(abs(P),abs(Q))<=4(2j+1)U$. Hence $g_b<=8M sqrt(2M) U$.
This argument permits exact cancellation between the two families on
the first sphere.

*Transport to the spheres.* Put $L=t$ on a shell and $L=d(a)$ on a
box. Any point of either sphere can be reached from $x$ along a
path of length at most $5L$ with $d>=3L/4$ throughout. On the shell
follow a short great circle arc and then a radial segment. On the
box take a straight segment in the closed ball about $a$ of radius
$d(a)/4$. The paths need only avoid sites.

At $x$ apply (7) with reference radius $d(x)/8$ and initial radius
$R(x)$ to bound the maximum on the ball of radius $L/64$ by
$2^(8M) eta^(-M) W_b$. Use at most 320 steps of length at most
$L/64$ on the path. The next such ball lies in the doubled one.
Each step costs at most $2^(8M)$ by (1). Thus
$U<=2^(2568M) eta^(-M) W_b$, proving (8).

#pagebreak()
= Counting with one polynomial inequality

Truncate each family's series for the vector field at $0<=j<m$,
obtaining $A$ on the piece. Every scalar projection has the same
truncation. Choose
$
  m=ceil(8M+log_2 (frac(8K,tau))), quad delta=frac(tau,2K).
$
By (6) and $B_0<=2M g_b$, for every $b$ we have
$abs(b dot (F-A))<=delta g_b/4$. Use the test
$
  A^top op("adj")(G) A < delta^2 det G. quad (9)
$
Indeed $G$ is positive definite, so (9) is equivalent to
$max_(norm(b)=1) abs(b dot A)/g_b<delta$ by Cauchy–Schwarz.
It accepts every zero. At every accepted point
$abs(b dot F)<=5 delta g_b/4 <= (5 tau/8) W_b$ by (8), hence
$f_eta<tau$. It even accepts every point with $f_eta<=tau/(4K^2)$.

== The degree cost

Choose one witness zero in each of any finite selection of distinct
components and assign each witness to one covering piece. On a box
$A$ is a polynomial of degree at most $m-1$ by homogeneity.
On an occupied shell choose the north pole to miss all assigned
directions and parametrize by
$
  x=a+t w, quad w=frac((2u,2v,u^2+v^2-1),D), quad D=1+u^2+v^2 .
$
The parameters range over a product of three open intervals.
Now $t^m D^m A$ has total degree at most $4m$, since every layer
has angular degree below $m$ and radial exponent in $[-m,m]$.
The matrix $t^(2m) G$ has degree at most $4m$. Clearing (9) by
$t^(6m) D^(2m)>0$ therefore gives a polynomial of degree at most
$16m$. The same bound suffices on a box.

Enclose the assigned parameters inside a bounded open box within
their domain. Each connected component passing the test maps into
one component of $f_eta<tau$. By #raw("box_component_bound") in
#raw("PolyMax/Components.lean") there are at most $(16m+6)^3$
assigned witnesses per piece. Summing over the cover proves (2).

#pagebreak()
= From the derivative to a separating sphere

Take a root satisfying (3). Write $J=D F(x)$ and $R=R(x)$.
Since $W_b>0$ for nonzero $b$, $J$ is invertible. The map
$
  T(h)=J^(-1) F(x+R h)/R
$
has $T(0)=0$, $D T(0)=I$, and $norm(T)<=1/kappa$ on the closed
unit ball by taking $b=J^(-top) e$ for each unit $e$ in (3).
By (4) and (5), each degree-$j$ layer of $e dot T$ on the unit
sphere is bounded by $(2j+1)/kappa$. Hence for $r=norm(h)<=1/2$,
$
  norm(T(h)-h) <= sum_(j>=2) (2j+1) r^j/kappa <= 14 r^2/kappa.
$
At $r=kappa/32$ it follows that $norm(T(h))>=kappa/64$.
Choose $e=frac(T(h),norm(T(h)))$ and $b=J^(-top) e$.
For $y=x+R h$ the ball of radius $R(y)$ lies in the ball of radius
$2R$ about $x$ by the Lipschitz property of $d$. Therefore
$
  abs(b dot F(y)) >= R kappa/64, quad
  W_b (y,R(y))<=2^(8M) W_b (x,R)<=2^(8M) R/kappa.
$
At $tau=2^(-8M) kappa^2/64$ the component through $x$ stays
inside this sphere. The same Taylor estimate excludes every other
zero inside. Applying (2) proves the regular count on page one.

== What cancellation can hide

The derivative test in #raw("maxwell-conditioning.typ") compares the
least singular value of $J$ to $S=sum_i abs(q_i)/norm(x-p_i)^3$.
Its bound has a better dependence on $N$ when this ratio has a fixed
positive lower bound. Condition (3) can hold even as this ratio and the ratio
$frac(R sigma_min (J), max_(norm(b)=1) W_b)$ both tend to zero.

Place unit charges at $plus.minus e_3$ and two distant pairs at
$plus.minus L e_1$, $plus.minus L e_2$ with respective charges
$L^(7/2)$ and $-L^(7/2)$ per site. At zero, $F=0$, $d=1$ for $L>1$,
$S=2+4 sqrt(L)$ and
$
  J=op("diag")(2-6 sqrt(L),2+6 sqrt(L),-4).
$
On the ball of radius $1/2$ the distant terms have second derivatives
$O(L^(-1/2))$ by scaling. Thus $norm(J^(-1) F(h)-h)<=C norm(h)^2$
there with absolute $C$. This implies (3) for $kappa=1/2$ and fixed
small $eta$, while $W_(e_1) (0,eta)$ grows at least as $3 eta sqrt(L)$
for large $L$ by Taylor expansion along the first axis.

#pagebreak()
= What doubling leaves open

Every regular root passes (3) on some sufficiently small ball for
any fixed $kappa<1$, by differentiability and invertibility. There is
no uniform choice of positive $eta,kappa$ even for four sites.

Take unit charges at $plus.minus e_1$ and charges of strength
$w in (0,1/2)$ at $plus.minus e_3$. At the origin the derivative is
$op("diag")(2w-4,2+2w,2-4w)$. For $abs(z)<1$,
$
  F(z e_3)=2z ((1+z^2)^(-3/2)-2w/(1-z^2)^2) e_3.
$
For fixed $eta$ the component $W_(e_3) (0,eta)$ stays bounded below
as $w$ increases to $1/2$, by evaluation at $z=eta$. Meanwhile
$eta norm(D F(0)^top e_3)->0$. Two other zeros on the axis tend to
zero since the bracket decreases strictly from positive to negative
on $0<z<1$ and its limit is negative at every fixed $z>0$.
They are regular near the limit by simplicity and continuity of
the transverse derivatives.

On the segment between them, $f_eta$ tends uniformly to zero. Indeed
the denominators have a uniform positive lower bound by continuity
and compactness over unit $b$ at the limiting configuration.
Thus all three roots can occupy a single counted component even
with (1) available. The obstruction persists locally after small
generic perturbations of the sites. The three simple roots continue
and stay connected inside the strict sublevel set by compactness.
One can avoid all distance ties at them by varying a third site
while imposing a chosen tie, as on page six of
#raw("polynomial-maxwell.typ").

== Formalization

#raw("PolyMax/Angular.lean") proves directional and norm doubling with
factor $2^(132N)$ for $4r<=d(x)$. The sharper factor $2^(16N)$ in (1)
uses the larger clearance $8r<=d(x)$ and remains a paper estimate.
#raw("PolyMax/Conditioned/Directional.lean") bounds the number of
roots passing a directional test by using the checked constant and
a local polynomial approximation. That argument does not require
the component estimate on page six. The general
#raw("box_component_bound") in #raw("PolyMax/Components.lean") accepts
a degree certificate and separated witnesses.
