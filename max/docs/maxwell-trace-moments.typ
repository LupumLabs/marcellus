#set document(title: "Exact moments on the complex Coulomb fiber")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.0pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.2pt)
#let cd = "../proofs/Max/Hypotheses/PolyMax/ComplexDegree/"
#let degref = link("maxwell-trace-obstruction.typ")[complex degree theorem]
#let tr = math.op("Tr")
#let im = math.op("Im")
#let ii = math.upright("i")
#let per = math.op("per")
#let re = math.op("Re")
#let diag = math.op("diag")

= Exact moments on the complex Coulomb fiber

Let $n>=2$. Fix distinct real sites $p_i in RR^3$ with no three
collinear, no four coplanar and no triangle right-angled. At nonzero
complex strengths $a_i$ consider all lifts $z=(x,r)$ solving
$
 r_i^2=Q_(i)(x)=(x-p_i) dot (x-p_i) != 0, quad
 sum_i a_i (x-p_i)/r_i^3=0 . quad (1)
$
Here $x in CC^3$, the dot product is bilinear and
$norm(x)^2=sum_j abs(x_j)^2$. Call a fiber *full* if it has exactly
$D$ lifts, all simple (invertible full derivative), where
$
          8D=2^n (n-1) (9(n-1)(n-2)+16).
$
Write $tr_a f=sum_z f(z)$ on a full fiber. A physical lift has real
$x$ and every $r_i>0$.

*Example of the result.* With $r_(n+1)=r_1$, on every full fiber
$
 C(r)=product_(i=1)^n frac(r_i+r_(i+1),2r_i),
 quad tr_a C=2^(1-n) D . quad (2)
$
Each physical summand is real and at least one. The trace is
polynomial in $n$ even at arbitrary strength ratios and arbitrarily
close to geometric degeneracy.

The other summands can cancel the physical ones. We give a general
moment law and obstructions to discarding these cancellations.
The last two sections distinguish the Lean results from the
paper arguments. The polynomial physical count remains open.

#pagebreak()
= The moment law

Write $Z=(1,x,x dot x)$ and $r^alpha=product_i r_i^(alpha_i)$.
Take a homogeneous polynomial $P$ of degree $d>=0$ in five variables,
and integers $alpha_i$ with $2d+sum_i alpha_i=0$. Coefficients of $P$
can depend on the fixed sites. Put $b_i=max(0,-alpha_i)$.

*Theorem.* On all full fibers, $tr_a (P(Z) r^alpha)$ is one Laurent
polynomial in the strengths. Each exponent $beta$ with nonzero
coefficient satisfies
$
   sum_i beta_i=0, quad beta_i equiv alpha_i space (mod 2) . quad (3)
$
For every $lambda in RR_(>=0)^n$, put $u_i=b_i lambda_i$ and
write $u_((1)) >= u_((2)) >= u_((3))$ for the three largest entries,
padding by zero. Then
$
 beta dot lambda >=
 -max(frac(u_((1)),2),frac(u_((1))+u_((2))+u_((3)),3)). quad (4)
$

*Consequences.*
- If every $alpha_i>=-2$, the trace is independent of all
  strengths. It vanishes if any $alpha_i$ is odd.
  Indeed (4) for a single coordinate gives $beta_i>=-b_i/2$.
  When $b_i=2$, the putative exponent $-1$ has the wrong parity.
  Thus $beta_i>=0$ for all $i$ and (3) applies.
- If every $alpha_i>=-k$, the trace vanishes whenever more than
  $2k$ entries of $alpha$ are odd. In fact use (4) on the indicator
  of the negative entries of $beta$ to get $sum_i abs(beta_i)<=2k$.
  This controls the total degree of both the numerator and
  denominator of each individual Laurent monomial by $k$,
  regardless of $n$.

#pagebreak()
= Which lifts can lose a distance?

We need qualitative estimates for fixed sites. Assume
$0<abs(a_i)<=1$ and put
$
 R=max(1,norm(x),abs(x dot x)), quad s_i=abs(r_i)/sqrt(R),
 quad l_i=frac(a_i R^(3/2),r_i^3) .
$
The $s_i$ are bounded above and $sum l_i (x-p_i)=0$. Consider any
sequence of such lifts. Pass to subsequences so that all $s_i$
converge and let $I$ be the set with limit zero.

If $x$ tends to a site $p_j$, then $I={j}$. The other $l_i$ stay
bounded, so $norm(l_j (x-p_j))$ is bounded. Since
$abs(r_j)<=norm(x-p_j)$ this gives
$
             abs(a_j) <= O(1) s_j^2 . quad (5)
$

If $x$ tends to a finite point $Y$ off the sites, $I$ consists of
the sites with $Q_(i)(Y)=0$. There are at most three. Indeed four
such sites would make $Y$ real, by subtracting the equations
against the first and using affine independence. The columns
$Y-p_i$ for $i in I$ are independent over $CC$. One column is
nonzero. For two or three, dependence would put $Y$ in their
complex affine span by affine independence. The equal squared
distances there determine the ordinary real circumcenter
by the nonsingular real Gram matrix of their differences. Its
radius is positive.

Hence all $l_i$ stay bounded in the off-site case. Otherwise divide
them by their largest modulus and take limits, obtaining a nonzero
dependence supported on $I$. In particular
$
           abs(a_i) <= O(1) s_i^3 quad (i in I). quad (6)
$

#pagebreak()
= Infinity and uniformity

Suppose instead $rho=norm(x) -> infinity$. If
$abs(x dot x)/rho -> infinity$, then every $s_i -> 1$. In the
remaining case pass to a subsequence with
$
 x/rho -> X, quad (x dot x)/rho -> w,
 quad norm(X)=1, quad X dot X=0 .
$
Then $frac(Q_(i)(x),rho) -> w-2X dot p_i$. At most two of these limits
vanish. Three would make $X$ perpendicular to two independent real
vectors and hence a complex multiple of a real vector, impossible.
Here $R/rho$ stays bounded, so $abs(I)<=2$.

If the largest modulus of the $l_i$ is unbounded, normalize as on
the preceding page along a subsequence where it tends to infinity.
The resulting limit $mu$ is supported on $I$, has maximum modulus
one and satisfies
$
 sum_i mu_i=0, quad sum_i mu_i p_i in CC X .
$
Indeed the normalized coefficient sum times $rho$ is bounded by
the balance equation. Take a further limit of that scalar. Now two
nonzero entries would put a nonzero multiple of a real difference
in $CC X$. One nonzero entry alone cannot sum to zero. This proves
(6) also in the unbounded case.

It follows in particular that for each fixed array of sites there
is a constant $c>0$ with
$
         s_i >= c abs(a_i)^(1/2) quad "for every lift". quad (7)
$
Otherwise take a sequence violating successively smaller constants,
fixing the offending label. Its limiting $s_i$ vanishes, and the
subsequence alternatives (5) and (6) each contradict this.
All estimates apply to simultaneous changes of many strengths.

#pagebreak()
= A polynomial before taking parity

By the #degref, a nonempty Zariski open set of strengths gives full
fibers. In Lean this input is
#link(cd+"Generic/Discriminant.lean")[#raw("full_polynomial")]
with #link(cd+"Generic/Full.lean")[#raw("Full")], using inverse
distances. Choose a nonzero polynomial $Delta$ whose nonvanishing
ensures this and all $a_i!=0$. Write
$
   T(a)=tr_a (P(Z) r^alpha), quad
   m_i=floor(b_i/2), quad G(a)=a^m T(a) .
$
On $Delta!=0$, $T$ is holomorphic by the implicit function theorem.
There are precisely $D$ branches locally. Since $norm(Z)<=sqrt(3)R$,
homogeneity and (7) give
$
  abs(T(a)) <= C product_i (A/abs(a_i))^(b_i/2),
  quad A=max_i abs(a_i), quad (8)
$
by first dividing the strengths by $A$. This scaling leaves all
solutions and simplicity unchanged. Constants here can depend on
the sites, $P$ and $alpha$.

Fix a coordinate $i$ and all the other nonzero amplitudes so
$Delta$ is not identically zero on the line. Near every nonzero
exception the one-variable function $G$ is bounded. At zero
its growth is at most $O(abs(a_i)^(-1/2))$, so the Laurent
expansion has no negative powers there either. At infinity (8)
gives growth at most
$
 O(abs(a_i)^(m_i+sum_(j!=i)b_j/2)).
$
Consequently $G$ agrees on this line with a polynomial of
degree at most $L=sum_j b_j$, by the Cauchy estimates.

#pagebreak()
= Interpolation and the exponent bound

Take $L+1$ distinct nodes per coordinate so $Delta$ is nonzero
on their full Cartesian product. This is possible by avoiding
finitely many proper polynomial equations in the nodes.
Interpolate $G$ there in separate degrees at most $L$.
At any $a$ for which every grid mixing the nodes with the entries
of $a$ avoids the exceptions, iterate one-variable interpolation.
The result is $G(a)$. Such $a$ are dense, since the same grid shows
that none of the conditions is identically false.
Thus the polynomial agrees throughout $Delta!=0$ by continuity.

This agreement also gives $T=a^(-m) G$ at every full fiber of
nonzero strengths. Approximate it by inputs with $Delta!=0$.
The $D$ simple lifts continue locally, exhausting the approaching
fibers. Scaling all amplitudes leaves the trace fixed. Simultaneously
changing the sign of $a_i$ and $r_i$ preserves (1) and simplicity.
These identities on a dense open set prove (3) for the Laurent
polynomial by comparing coefficients.

Fix $lambda>=0$ entrywise and take $a_i=c_i t^(lambda_i)$,
$t -> 0^+$, with generic $0<abs(c_i)<1$. The fibers are full for
small $t$, by grouping terms of $Delta$ with equal powers of $t$.
Likewise the least exponent in $T$, if nonzero as a polynomial, has
nonzero leading coefficient. Along a subsequence, (5) or (6) bounds
each summand of the trace by $O(t^(-B))$, where $B$ is the maximum
in (4). Indeed after canceling the powers of $R$ only factors
$s_i^(-b_i)$ on $I$ can grow. There is one such factor at a site,
or at most three elsewhere. Choose common subsequences for the
finite list of $D$ lifts. The least exponent is therefore at least
$-B$. This proves the theorem.

#pagebreak()
= A projection and a pair identity

For $0<=k<=n$, let $B=binom(n,k)$ and $r_S=product_(i in S) r_i$.
Applying the moment law to the quotient of two products gives
$
             tr_a (r_S/r_T)=D bold(1)_(S=T)
             quad (abs(S)=abs(T)=k). quad (9)
$
Define a matrix on the full fiber by
$
             K(z,w)=sum_(abs(S)=k) frac(r_(S)(z),r_(S)(w)) .
$
Then $K^2=D K$ by (9), and $K/D$ is a projection of rank $B$
since its diagonal is constant $B/D$. In particular
$
            sum_(z,w) K(z,w) K(w,z) = D^2 B . quad (10)
$
For two physical lifts Cauchy–Schwarz gives
$K(z,w) K(w,z)>=B^2$. Write $M$ for the physical count. If
the other terms have nonnegative total real part, (10) gives
$M<= D/sqrt(B)$. More generally put
$
 E=sum_(z,w) max(0,-re(K(z,w) K(w,z))).
$
Then $M^2 B^2 <= D^2 B+ E$. At $k=floor(n/2)$ the first term
alone would save an exponential factor in the count.

There is a stronger conditional test. For any invertible diagonal
matrix $H$ on the fiber,
$
             M B <= D norm(H(K/D)H^(-1))_"op" . quad (11)
$
Indeed remove the diagonal phases by unitary conjugation so
$H$ has positive diagonal. On the physical principal block of
$H K H^(-1)$ each diagonal entry equals $B$. Opposite entries
have geometric mean at least $B$. Pair with the physical
indicator on both sides to get a sum at least $M^2 B$.

#pagebreak()
= More orthogonal sectors

For each subset $S$ with $n-abs(S)$ even choose a homogeneous
$P_S$ of degree $(n-abs(S))/2$. Set
$
        f_(S)(z)=frac(r_S P_(S)(Z),product_i r_i).
$
For $S!=T$ we have $tr_(a)(f_S f_T)=0$. For $S=T$ the trace is
independent of the nonzero strengths on the full locus. This holds
as well for products of two different choices of the polynomial
on the same subset. These assertions follow because the individual
exponents range from $-2$ to $0$ and odd exponents occur exactly
on the symmetric difference.

For a generalization, let $h>=1$ be integral. Use
$
      f_(S)(z)=frac(r_S P_(S)(Z),(product_i r_i)^h),
      quad deg P_S=(n h-abs(S))/2
$
whenever this is a nonnegative integer. Then $tr_(a)(f_S f_T)=0$
as soon as the symmetric difference has size greater than $4h$,
regardless of the two polynomials. Thus the trace pairing connects
only nearby subsets even at spatial degrees of order $n h$.

These pairings are complex bilinear. For real data complex
conjugation permutes all lifts. On the real vector space of
functions $f$ with $f(overline(z))=overline(f(z))$, the form
$tr_(a)(f^2)$ has signature equal to the number of *all* real lifts.
Each real lift contributes one positive entry. Each conjugate pair
contributes $2(u^2-v^2)$ for $f(z)=u+ii v$. Even when two sectors
are orthogonal, the restriction to either can have both signs.
Replacing the square by a modulus square supplies positivity but
does not give the holomorphic trace in (9).

#pagebreak()
= A permanent in the trace

Let $A$ be any real nonnegative doubly stochastic $n times n$
matrix. Put
$
   H_(A)(r)=product_(i=1)^n frac(sum_j A_(i j) r_j,r_i) .
$
On the physical sheet $H_A>=1$ by weighted arithmetic-geometric
mean in each row and the column sums. On every full fiber
$
    tr_a H_A=D per(A), quad
    per(A)=sum_(sigma in S_n) product_i A_(i,sigma(i)). quad (12)
$
Indeed each choice of an output label in each row gives exponents
equal to the occupation counts minus one. Since the least possible
exponent is $-1$, all exponents must be zero for a nonzero trace.
These are exactly the permutations.

For the average of the identity and a single cyclic permutation,
only the two uniform choices of labels are permutations. This
proves (2). For $A_(i j)=1/n$ the permanent is $n!/n^n$.
The same formulas hold after any prescribed changes of signs of
the $r_i$, by (3). The trace of $H_A^2$ is also independent of the
strengths since no exponent falls below $-2$. Terms that survive
have even occupation counts among the $2n$ choices. Their
individual traces need not be equal.

For comparison the determinant of
$diag(r)^(-1) A diag(r)$ is identically $det A$, and the
characteristic polynomial equals that of $A$. Such a
conjugation alone loses the dependence on the signs. Formula (12)
uses the product of the row sums.

#pagebreak()
= Opposite signs and nonreal lifts

The failures of positivity can already be seen for two sites
at $0$ and $(1,0,0)$. Take positive strengths with
$s=sqrt(a_1/a_2)>1$. All lifts are axial by the force balance,
so write $x=(t,0,0)$ and
$
 r_1=epsilon_1 t, quad r_2=epsilon_2 (t-1),
 quad epsilon_1, epsilon_2 in {1,-1}.
$
With $w=r_1/r_2$ the equation becomes
$w^2=-epsilon_1 epsilon_2 s^2$. Each of $s,-s,ii s,-ii s$
occurs twice. All eight solutions are simple. The scalar equation
has a simple root in $t$, and the transverse derivative is the
nonzero scalar $a_1/r_1^3+a_2/r_2^3$ in each direction.
If this scalar vanished, the balance would force the second
coefficient to vanish too.

Here $C=(2+w+1/w)/4$. The value on the physical lift at $w=s$
tends to infinity. The term at $w=-s$ is negative and unbounded
in magnitude. Squaring removes all negative real terms while
keeping $tr_a C^2=3D/8$ by direct expansion. On the nonreal lifts
$
      re(C^2)=frac(4-(s-1/s)^2,16),
$
which tends to negative infinity.

The next page gives an obstruction at every fixed number of sites,
including to any fixed convex combination of cyclic orderings.
It uses a true physical root approaching a site, and requires no
complex branch asymptotics for the other lifts.

#pagebreak()
= A disappearing charge

Keep *any* sites as on page one and any label $j$. Take positive
strengths $b_i$ for the remaining sites such that their field $G$
at $p_j$ is nonzero. This is an open dense condition. At strength
$a_j=epsilon^2$ put $x=p_j+epsilon v$. The field equation for
$epsilon>0$ is
$
            v/norm(v)^3 + G(p_j+epsilon v)=0.
$
At zero there is a nonzero solution with $v/norm(v)^3=-G(p_j)$.
The derivative in $v$ has eigenvalues $1,1,-2$ times
$norm(v)^(-3)$. The implicit function theorem gives a simple
physical lift with $r_j$ asymptotic to $epsilon norm(v(0))$.
All other radii tend to positive limits.

Choose the $b_i$ so the polynomial $Delta$ on this strength line
is not identically zero. This too is an open dense condition, since
at least one coefficient polynomial in the remaining strengths is
nonzero. Hence for all sufficiently small positive $epsilon$ the
fibers are full. Fix a doubly stochastic $A$ with $A_(i i)>0$ for
every $i$ and $A_(j j)<1$. Every numerator in $H_A$ tends to a
positive limit, so $H_A$ grows as a positive constant times
$1/epsilon$.

Thus for the cyclic products, even averaged in *any* convex
combination over orderings, the physical contribution is unbounded
at fixed $n$ while their traces stay fixed. For the squares, the
real contributions are all nonnegative and their sum diverges,
while the total trace stays fixed for each ordering. The nonreal
terms necessarily have unbounded negative drift.

#pagebreak()
= The pair test also needs localization

For $n>=3$ choose the previous strengths so that there is in
addition a persistent simple physical root of the remaining
array off all the original sites. To see that an open set works,
start with two unequal remaining positive charges. Their unique
physical root is interior to their segment and simple, by the
same calculation as on page ten. No third site is collinear.
Add the other remaining sites at sufficiently small positive
strengths and apply the implicit function theorem. The conditions
on $b$ from page eleven can still be imposed.

Let $z$ be this continuing lift, $w$ the lift approaching $p_j$.
For every $1<=k<n$, the terms of $K(z,w)$ from subsets containing
$j$ are of order $1/epsilon$, with positive leading constants.
In $K(w,z)$ the subsets omitting $j$ have positive limiting
values. Thus even one pair in (10) has unbounded positive
contribution. The negative drift $E$ diverges. The spectral
radius of the physical principal block also diverges, as seen
from this two by two submatrix, so (11) admits no uniform upper
bound on its right side.

These examples concern a defect of a global unweighted
comparison. They give a bounded number of forced physical roots.
In particular they leave open separate estimates on spatial
regions, comparisons that discard a controlled number of lifts
near the sites and tests with coefficients adapted to the
strengths. The polynomial identity (2) alone does not bound the
number of physical summands.

#pagebreak()
= A positive comparison on a single fiber

A pointwise margin on *one* fiber suffices for a different use of
the identity. Let $E$ be a collection of edges forming disjoint
paths on the labels. The number of edges is $m$. Put
$
 u_e=r_i/r_j, quad c_e=(u_e+u_e^(-1))/2
              quad (e={i,j}).
$
Write $im$ for imaginary part. For one full fiber define
$
 A=max(1,max_z (max_(e in E) (-re c_e)_+ +
                         sum_(e in E) abs(im c_e))).
$
Take the inner maximum to be zero on the empty set.

*Proposition.* The physical count on this fiber satisfies
$
 M <= D (1+1/A)^(-m) <= D exp(-2m/(1+2A)). quad (13)
$
In particular this saves a superpolynomial factor if
$m/(A log n) -> infinity$. No hypothesis on any other fiber
is needed.

*Proof.* For arbitrary edge coefficients $t_e$ we have
$
 tr_a product_(e in E) (1+t_e c_e)=D . quad (14)
$
In any nonconstant term of the expansion, the selected edges
contain a path component with two endpoints. Each of these
labels has an odd exponent, and no exponent is below $-2$.
Apply (3) and (4).

Choose $t_e=1/A$. Each factor has real part at least the sum
of the absolute imaginary parts of all factors. If the sum vanishes
the product is real and nonnegative. Otherwise $abs(op("arg") w)<=
abs(im w)/(re w)$ bounds the sum of the absolute arguments by one.
The product has nonnegative real part on the *whole* complex fiber.
Each physical $c_e>=1$ and (14) gives the first bound.
Use $log(1+b)>=2b/(2+b)$ for $b>=0$ for the second.

#pagebreak()
= Variants of the comparison

For the same paths, a bound for $A$ uses only magnitudes.
Writing $v_i=log abs(r_i)$ we have
$
 abs(im c_e)<= sinh abs(v_i-v_j), quad
 abs(re c_e)<= cosh abs(v_i-v_j).
$
Consequently
$
 A<=1+2 max_z sum_(e={i,j} in E) sinh abs(v_i-v_j).
$
Use the ordering from #link("maxwell-annulus.typ")[the annulus
argument], page four, and its $n-1$ consecutive edges. On any lift
the path crosses each sublevel of $v$ at most $C n^(2/3)$ times.
Put $H=max_z frac(max_i abs(r_i),min_j abs(r_j))$. For $H>1$, convexity
bounds $sinh y$ by $y sinh(log H)/(log H)$ for $0<=y<=log H$.
Integrating the crossing count yields
$
          A <= 1 + 2 C n^(2/3) sinh(log H).
$
For $H=1$ we already have $A=1$. This illustrates (13) when
$H$ is small, though obtaining such bounds for all lifts can be
restrictive. A single small radius can cost a great deal.

Another choice uses a directed forest with $c_e=r_i/r_j$ on
an edge from $i$ to $j$. Require that each label is a denominator
at most once. Again (14) holds since a nonempty subforest has a
leaf and no pole order exceeds one. For arbitrary $0<=t_e<=1$
assume that on every lift
$
  max_e t_e (-re c_e)_+ <=1/4, quad sum_e t_e abs(im c_e)<=1/4.
$
In any physical region where $sum_e t_e min(1,c_e)>=L$,
the physical count is at most $D exp(-L/2)$. This follows by
the same argument with $log(1+t_e c_e)>=t_e min(1,c_e)/2$.
Here one can choose the orientation to avoid a small denominator.

#pagebreak()
= Testing angles instead of distance ratios

A different condition involves the size of complex unit directions.
On a full fiber put
$
 B=max_(z,i) frac(norm(x-p_i)^2,abs(Q_(i)(x))) >=1 .
$
This quantity is one at every real position, in the sense that
each fraction there is one. It measures approach to a complex null
direction. It places no direct restriction on the absolute size
of any distance root.

*Angular comparison.* For absolute constants $c>0$ and $n_0$,
every full fiber with $n>=n_0$ satisfies
$
                  M <= D exp(-c n^(1/3)/B) . quad (15)
$
For example $B<=n^(1/3-delta)$, with fixed $delta>0$, gives a
superpolynomial saving. The hypothesis concerns all complex lifts
in the tested fiber.

For an edge $e={i,j}$ now use
$
 c_e=frac((x-p_i) dot (x-p_j),r_i r_j).
$
The numerator is linear in $Z$. For a matching of labels we again
have (14) since every nonconstant term uses some odd exponents
and none below $-1$. In particular any choice of signs of the
edge coefficients is allowed.

For complex $x$ define
$
 v(x,p)=frac(x-p,sqrt((x-p) dot (x-p)))
$
using the root with positive real part, or positive imaginary part
in a tie. Assign value zero for vanishing denominator. Write
$v_i=v(x,p_i)$. At every lift $c_e=plus.minus v_i dot v_j$,
$abs(c_e)<=B$ and $v_i dot v_i=1$. Thus
$
 abs(im c_e)<=abs(1-v_i dot v_j)<=norm(v_i-v_j)^2/2 .
$

#pagebreak()
= One matching for all directions

There is an ordering of the sites crossing each of the following
sets at most $C n^(2/3)$ times. Use any real or imaginary coordinate
of $v(x,p)$, at any $x in CC^3$, and test if it is below any
threshold. Indeed the formula for this test in the three real
coordinates of $p$ is semialgebraic of bounded complexity, by
real quantifier elimination. For any $l$ tests there are $O(l^3)$
membership patterns by the polynomial sign-condition bound.
The low-crossing construction on
#link("maxwell-annulus.typ")[page four of the annulus note]
applies unchanged. Its proof there gives the theorem references.

Take the matching of $m=floor(n/2)$ consecutive disjoint pairs.
Integrate crossings in each coordinate over the interval
$[-sqrt(B),sqrt(B)]$. Summing and using the diameter bound gives
$
 sum_(e={i,j}) norm(v_i-v_j) <= C n^(2/3) sqrt(B), quad
 sum_e abs(im c_e)<= C n^(2/3) B .
$
For physical lifts the same argument uses $B=1$ locally, and
$1-c_e=norm(v_i-v_j)^2/2$. In particular
$
               sum_e c_e >= m-C n^(2/3) >= m/2
$
for all sufficiently large $n$. Take all $t_e=t=c_0/(B n^(2/3))$
in (14) with a sufficiently small absolute $c_0>0$. As on page
thirteen the product then has positive real part everywhere.
On physical lifts $abs(c_e)<=1$ and $t<=1/4$, so
$
 sum_e log(1+t c_e)>=sum_(e)(t c_e-t^2)>=m t/4 .
$
This proves (15). The test addresses the loss from a small radius
near a real site. A vanishing complex squared distance away from
that site can still make $B$ arbitrarily large.

#pagebreak()
= Which complex points can occur together?

The angular bound leaves a genuine obstacle. For fixed sites let
$X$ be the complex manifold of all $(x,r)$ satisfying just the
distance equations of (1) with $r_i!=0$. In the following,
real strengths may have either sign.

*Simultaneous density.* Let $m,k>=0$, $b=2m+k>=1$, and
$3b+1<=n$. Prescribe $m$ arbitrary points of $X$ and $k$ real
points of $X$. In any respective open neighborhoods, with real
neighborhoods for the last $k$ points, there are lifts from one
common full fiber with nonzero real strengths. In particular the
$k$ real points may be physical, or have any prescribed distance
signs. Distinct target neighborhoods can be chosen arbitrarily
small.

One may even fix any $n-(3b+1)$ strength coordinates outside a
proper real algebraic exception in those coordinates. The
exception is independent of the target points.

Here is the geometry used in the proof. The manifold $X$ is a
connected finite covering of the complement of the $n$ quadrics
$Q_i=0$ in $CC^3$. The complement is path connected by using
complex lines and avoiding finitely many points. Each quadric
is irreducible, since the rank-three quadratic part cannot be a
product of linear forms. The quadrics are distinct, and each has
a smooth point outside the others. Indeed the vertex is its only
singularity and the other quadrics cut proper closed subsets.
A small loop in a transverse complex disk there changes exactly
one sign. Connecting these loops to a common basepoint proves
transitivity on the signs and hence connectedness.

This argument also gives local holomorphic coordinates $x$ in
which the real locus near any real point is the ordinary real
slice. Conjugation of all coordinates of a lift is written
$z mapsto overline(z)$.

#pagebreak()
= A nonzero minor from one real root

For $z in X$ write $U(z)$ for the three by $n$ matrix with
columns $(x-p_i)/r_i^3$. Stack $b$ such matrices at independent
points of $X$. Reserve $3b+1$ free strength coordinates. We will
show that some minor on $3b$ of them is invertible at a tuple
having a common strength vector with $Delta!=0$.

Activate just two reserved labels, with unequal positive strengths.
The calculation on page ten supplies a simple physical root
interior to their segment. Its location can be chosen anywhere
in the open segment except the midpoint by adjusting the ratio.
Use $b$ copies at this same position, keeping the two active
distance signs positive. The inactive distance signs can be
chosen independently in every copy. All lifts are simple since
the extra distances are nonzero and only the two active labels
contribute to the spatial derivative. Other sites are off the
line by assumption.

Use one active column and all $3b-1$ reserved inactive columns.
The determinant is multilinear in the sign variables indexed by
an inactive reserved label and a block. Assign two inactive
columns to the first block, three each to the rest. The coefficient
of the product of these assigned signs is, up to sign, the
product of the associated three by three determinants, with
the active column necessarily in the first block.

The first determinant is nonzero. Its vanishing would put the
root in the plane of the one active and two assigned sites,
forcing both active sites into this plane. Each remaining
triple of sites spans a plane not containing the active line.
Choose the root location also off these finitely many planes.
The coefficient is nonzero, so some sign assignment has nonzero
minor by independence of the multilinear characters of a cube.

#pagebreak()
= From the minor to real inputs

Keep these signs at the auxiliary tuple. Continue all $b$ simple
lifts to a common nearby strength vector with $Delta!=0$,
retaining the nonzero minor. This gives the required witness.

On $X^b$, call the minor $J$. Solve the stacked equations for its
$3b$ strengths, using the other $n-3b$ strengths $y$ as free
variables. Denote the result by $a(z_1,...,z_b,y)$. On $J!=0$
this is holomorphic. For $d=deg Delta$ the function
$
    W=J^(d+1) Delta(a)
$
extends holomorphically to $X^b times CC^(n-3b)$ by Cramer's rule.
It vanishes wherever $J=0$ and is nonzero at the witness.
The free coordinates $y$ include all strengths one may wish to fix.
Since $W$ is polynomial in $y$, fixing those coordinates generically
still leaves a nonzero function. Indeed evaluate the other variables
at the witness to obtain a nonzero polynomial in the fixed entries.
Its zero set on real inputs is proper.

Now restrict the first $2m$ points to pairs $(z,overline(z))$,
the remaining $k$ points to the real locus and the remaining free
strength coordinates to real numbers. On no open part of this
slice can $W$ vanish identically. In local coordinates near a
conjugate pair the slice has the form $(u+ii v,u-ii v)$ with
$u,v$ real triples. This is an invertible complex linear change of
variables applied to a real slice. Thus vanishing on an open part
implies holomorphic vanishing by the power series there, then
global vanishing by connectedness. This contradicts the witness
or its specialization above.

Choose a point with $W!=0$ in the prescribed neighborhoods.
The solved strengths are real by uniqueness, since conjugation
permutes the stacked equations. The factor $Delta$ guarantees
a full fiber. This proves simultaneous density.

#pagebreak()
= A pointwise obstruction

Let $H$ be holomorphic on $X$. If $re H$ has a common lower bound
on every lift at every full real signed input, then $H$ is constant
for $n>=7$.

Indeed take $m=1$, $k=0$ in simultaneous density. Continuity
extends the lower bound to all of $X$. Thus $exp(-H)$ is bounded
there. On the preimage of any complex affine line through a
basepoint of the cover it is constant on each connected component.
The line loses only finitely many points. Complete the finite
cover at them and at infinity, then use removability and the
maximum principle on the resulting compact Riemann surfaces.
Explicitly, a cycle of the covering around a puncture gives the
map $zeta mapsto zeta^j$ on a punctured disk for its cycle length
$j$, and we add its center. Since all line directions occur at
every point, the differential of $H$ vanishes. Use connectedness
once more.

*Menus of tests.* Fix $m$ nonconstant holomorphic functions on
$X$ and any $L>0$. If $6m+3k+1<=n$, a single full real input
can have a lift with real part below $-L$ for each test, while
also having $k$ physical roots in any prescribed disjoint real
balls off the sites. Choose the first $m$ neighborhoods where
the successive violations hold. They may be disjoint, including
when a test is repeated, because each strict violation holds on
a nonempty open set. Use simultaneous density.

Thus even choosing from such a fixed menu *after* seeing the input
cannot always restore a uniform pointwise lower bound. The tests
may depend on the sites and on the generically fixed strengths
of page seventeen. The result leaves room for bounds on sums
with cancellation, for arbitrary dependence on the other strengths
and for tests valid only under extra geometric or sign restrictions.


#pagebreak()
= What Lean checks

Import #link(cd+"Moments.lean")[#raw("ComplexDegree.Moments")].
Fix sites as on page one. A maximizing parameter has as many simple
lifts as any complex strength vector at those sites. A full fiber
qualifies. Lean sums over the simple lifts only. In the trace
identities all strengths must be nonzero.

For every entire homogeneous $P$ of degree $2n$ in the signed
radii, #link(cd+"Moments/Law.lean")[the trace law] proves that
$
  sum_z frac(P(r(z)),product_i r_(i)(z)^2)
$
is independent of the maximizing parameter. It is unchanged if
any fixed signs are reversed in the summand. The proof varies one
strength at a time. After multiplying the trace by that strength,
the possible pole is removable. The odd part grows at most as
an inverse square root, so the extension vanishes at zero.
A maximum principle over concentric circles then compares all
strengths with comparable ones. Liouville finishes the argument.

#link(cd+"Moments/Permanent.lean")[The permanent identity] (12)
allows arbitrary complex matrices. #link(cd+"Moments/Cycle.lean")[The cyclic identity]
(2) holds for every ordering. #link(cd+"Moments/Physical.lean")[The physical comparison]
adds the sum of negative real parts in magnitude to the signed
total. #link(cd+"Moments/Cancellation.lean")[The obstruction] uses
one strength $k^6$ and all others one. For large positive integers
$k$ the fibers are full, the physical count is exactly $n-1$, and
the negative part diverges uniformly over orderings, even for
$C^2$. Only nonreal positions can cause the latter divergence.

The full Laurent and spatial law, the matrix and angular estimates,
and simultaneous density here remain paper arguments.

#pagebreak()
= Path weights chosen on one fiber

#link(cd+"Moments/Edges.lean")[The path trace] (14) is checked for
nonzero complex strengths. For nonzero *real* strengths Lean
checks #link(cd+"Moments/Margin.lean")[the count] (13), including
the maximum defining $A$ and its use in the margin inequality.
It takes a cyclic ordering of the labels and any proper subset
of its edges. This covers disjoint paths, including a path through
all sites with its closing edge omitted.

Here $c_e=(r_i/r_j + r_j/r_i)/2$ as on page thirteen.
Choose real $t_e>=0$ after inspecting the lifts. Impose the linear
inequalities
$
  sum_(j in E) t_j abs(im c_(j)(z)) <=
    pi/2 (1+t_e re c_(e)(z))
      quad (e in E, z " any lift").
$
Then
$
      M product_(e in E)(1+t_e) <= D .
$
Indeed, the same #link(cd+"Moments/Phase.lean")[phase estimate]
works up to $pi/2$. Zero factors are allowed. One may maximize
$sum_e log(1+t_e)$ under these constraints. The objective is concave
and the feasible set is convex. The constraints involve every lift,
so even evaluating a candidate can be expensive.

For a path of $n-1$ edges, $t_e=1$ would already give a cubic
bound. More generally, for $0<=t_e<=1$,
$
   M <= frac(D,2^(n-1)) exp(sum_e frac(1-t_e,1+t_e)).
$
This follows from $log x<=x-1$ at $x=2/(1+t_e)$.
A logarithmic sum would give a polynomial bound. There is a
#link("maxwell-path-tests.typ")[uniform obstruction] on full integer
fibers. The possibility on fibers attaining the maximum stays open.
