#set document(title: "Independent field responses at fixed Coulomb equilibria")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Independent strength responses

Fix $N>=1$ distinct sites $p_i in RR^3$, and write
$
  B_i(x)=(x-p_i)/norm(x-p_i)^3, quad F_q(x)=sum_i q_i B_i(x).
$
Let $E$ consist of $M>=1$ distinct isolated zeros of $F_q$ off the
sites, with arbitrary real strengths. Let $r$ be the rank of the
$3M times N$ matrix whose column $i$ stacks the vectors $B_i(x)$ for
$x in E$. Thus $r$ scalar field components at these roots can be set
independently by varying $r$ strengths. Take a nonsingular minor.
The same matrix describes infinitesimal and exact field changes.

*Theorem (paper proof).* With an absolute constant $C$,
$
  min(M,N) <= C r^6.
$
In particular, when $M>=N$, some fixed field coordinate can be
prescribed independently at $Omega(N^(1/6))$ distinct roots, by
retaining the most frequent coordinate among the rows of the minor.
The estimate also holds if $E$ consists of isolated points of the
common zero set of any family of strengths. Thus a subspace of
strengths of codimension $d$ has at most $C d^6$ isolated common roots
when $N>C d^6$. Indeed the subspace lies in the response kernel, so
$r<=d$. This leaves the unrestricted polynomial Maxwell question
open when $r$ is large.

== A second bound checked in Lean

In #raw("proofs/Max/Hypotheses/PolyMax/Pencil.lean"),
#raw("common_root_bound") bounds the number of isolated common roots
of a strength subspace of codimension $d$ by $16^(3+d)$. Apply this to
the kernel of the response matrix. Its common locus contains $E$ and
lies in every original zero set. Thus $M<=16^(3+r)$.
#raw("sparse_response") checks the corresponding interpolation conclusion
for roots of one field.

For this bound take $d$ unit charges forming a basis in the quotient.
At a common root all $B_i$ are the prescribed linear combinations $P_i$
of these basis forces. Give each basis site one inverse-cube variable,
so $P_i$ has degree at most two. Write $R_i=norm(x-p_i)^2$ and
$D_i=(x-p_i) dot P_i$. Impose
$
  R_i D_i^2=1, quad R_i P_i=D_i (x-p_i).
$
Near a physical lift each $D_i$ stays positive, recovering $B_i=P_i$
and the unique lift. Summing squared residuals gives degree at most 16.
The polynomial bound on the following pages uses a different argument.

#pagebreak()
= From small rank to lines and circles

The $M times N$ matrix $A$ with entries $R_i(x)^(-2)$ has rank
$s<=binom(r+1,2)$. Indeed the entries are squared norms of the
three-component blocks. Express each column of the response matrix
in a fixed basis. Its squared block norms are linear combinations
of the pairwise inner products of the basis blocks, with coefficients
independent of $x$.

Choose $s$ pivot columns of $A$, indexed by $J$. In each identity
$R_i^(-2)=sum_(j in J)c_(i j) R_j^(-2)$ clear denominators. The resulting
polynomials in $x$ have degree at most $4s$. Their common complex zero set
contains $E$ and has at most $(4s)^3$ irreducible components by affine
Bézout. Here and below, when imposing many equations of degree at most
$D>=1$ in three variables, this bound follows by tracking the sum of
$deg(X) D^(dim X)$ over components. Each hypersurface retains a component
or cuts it into lower-dimensional pieces of total degree at most
$D deg(X)$ by the projective Bézout theorem applied to the closures.

== How many distinct distance functions survive?

Fix an irreducible component $X$ containing a sample. In its function
field let $G$ be the complex span of $R_j^(-2)$ for $j in J$. All
$R_i^(-2)$ belong to $G$ since no denominator vanishes at the sample.
Let $V$ be the span of $1,x_1,x_2,x_3,sum x_j^2$ restricted to $X$.
In the projective space of $V$, consider the classes $[f]$ with
$1 in f^2 G$. This locus is closed. Indeed, for $g=dim G$, multiply a
basis of $G$ by $f^2$, writing the answers in a fixed basis of the span
of 1 and products $u v h$ with $u,v in V$ and $h in G$. These columns always have rank $g$ since
we work in a field. Append 1 as a column and set all minors of size $g+1$ to zero.
These equations have degree $2g$ in $f$.

The locus misses the hyperplane of functions vanishing at the sample,
since all elements of $G$ are regular there. It is therefore finite
by the projective dimension theorem. Now substitute
$f=sum_(k=1)^3(x_k-p_k)^2$ with *variable* site $p in CC^3$. The
minors become polynomials of degree at most $4s$ in $p$. On each
irreducible component where $f$ is not identically zero, the map to
$[f]$ on its domain has irreducible image in a finite set, hence is
constant. Another application of affine Bézout gives at most $(4s)^3$
distinct classes $[R_i]$ on $X$.

#pagebreak()
= Coexisting curves

We may assume $N>2(4s)^3$, since otherwise the theorem follows.
On each component meeting $E$, three sites give proportional squared
distances. Use the lift $L(x)=(1,x,norm(x)^2)$ with nondegenerate pairing
$
  ⟨ (a,u,b),(c,v,d) ⟩ = a d+b c-2 u dot v.
$
Then $R_i(x)=⟨ L(x),L(p_i) ⟩$. Three distinct real points
have independent lifts. For collinear points this follows by the
Vandermonde determinant along the line, and otherwise by affine
independence. The two proportionalities thus impose two independent
linear constraints on $L(x)$, with real coefficients by evaluation
at the sample. In ordinary space these give two planes, or one plane
and one sphere after elimination. Inconsistent equations are excluded
by the sample.

Components containing at most four samples together contribute
$O(s^3)$ points. Each remaining component is a whole complex
line or circle. Indeed the two constraints give a line or a nondegenerate
circle on real points, and its complexification is irreducible of
dimension one. A proper closed subset cannot be irreducible with
several points. Write $C$ for its real line or circle.

== Profiles on a curve

On $C$ use an affine line parameter or the rational circle parameter
$( (1-t^2)/(1+t^2), (2t)/(1+t^2) )$ in suitable coordinates. Put
$H=1$ or $1+t^2$, respectively. Both the displacement and squared
distance to any site have numerators of degree at most two over $H$,
since squared distance on a circle is affine in position. The squared distance
numerators $Q_i=H R_i$ are real nonnegative quadratics, possibly constant.
Distinct proportionality classes of these polynomials have disjoint
complex roots, by conjugacy and the even multiplicity of a real zero.

Consequently the functions $1/Q_i^2$, one per class, are independent
by their poles, with at most one constant left over. The rational
identities on $X$ give at most $s$ classes. For the three-dimensional
span $U$ of the lifts of $C$, a site class consists of equal projective
restrictions of $⟨ dot,L(p_i) ⟩$ to $U$. Its lifts lie in
the three-space $U^⊥ + RR L(p_i)$. Here orthogonality uses the displayed
pairing. Any three lifts from a class span that space.

#pagebreak()
= At most $s$ curves

Distinct curves have distinct lift spans. Indeed, suppose a real
point has lift in the span of three others. Its position is an affine
combination of theirs, and its squared norm is given by the same
combination of their squared norms. For a collinear triple the entire
line satisfies these constraints by quadratic interpolation. For a
noncollinear triple the second condition in their plane is the equation
of their circumcircle, since the affine interpolant is unique. For two distinct spans $U_1,U_2$ there is
at most one three-space containing both two-spaces $U_1^⊥,U_2^⊥$,
since their sum has dimension at least three.

Partition the sites by both curves at once. There are at most $s^2$
cells. Each cell with three or more sites spans a three-space containing
both orthogonal complements. Thus at least $N-2s^2$ sites have lifts
in a single three-space $B$. Every pair of curves gives the same $B$,
since the resulting sets overlap in at least $N-4s^2>=3$ sites. Hence, if
there are two or more curves, each $U$ contains $B^⊥$.

== Interchange samples and sites

The sites whose lifts belong to $B$ lie on a line or circle as above.
Choose one sample point $x$ per curve from its component. The functional
$⟨ L(x),dot ⟩$ on $B$ is nonzero since its value on any
of these sites is positive. Its projective class determines the curve,
since the inverse image of the functional's span under restriction
$RR^5 -> B^*$ is exactly $U$. The kernel of restriction is $B^⊥$.
Thus these sample points have pairwise nonproportional squared distance
profiles on the site line or circle.

If there were $s+1$ curves, their rows in $A$ would be dependent.
Restrict this dependence to the sites in $B$, omitting at most one
parameter point at infinity. Cancel the common $H^2$ and clear
denominators. A polynomial of degree at most $4s$ vanishes at no fewer than
$N-2s^2-1>4s$ distinct parameters. This gives an identity,
contradicting independence by disjoint poles. Thus there are at most
$s$ curves.

It remains to count roots on one such curve in terms of $r$, since $s$
can be of order $r^2$. On the next page we prove a bound of $O(r^4)$
per curve. Adding the earlier components gives
$
  M=O(s^3+s r^4)=O(r^6).
$

#pagebreak()
= Oscillation and the original rank

On a line or circle, grouping proportional profiles writes every field
component, after division by $sqrt(H)$, as a linear combination of
$
  t^a Q_j(t)^(-3/2), quad 0<=a<=2, quad 1<=j<=k,
$
where $k$ is the number of classes used. Work off the real poles.
We claim that $O(k^3)$ cuts suffice to leave intervals where every such
combination either vanishes identically or has at most $3k-1$ zeros.
Thus any family of combinations has at most $O(k^4)$ isolated common
zeros. On each interval use a member that does not vanish identically
if there is one.

Choose a maximal independent sublist of the generators on one pole-free
interval. This is a basis on every such interval. Indeed analytic
continuation around the finitely many complex zeros transports each
generator to the corresponding one up to sign, preserving independence
and span. The Wronskian of each initial sublist of length $m$ is
nonzero as an analytic function. This follows also by changing basis
to distinct Taylor orders, whose leading Wronskian coefficient contains
a nonzero Vandermonde determinant.

The derivative of order $b$ of a generator has denominator $Q_j^(3/2+b)$
and numerator of degree at most $2+b$, by differentiation. Give its
column the common denominator $Q_j^(3/2+m-1)$. The determinant numerator
then has degree $O(m^2)$. Cut at the real poles and the numerator zeros
of all initial Wronskians, giving $O(k^3)$ cuts. On each remaining
interval apply Rolle inductively, dividing by the first function and
differentiating. The new initial Wronskians are the old ones of length
one greater divided by the first function to that greater power, by
the product rule. This proves the claimed count, including cut points.

== Why only $r$ classes matter

If the curve has at most $r$ classes, use the count on each interval
for any field component in the family nonzero there as a function.
Where all vanish identically, no common root is isolated.

Otherwise take one site in each of $r+1$ classes. Some nontrivial
linear combination of these columns vanishes at every sample by rank.
It cannot vanish identically as a vector on any interval. Continue such
an identity toward a complex zero of one nonconstant $Q_j$ with nonzero
coefficient. Its numerator vector is $H(x(t)-p_j)$, a polynomial
vector of degree at most two that is not identically zero. At a double zero this gives a pole in some
coordinate. At a simple zero the half-integral power prevents holomorphic
extension, while every other term is holomorphic there. A lone constant
profile cannot cancel either. Applying the same count with $k=r+1$
finishes the proof, allowing one omitted point on a circle.
