#set document(title: "A factor of four for adaptive path tests")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.5pt, lang: "en")
#set par(leading: 0.75em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.2pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let m = base+"ComplexDegree/Moments/"
#let s = base+"Challenge/Sheets/"
#let tr = math.op("Tr")
#let re = math.op("Re")

= A factor of four for adaptive path tests

Fix $n>=2$ sites $p_0,...,p_(n-1)$ in general position as in the
#link("maxwell-trace-moments.typ")[moment law]. Write $z=(x,r)$ for
a lift with $r_i^2=(x-p_i) dot (x-p_i)!=0$ and
$sum_i q_i (x-p_i)/r_i^3=0$. On a full fiber there are
$
 D=2^n (n-1)(9(n-1)(n-2)+16)/8
$
such complex lifts, all simple. The physical ones have real
position and all $r_i>0$.

Choose a cyclic order and any proper subset $E$ of its edge
positions. For $n=2$ the same pair occurs twice.
For $e={i,j}$ use the symmetric ratio
$c_e=(r_i/r_j+r_j/r_i)/2$. Allow *every* multiaffine test
$
   H(z)=sum_(T subset.eq E) b_T product_(e in T)c_(e)(z),
   quad b_T in RR, quad b_emptyset=1 .
$
The #link(m+"Coefficients.lean")[trace] $tr_q H=D$ at nonzero
strengths follows by reflecting an endpoint in each nonconstant
monomial. On the real-position lifts all test values are real.

*The obstruction.* At these sites there are positive integer
strengths with full fibers for which every such $H$ nonnegative on the
real-position lifts obeys
$
      H(z)<=4+o(1)
$
on *every* real-position lift. The order, edge set and all
coefficients may depend on the fiber. The limit is along the
integer sequence on the next page at fixed sites. Nonreal
positions are unrestricted.

#pagebreak()
= An integer family with no small relations

Fix a label $o$ and a positive integer $h$. With
$d_i=(h+1)^i-1$ take integer strengths
$
   q_i=(k+d_i) cases(k^6 & "if" i=o,1 & "otherwise")
   quad (k=1,2,...).
$
For all large $k$ the following hold simultaneously.

- The complex fiber is full. Up to common scaling this is the
  #link(m+"Pencil.lean")[degree pencil] at parameter $1/k$, with
  target strengths $1+d_i$. Its exceptions form a finite set.
- All $sum_i a_i q_i$ with $a_i in {0,...,h}$ are distinct.
  At $k=1$ this is positional notation. Each equality between
  different words can thus hold at only finitely many $k$.
  See #link(s+"Pencil.lean")[the integer calculation].
- Every choice of strength signs has exactly $n-1$ physical
  roots, all regular. For each signing there is one near
  every site other than $p_o$ by
  #link(base+"Annulus/Dominant.lean")[dominance]. In particular
  there are $2^n dot (n-1)$ real-position lifts of the given input.

With integer sites these are members of the
#link(base+"Challenge/Sheets.lean")[restricted family] for the
polynomial question. Lean proves the
#link(s+"PathTests.lean")[integer obstruction] including the bound
of four with any prescribed positive error. The same obstruction
holds with any fixed nonnegative integer offsets $d_i$, even all
zero, if one drops the assertion about distinct sums.

#pagebreak()
= The scale at a weak site

Let $i!=o$. Label the real-position roots near $p_i$ by the
vertex signs $sigma in {1,-1}^n$ of the signed distances. They
are precisely the lifts there of the physical roots for strengths
$sigma_j q_j$. Write $x_sigma$ for their positions. At fixed $n$
all limits are uniform over this finite index set.

The #link(m+"Blowup.lean")[weak distance] satisfies
$
      k^3 norm(x_sigma-p_i) -> norm(p_i-p_o) .
$
Indeed $x_sigma -> p_i$. Divide all strengths by $k^7$.
The magnitude of the field omitting $i$ tends to
$1/norm(p_i-p_o)^2$. The omitted term must have that limiting
magnitude too. Its strength is asymptotic in magnitude to
$k^(-6)$, giving the formula.

Put $d_(a b)=norm(p_a-p_b)$ on this page only. For an edge
$e={a,b}$ define reference weights
$
   w_e=cases(
     k^3 d_(i j)/(2 d_(i o)) & e={i,j},
     (d_(i a)/d_(i b)+d_(i b)/d_(i a))/2 & i in.not e
   ).
$
Here an edge in the first case has its two distinct endpoints
$i,j$. Then $frac(c_(e)(z_sigma),w_e) -> sigma_a sigma_b$.
Every nonempty edge set contains at least one edge incident at
some $i!=o$. Thus each nonconstant monomial sees a weight
growing at least as fast as $k^3$ in at least one of these
#link(m+"Cube.lean")[local comparisons].

#pagebreak()
= Why adaptation does not defeat the estimate

Continue at one weak site. Let
$chi_(T)(sigma)=product_({a,b} in T) sigma_a sigma_b$.
These #link(m+"Characters.lean")[characters] are orthonormal
for the uniform average over vertex signs. Indeed, any one
retained edge sign can be flipped alone by reversing all vertex
signs along the arc between that edge and an omitted edge.

Set $B_T=b_T product_(e in T) w_e$ and
$
 F(sigma)=sum_T B_T chi_(T)(sigma), quad L=max_T abs(B_T).
$
The actual value $H(z_sigma)$ differs from $F(sigma)$ by at
most $eta_k L$, where $eta_k -> 0$ independently of the
coefficients. One can take the maximum over $sigma$ of the
sum of the absolute errors in the normalized monomials.

Positivity therefore gives $F>=-eta_k L$. Its mean is one.
By orthogonality
$
   abs(B_T) <= "mean" abs(F) <= 1+2 eta_k L .
$
For $eta_k<=1/4$ this forces $L<=2$. This
#link(m+"Stability.lean")[stability argument] prevents the test
from magnifying the small errors by adapting its coefficients.

In particular $H(z_sigma)=F(sigma)+o(1)$. Also $b_T=O(k^(-3))$
for every nonempty $T$, by applying the estimate at a weak
endpoint. The normalized test converges uniformly to one on every
#link(m+"Flat.lean")[bounded box] of complex edge values.

#pagebreak()
= What happens at the actual roots

The bounded-box conclusion alone does not cover these roots.
The ratios at a weak site grow without bound.

Average $F$ over the independent choices of signs on the edges
incident at $i$, holding the other edge signs fixed. At most two
edges are involved. The average cancels every monomial involving
either of them. On all the remaining nonconstant monomials
$w_e$ is independent of $k$ and $b_T -> 0$. Hence the average
is $1+o(1)$. Each of its at most four summands is bounded below
by $-o(1)$. Thus
$
                 H(z_sigma) <= 4+o(1).
$
Every real-position lift occurs near a weak site. Finitely many
orders and subsets suffice at fixed $n$, proving the uniform
#link(m+"Ceiling.lean")[ceiling].

*Consequence.* A comparison that bounds the count by $D/G$ using
a gain $H>=G$ at every physical lift and nonnegative real part
everywhere cannot guarantee a gain tending to infinity with $n$
on the whole restricted family. The obstruction persists for
convex mixtures of individually admissible tests. There is no
restriction here on signed mixtures that are only nonnegative
*after* combining different paths.

These examples have small physical counts. A proof for large
counts could first separate dominant arrays, use angular
quantities or allow cancellation between lifts. The related
#link("maxwell-trace-rigidity.typ")[sign-degree restriction]
instead concerns tests uniform over strengths. It does not give
this single-fiber conclusion.


#pagebreak()
= Sharpness on the real-position lifts

Take $n>=3$ and any cyclic order. Among the weak sites choose
$i$ closest to the dominant site $o$. Take the two edges $E$
at $i$. Define their weights at $i$ as on page 3,
$ w_({i,j})=k^3 norm(p_i-p_j)/(2 norm(p_i-p_o)). $
For each fixed $B>1$, eventually every real-position lift
satisfies $abs(c_e)<=B w_e$ for both edges. Indeed near $i$
the absolute ratio $abs(c_e)/w_e$ tends to one. Near the other
endpoint $j!=o$ it tends to
$
       norm(p_i-p_o)/norm(p_j-p_o) <= 1 .
$
Near any other weak site it tends to zero. These exhaust the
real-position lifts. See the
#link(m+"Closest.lean")[comparison across sites].

Thus a test with constant term one is
$
    H(z) = product_(e in E) (1 + frac(c_(e)(z),B w_e)) .
$
Each factor is nonnegative on every real-position lift.
At the physical root near $i$, both normalized ratios tend to
one, so $H -> (1+1/B)^2$. For any $epsilon>0$, first choose
$B$ close enough to one, then take $k$ large. The value exceeds
$4-epsilon$. This works
#link(m+"Sharp.lean")[for every order], including for the
#link(s+"PathTests.lean")[integer family] on page 2.

The ceiling is therefore sharp under the stated positivity
condition. This test exceeds one at every physical root. The
construction only proves a value approaching four at one root
and gives no sign guarantee at nonreal positions.
