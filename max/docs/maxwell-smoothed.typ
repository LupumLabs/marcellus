#set document(title: "Counting Coulomb equilibria after perturbing charges or sites")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12.5pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Perturbing only the positive charges

Fix $N>=2$ distinct sites $p_i$ in $RR^3$ and arbitrary positive
strengths $q_i$. Independently multiply each strength by a uniform
random variable $s_i$ on $[1,1+epsilon]$, where $0<epsilon<=1$.
Write $Z$ for the number of equilibria off the sites, allowing infinity.

*Theorem (paper proof).* Almost surely all equilibria are regular, and
$
  bb(E) Z <= C N (1+log(N/epsilon))^3 .
$
For every $0<delta<=1$, with probability at least $1-delta$,
$
  Z <= C N (1+log(N/(epsilon delta)))^3 .
$
Here and below $C$ denotes absolute constants that may change. The
estimates are uniform over the sites and the original strengths.
For one site there are no equilibria. Starting on page five we fix
the strengths, allow arbitrary signs and randomize the sites instead.
Pages fourteen onward give a linear expected count on all of space.

Let $r$ be the dimension of the affine span of the sites. Identify that
span isometrically with $RR^r$. Put $d_i (x)=norm(x-p_i)$ and
$
  F_s (x)=sum_i s_i q_i (x-p_i)/(d_i (x)^3), quad
  S_s (x)=sum_i (s_i q_i)/(d_i (x)^3).
$
Positivity puts every equilibrium in the span, since it is a weighted
average of the sites. The full field derivative preserves the span's
direction space and acts by $S_s (x)$ on its orthogonal complement.
This follows from the derivative of $v/norm(v)^3$, which is
$(I-3u u^top)/norm(v)^3$ with $u=v/norm(v)$.
In particular $norm(D F_s)<=2 S_s$.

== The small derivative estimate

For $0<kappa<=1$ let $Z_kappa$ count the equilibria with
$sigma_min (D F_s)<kappa S_s$, using the full derivative. We prove
$
  bb(E) Z_kappa <= C kappa N^(r+2) epsilon^(-r). quad (1)
$
The least singular value condition then holds already on the span.
The count of all other equilibria is at most
$C N(1+log(1/kappa))^3$ by the deterministic theorem in
#raw("maxwell-conditioning.typ"). Taking
$kappa=epsilon^r/N^(r+2)$ in (1) gives the expectation bound, since
$log(1/kappa)<=5 log(N/epsilon)$.
For the probability bound instead take
$kappa=c delta epsilon^r/N^(r+2)$ with an absolute $0<c<=1$ small
enough to give $bb(E) Z_kappa <= delta$. With probability at least
$1-delta$ this integer count vanishes. Sending $kappa$ to zero in (1)
also excludes singular equilibria almost surely.

#pagebreak()
= A determinant shared by two estimates

Use the $O(N)$ boxes and shells of #raw("maxwell-conditioning.typ").
Run that construction directly in the affine span, since its packing
bounds only improve in lower dimension.
Retain each box as one piece. Divide each shell into pieces
$T<=t<2T$ for dyadic $T$, where $a$ is its central site and
$t=norm(x-a)$. These subdivisions are temporary. We will sum their
costs separately for each shell.

Fix a piece. For a box centered at $a$ set $R_i=norm(p_i-a)$.
For a shell piece set $R_i=T$ on the inner group and
$R_i=norm(p_i-a)$ on the outer group. The cover gives
$
  0.9R_i <= d_i (x) <= 2.2R_i, quad
  1/12 <= beta_i (x) := (R_i/(d_i (x)))^3 <= 3/2 .
$
Indeed a box has radius at most one tenth the nearest site distance
from its center. On a shell the inner sites satisfy $norm(p_i-a)<t/10$
and the outer sites satisfy $norm(p_i-a)>10t$.
Set
$
  H=sum_i q_i/R_i^3, quad alpha_i=(q_i/R_i^3)/H, quad
  b_i=alpha_i (1,p_i-a) in RR^(r+1).
$
Thus $sum_i alpha_i=1$ and $S_s/H=sum_i alpha_i s_i beta_i$
lies between $1/12$ and $3$. Choose $r+1$ columns $b_i$ of largest
absolute determinant $Delta$, indexed by $J$. They span, since the
sites affinely span $RR^r$. In particular $Delta>0$.
By replacing one column at a time, Cramer's rule gives coordinates
of absolute value at most one for every $b_i$ in this basis.

== Solving for a subset of the charges

Subtract $x-a$ times the first row from the remaining rows of the
chosen matrix, and expand along the first row. Since $alpha_i<=1$,
some $r$-element subset $I$ of $J$ satisfies
$
  abs(det [alpha_i (x-p_i)]_(i in I)) >= Delta/(r+1).
$
The columns of the derivative of $F_s$ in these $r$ parameters are
$H beta_i alpha_i (x-p_i)$. For at least one such choice at every $x$,
$
  abs(det D_(s_I) F_s (x)) >= H^r Delta/((r+1) 12^r). quad (2)
$
This estimate is independent of the sampled multipliers. There are
only $r+1$ choices to consider per piece.

#pagebreak()
= Expected number in one piece

Let $E$ be the points in the piece at which some allowed choice of
multipliers makes the field zero. This is a Borel set, since the
parameter cube is compact and $F_s (x)$ is jointly continuous away
from the sites. We claim
$
  bb(E) [Z_kappa " in this piece"] <=
  C kappa epsilon^(-r) ("vol"_r (E))/Delta. quad (3)
$
Fix a choice $I$ and freeze all parameters outside $I$. On the open
set where the determinant in (2) is nonzero the linear equations
$F_s (x)=0$ have a unique smooth solution $s_I=phi(x)$. Here smoothness
refers to $x$ away from the sites, and the solved parameters may
initially take any real values. At a solution the chain rule gives
$
  abs(det D phi(x)) =
    (abs(det D_x F_s (x)))/(abs(det D_(s_I) F_s (x))).
$
Use derivatives in the span. At a counted point with (2) and the
solved multipliers in their cube, the numerator is at most
$2^(r-1) kappa S_s (x)^r$ by the singular value bounds. Hence
$
  abs(det D phi(x)) <= C kappa/Delta.
$
Integrate over the points satisfying these restrictions in the piece,
all in $E$. Change of variables with multiplicity shows that the
integral equals the integral over the parameter cube of the number of
such preimages. Dividing by $epsilon^r$ gives the conditional
expectation. Average over the frozen parameters and sum over the
$r+1$ choices to obtain (3).

== Details on multiplicity and measurability

On the regular locus of $phi$ take a countable cover by open sets
of injectivity from the inverse function theorem. Disjointify in order
and apply ordinary change of variables on the resulting Borel sets.
The critical values have measure zero. Indeed on a compact cube inside
the domain, subdivide into cubes of side $h$. In one meeting the
critical set, linearize at a critical point. Uniform continuity of the
derivative puts the image within $o(h)$ of a disk of radius $O(h)$
in a proper affine subspace. Summing volumes over $O(h^(-r))$ cubes
gives $o(1)$. Exhaust the domain by countably many compact cubes.

All counts used here are measurable. The sets of joint solutions with
the displayed restrictions are countable unions of compact sets, by
exhaustion of strict inequalities and the site complement. For at least
$k$ distinct solutions take $k$ copies sharing the parameters, impose
pairwise positive distances and project to parameter space. This still
gives a countable union of compact sets.

#pagebreak()
= The volume cancels the inverse determinant

For $x in E$ use a choice of multipliers realizing the equilibrium.
Its barycentric identity gives
$
  (1,x-a)=sum_i (s_i beta_i)/(S_s/H) b_i .
$
Every coefficient lies in $[0,36]$. In the chosen basis the coordinates
therefore have absolute value at most $36N$. The set
$
  K={lambda (1,x-a) : x in E, 1<=lambda<=2}
$
lies in the image of $[-72N,72N]^(r+1)$ under that basis. Integrating
first at fixed $lambda$ yields
$
  "vol"_r (E)<= "vol"_(r+1) (K)<= (144N)^(r+1) Delta. quad (4)
$
Together with (3) this gives at most
$C kappa epsilon^(-r) N^(r+1)$ per box. The lifting coordinate allows
the same determinant to control the possible locations and the
Jacobian, even for sites very close to a lower dimensional flat.

== Summing over all radii in a shell

A shell with no outer sites has no equilibria by convexity. Otherwise
put $B=max_(i " outer") alpha_i norm(p_i-a)>0$. If $E$ is nonempty,
the inner contribution to the barycentric average of $p_i-a$ has
norm at most $t/10$, since the barycentric weights sum to one.
The outer contribution has norm at most $36 N B$. Thus
$
  T/B <= 40 N. quad (5)
$
One chosen basis column has spatial part of norm at least $B/(r+1)$,
by expressing a column attaining $B$ in the basis. Every point of
$K$ has spatial norm at most $4T$. With the other basis coefficients
held fixed, this confines the selected coefficient to an interval of
length at most $8T(r+1)/B$. Thus the upper bound in (4) gains a factor
at most $T/(N B)$ by comparison with the full side length $144N$.

For the fixed shell write $A=sum_("inner") q_i$,
$L=sum_("outer") q_i/norm(p_i-a)^3$ and
$M=max_("outer") q_i/norm(p_i-a)^2$. Then $H=A/T^3+L$ and
$
  T/B = A/(M T^2)+ (L T)/M.
$
Over dyadic $T$ satisfying (5), the two positive terms sum to at most
$(4/3+2) 40 N$ by geometric series. The extra factors therefore sum
to an absolute constant. Each whole shell costs at most the same
order as one box. Summing over $O(N)$ covering pieces proves (1).

*Scope.* This is a paper proof for positive charges. Exceptional
deterministic choices, including degenerate isolated equilibria,
remain outside the probability conclusion.

#pagebreak()
#let oma = "https://github.com/lefttosolve2/open-math-agents/blob/main/"
#let prefix = "Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2."
#let resolved = oma + "reductions/" + prefix + "R1.lean"
#let sites = oma + "reductions/" + prefix + "R2.lean"
#let solved = oma + "proofs/" + prefix + "R2.H2.lean"

= Fixed signed charges at random sites

Take $N>=1$ fixed nonzero real strengths $q_i$, with no condition
on their signs, ratios or sum. Sample the sites $p_i$ independently
in the unit cube $[0,1]^3$, each with a probability density at most
$h^(-3)$ for some $0<h<=1$. The laws can differ. For instance each
site can be uniform in its own prescribed cube of side $h$.

*Theorem (paper proof).* Almost surely all equilibria are regular.
For $0<delta<=1$, outside an event of probability strictly below
$delta$, their total number $Z$ satisfies
$
           Z <= C N (1+log(N/(h delta)))^3 . quad (6)
$
In particular $bb(E) Z <= C' N (1+log(N/h))^3$ by taking
$delta=exp(-t)$ and integrating the tail for $t>=0$.
The same estimates hold with random strengths independent of
the sites, provided the strengths are almost surely nonzero.

In the uniform cube case suppose the probability of at least $k$
nondegenerate equilibria is at least $2^(-s)$, $s>=0$. Then
$
       k <= C N (1+s+log N)^3 <= C' (N+s+1)^4 . quad (7)
$
Indeed apply (6) with $h=1$ and $delta=2^(-s)$. The strict
exceptional probability allows an event of exactly that size.

== Comparison with a verified bound

The #link(sites)[Left to Solve reduction R2.H2.R2, hypothesis H2]
asks for exponent five. That bound was proved in Lean by
#link("https://github.com/lefttosolve2/open-math-agents/pull/193414")[cheredin with Codex, December 2026].
The #link(solved)[checked proof] also recovers a site from an
equilibrium and uses the first moment to allow at most one distant
exception. Here a different deterministic estimate, linear in the
site count, lets us use just one derivative test at all bounded
distances, including arbitrarily near the sites. We give the proof
for general independent bounded densities. No lower bound on the
probability of realizing a large count is assumed or deduced in (6).

#pagebreak()
= Recovering one random site

Off the sites set $d_i=norm(x-p_i)$, $d=min_i d_i$ and
$
   F=sum_i q_i (x-p_i)/d_i^3, quad
   A=sum_i abs(q_i)/d_i^2, quad S=sum_i abs(q_i)/d_i^3 .
$
Write $sigma$ for the least singular value of $D F$. Fix $R>=2$
and $0<kappa<=1$. The expected number of equilibria in $B(0,R)$
with $sigma<kappa S$ is at most
$
                      C kappa N^4 (R/h)^3 . quad (8)
$
Count these points once for each index $i$ maximizing
$M_i=abs(q_i)/d_i^3$. It suffices to bound this possible overcount.
Freeze all sites other than $i$, and call their field $G$. At an
equilibrium $G(x)!=0$, and the only possible location of site $i$ is
$
       p_i=phi(x)=x+ #math.op("sgn") (q_i) sqrt(abs(q_i)) frac(G(x),norm(G(x))^(3/2)).
$
Conversely this location always gives a zero where $G$ is defined
and nonzero. Maps and derivatives below are on this open domain.
Compute $D F$ with all sites fixed at their realized positions.
Writing the recovered site as a second argument and
differentiating $F(x,phi(x))=0$ gives
$
      abs(det D phi)=frac(abs(det D F),2 M_i^3).
$
Indeed the derivative in $p_i$ is the negative of the spatial
derivative of its one term, whose singular values are $2M_i,M_i,M_i$.

On the counted set $M_i>=S/N$ and $norm(D F)<=2S$. The numerator
is at most $4 kappa S^3$, so $abs(det D phi)<=2 kappa N^3$.
Change variables with multiplicity as on page three and use the
density bound. This gives at most $C kappa N^3 (R/h)^3$ for
one index. Average over the frozen sites and sum to get (8).
All conditions are continuous equalities or inequalities on open
domains. The measurability argument on page three applies, and
the sites are distinct almost surely by absolute continuity.
Letting $kappa$ decrease to zero and taking integer $R$ proves
almost sure regularity, without any assumptions on the geometry.

#pagebreak()
= At most one equilibrium near infinity

Normalize $sum_i abs(q_i)=1$ without changing any derivative test
or equilibrium. Put $P_0=sum_i q_i p_i$. For any $eta>0$ we have
$
               bb(P) {norm(P_0)<eta} <= C (N eta / h)^3 . quad (9)
$
Indeed freeze all but a site with $abs(q_i)>=1/N$. The remaining
site is then constrained to a ball of radius at most $N eta$.

If $norm(P_0)>=eta$ for $0<eta<=1$, at most one equilibrium has
$norm(x)>=C_0/eta$ for a sufficiently large absolute $C_0$. To see
this, invert by $y=x/norm(x)^2$, and on $norm(y)<=1/8$ define
$
    D_i (y)=1-2 p_i dot y+norm(p_i)^2 norm(y)^2, \
    B(y)=sum_i q_i D_i (y)^(-3/2), quad
    P(y)=sum_i q_i p_i D_i (y)^(-3/2).
$
All these denominators stay away from zero since $norm(p_i)<=2$.
The functions $B,P$ and their first two derivatives are bounded by
absolute constants, uniformly in the number and signs of the terms.
This follows by compactness of the allowed pairs $(p_i,y)$ and
the normalization of the strengths.

The equilibrium equation implies $B(y)y=norm(y)^2 P(y)$. Thus
$B(y)=y dot P(y)$ and $P(y)$ is parallel to $y$. With
$e=P_0/norm(P_0)$ we get a zero of
$
   W(y)=(e dot P(y)) y - (e dot y) P(y) + frac(B(y)-y dot P(y),2) e .
$
Now $P(0)=P_0$, $nabla B(0)=3 P_0$, so
$
       D W(0) = norm(P_0) I.
$
The second derivative of $W$ is bounded uniformly. Throughout
$norm(y)<=eta/C_0$, the change from $D W(0)$ therefore has norm
at most $eta/2$. Integrating along any segment in this ball proves
$norm(W(v)-W(w))>=eta norm(v-w)/2$. This gives the claimed
uniqueness, even when the net charge is zero or arbitrarily small.

#pagebreak()
= The probability budget

Choose absolute $c_1,c_2>0$ sufficiently small in that order and set
$
  eta=c_1 h delta^(1/3)/N, quad R=C_0/eta, quad
  kappa=c_2 delta^2 h^6/N^7 .
$
By (9) the chance of $norm(P_0)<eta$ is below $delta/3$. By (8)
and Markov's inequality, the chance of even one zero with
$sigma<kappa S$ in $B(0,R)$ is also below $delta/3$.
All remaining configurations have at most one equilibrium outside
this ball, and all equilibria inside it satisfy $sigma>=kappa S$.

The deterministic estimate on the last page of
#link("maxwell-conditioning.typ")[Counting separated regions of small Coulomb field]
bounds the total number satisfying this latter test by
$C N(1+log(1/kappa))^3$. Since $log(1/kappa)<=C(1+log(N/(h delta)))$,
this proves (6). This application does not use the positive-strength
argument on pages one to four.

== A stronger derivative test

The #link(resolved)[other reduction R2.H2.R1] instead asks for
$
                  sigma >= kappa A/d . quad (10)
$
Since $A>=d S$, it implies the preceding condition. The two can
differ by arbitrarily large factors. We show that the same random
sampling still makes (10) true at all but at most one equilibrium
with probability greater than $1-delta$, for the choice
$
                  kappa=c_3 delta^(7/3) h^8/N^(28/3). quad (11)
$
The constant $c_3>0$ is absolute and sufficiently small. We may
round $log_2(1/kappa)$ up to a whole number of bits.
We use the same $eta,R$ as above, replacing (8) by the estimate
on the next page. This also explains how to transfer a volume
lower bound to a derivative test without any net charge restriction.

#pagebreak()
= Averaging the inverse field of the other sites

For the expected number of equilibria inside $B(0,R)$ failing (10)
we claim the upper bound
$
             C kappa N^(16/3) (R/h)^4 . quad (12)
$
Use the same recovered site $i$ and the same maximality condition
as on page six. The new bound for $abs(det D phi)$ is
$2 kappa N^3 A/(d S)$. We estimate the extra factor in two cases,
always restricting to recovered sites in the cube.

If some $j!=i$ is nearest, then
$
          A/(d S) <= (R+2) sum_(j!=i) 1/d_j .
$
Its integral in $x$ is at most $C N R^3$, since each reciprocal
distance integrates to at most $C R^2$ on the ball.

If $i$ is nearest, then $d S>=abs(q_i)/d_i^2=norm(G)$.
Thus $A/(d S)<=1+B/norm(G)$ where $B=sum_(j!=i) abs(q_j)/d_j^2$.
For fixed $x in B(0,R)$ and $u>=2$,
$
        bb(P) {B>=u norm(G)} <= min(1,C N^4 (R/h)^3 u^(-3))
$
when $N>=2$. In fact some $j!=i$ maximizes $M=abs(q_j)/d_j^2$
among the frozen sites. For $u>=4N$ the event implies
$norm(v-b)<=N M/u$, where $v=q_j (x-p_j)/d_j^3$, $norm(v)=M$
and $b$ is minus the sum of the other terms of $G$. Fix those
other sites. Then $b!=0$ is necessary and
$norm(v-b)<=2N norm(b)/u<=norm(b)/2$. By the inverse formula
on page six the allowed $p_j$ lie within distance
$C(N/u) sqrt(abs(q_j)/norm(b))<=C'(N/u)(R+2)$ of the inverse
image of $b$. Here the derivative norm of the inverse on this ball
of vectors is bounded by $C sqrt(abs(q_j)) norm(b)^(-3/2)$.
Use the density bound and sum over $j$. For $2<=u<4N$
the same claim follows by enlarging $C$.

Integrating this tail gives $bb(E)[B/norm(G)]<=C N^(4/3) R/h$.
Tonelli, integration on the ball and multiplication by the previous
factors $2 kappa N^3 h^(-3)$ and $N$ give (12). For $N=1$ there
are no equilibria. Substitution of (11) and $R=C_0/eta$ makes
(12) less than $delta/3$, as required.

#pagebreak()
= From derivative control back to volume

We give a converse construction with explicit losses. Start with
any fixed distinct sites in space, nonzero signed charges, and
$T>=1$ distinct equilibria satisfying (10) with $0<kappa<=1$.
For any integer $J>=1$ there are fixed nonzero charges on $J N$
sites such that independent uniform cube sites have at least
$
        frac(J T,2 N^2) quad #text("regular equilibria")
$
with probability at least
$
                  exp(-C J N log(2J/kappa)). quad (13)
$
All constants are absolute. The input geometry and charge ratios
do not occur in (13). The new charges may differ from the old ones.

== Choosing a common length unit

Assign each selected root to a nearest site $p_i$. Set $xi=c kappa$
for a sufficiently small absolute $c>0$. If some $p_j$ satisfies
$
           xi d <= norm(p_j-p_i) <= d/xi,
$
assign the root to one such pair $(i,j)$. The ratio of largest
to smallest $d$ within each pair class is then at most $xi^(-2)$.

Otherwise assign the root to $(i,I)$ with
$I={j:norm(p_j-p_i)<xi d}$. For fixed $i$ these initial segments
are nested and nonempty, so at most $N$ occur. Write
$u=(x-p_i)/d$, $Q=sum_(j in I) q_j$, and let $b$ be the field at
$p_i$ of all sites outside $I$. Uniformly in such a class,
$
     norm(F(x)-Q u/d^2-b) <= C xi A, \
     norm(D F(x)-Q(I_3-3u u^top)/d^3) <= C xi A/d . quad (14)
$
For the inner sites use the mean value inequality, moving each to
$p_i$ over a segment of length below $xi d$. Along it the clearance
from $x$ is at least $d/2$. The first and second derivative norms
of $z/norm(z)^3$ are bounded by $2/norm(z)^3$ and $24/norm(z)^4$.
For exterior sites move $x$ to $p_i$ in the field and bound the
derivative directly. Their distances along this segment are at least
$d_j/2$, with $1/d_j<=2 xi/d$.

#pagebreak()
= Why the length range is bounded

By (10) and (14), $2 abs(Q)/d^2>=kappa A-C xi A$, giving
$abs(Q)/d^2>=kappa A/4$. Since $F(x)=0$, the norm of $b$ is
between half and twice $abs(Q)/d^2$ by taking $c$ small enough.
Both $b$ and $Q$ are fixed in the class. In particular $b!=0$,
and the clearances differ by a factor of at most two. This step
rules out a loss depending on the ratio of the largest and
smallest physical distances.

Among all classes, keep one containing at least $T/(2N^2)$ roots.
Translate $p_i$ to the origin and dilate positions so that all
retained clearances lie in $[1,H]$, with $H=xi^(-2)$. Condition
(10) is invariant under this operation. We have $norm(x)=d$
at each retained root. Write $A_x=A(x)$ in the new units.

== Tolerances for these roots

For a sufficiently small absolute $c_0>0$, put $rho_x=c_0 kappa d$.
On the concentric closed ball of radius $3rho_x$,
$
      norm(D F(y)-D F(x)) <= kappa A_x/(8 d).
$
Indeed the second derivative there is bounded by $C A_x/d^2$
using the kernel estimate on page ten. Integration along segments
from $x$ shows that this larger ball contains no second root.
The closed balls of radii $rho_x$ are therefore disjoint, by
considering the larger of any two radii.

For sufficiently small absolute $c_4>0$, any new field $G$ smooth
on these smaller balls retains a regular zero on each if there
$
   norm(G-F) <= c_4 kappa^2 A_x, quad
   norm(D G-D F) <= c_4 kappa A_x/d . quad (15)
$
Indeed $norm(D F(x)^(-1))<= d/(kappa A_x)$. Thus the map
$y mapsto y-D F(x)^(-1) G(y)$ has derivative norm below $1/2$
on the ball and moves its center by at most $rho_x/4$. It maps the
closed ball into itself. Its unique fixed point has invertible field
derivative by the same norm bound.

#pagebreak()
= Bringing remote sites closer

Put $R=C_1 H/kappa^2$ with an absolute constant $C_1$ sufficiently
large. For each site $p_j$ at distance $r>R$ from the origin,
replace its position and charge by
$
            p'_j=(R/r) p_j, quad q'_j=(R/r)^2 q_j .
$
Leave all other terms unchanged. The modified sites may coincide
temporarily. Each changed term preserves its field at the origin,
including the magnitude $abs(q_j)/r^2$. On $norm(y)<=2H$ the
old and new derivatives are bounded by $C abs(q_j)/(r^2 R)$.
The sum of $abs(q_j)/r^2$ over such sites is at most $C A_x$
for each retained $x$, by distance comparison. Thus the field
and derivative errors on the balls in (15) are respectively
$
              C (H/R) A_x, quad C A_x/R
$
as upper bounds. Choose $C_1$ so these use at most one quarter
of each tolerance.

Next allow arbitrary perturbations of each new position by at most
$epsilon=c_5 kappa^2$, charges fixed, with $c_5>0$ sufficiently small.
At every point in a retained ball the distances during these
perturbations are bounded below by a fixed multiple of $d>=1$.
The sum of the unsigned field magnitudes is at most $C A_x$,
by the same comparison for the remote sites and the inequality
$rho_x+epsilon<= d/2$ for the others. Integrating derivatives in
each position separately bounds the additional errors by
$C epsilon A_x/d$ and $C epsilon A_x/d^2$. They use at most another
quarter of each tolerance.

Finally let $M=sum_j abs(q'_j)$ be the new total absolute strength.
Then
$
                      M <= C R^2 A_x . quad (16)
$
For an unchanged site this follows from $d_j (x)<=R+H$, and for
a changed site it follows from $abs(q'_j)=R^2 abs(q_j)/r^2$ and
$d_j (x)<=r+H$. The comparison holds simultaneously for every
retained root.

#pagebreak()
= Repeating the configuration

Take $J$ copies with centers on a straight line at successive
spacings $L=C_2 R/kappa$ for sufficiently large absolute $C_2$.
Use the same charges $q'_j$ in each copy, allowing the position
perturbations of size $epsilon$ independently. On the retained
balls in a given copy, the distances to the sites in the copies
$m>=1$ steps away are at least $m L/2$. There are at most two
such copies for each $m$. By (16) and the convergent sums of
$m^(-2)$ and $m^(-3)$ the extra field and derivative are bounded by
$
        C M/L^2 <= C R^2 A_x/L^2, quad
        C M/L^3 <= C R^2 A_x/L^3 .
$
They fit within the remaining half of both tolerances in (15).
The retained balls are disjoint across copies as well.

Translate and scale the entire arrangement to the unit cube with
length factor $1/(10 J L)$, leaving room for all perturbations.
Each independently sampled position falls in its allowed ball
with probability at least $c (epsilon/(J L))^3$. Collisions have
probability zero. Since $L=C kappa^(-5)$ and $epsilon=c_5 kappa^2$,
multiplication over the $J N$ sites gives (13).

== Two different transfer questions

In #link(resolved)[R2.H2.R1, hypothesis H2], start with $N$ distinct,
affinely spanning sites of nonzero signed strength, all equilibria
regular, and a lower count $k$. One must find another example with
$N$ sites and at least $k/P$ roots satisfying (10) for $kappa=2^(-P)$,
where $P$ is a fixed polynomial in $N$ with positive integer values.
The sites and strengths may change. For $k>0$, given such an
example, take $J=2 N^2 P$ in (13). We obtain at least $k$ regular
roots in the sampled examples with both $J N$ and the logarithm
of the inverse probability bounded polynomially in $N$. Rounding
the base-two logarithm up gives the required integer. This is the
transfer asked for by #link(sites)[R2.H2.R2, hypothesis H1].
For $k=0$ that transfer holds with one site and probability one.

This implication is a paper argument. Neither the random
estimates nor the construction shows that an
arbitrary regular count can be transferred to a well-conditioned
example with only a polynomial loss.

#pagebreak()
= Linear expected count inside the cube

There is a sharper expectation bound when each site is uniform
on the entire unit cube $D=[0,1]^3$ and the sites are independent.
Write $Z_D$ for the number of equilibria in $D$. For *arbitrary*
fixed nonzero signed charges,
$
                   bb(E) Z_D <= C N . quad (17)
$
For charges of one sign, this gives $bb(E) Z<=C N$ on all of
space. Indeed the equilibrium equation makes every zero an
average of the sites with positive weights proportional to
$abs(q_i)/d_i^3$. For mixed signs we add a separate exterior
estimate starting on page sixteen.

Assume $N>=2$. Recover site $i$ as on page six, counting a root
only when $M_i=max_j M_j$ for $M_j=abs(q_j)/d_j^3$. At a fixed
interior point $x$ of $D$, keep the other $N-1$ sites random. Put
$
   m=max_(j!=i) M_j, quad Q=sum_(j!=i) abs(q_j), quad
   u_j=(x-p_j)/d_j, \
   H_j=frac(q_j,d_j^3) (I-3u_j u_j^top), quad H=sum_(j!=i) H_j .
$
At a counted root $D F=H_i+H$ and $M_i>=m>0$. The change of
variables determinant therefore satisfies
$
   abs(det D phi) <= frac((2M_i+norm(H))^3,2M_i^3)
       <= C (1+(norm(H)/m)^3) .
$
The last expression depends only on the other sites. Thus by
the multiplicity argument on pages three and six, and Tonelli, it
suffices to show
$
   bb(E) [(norm(H)/m)^3] <= C L^3, quad
      L=log(2/"dist"(x,partial D)). quad (18)
$
Indeed $L^3$ is integrable over the cube. The strip of width $s$
along its boundary has volume at most $6s$. The boundary itself
is null and contributes zero to the change of variables integral.
Summing the resulting constant over the recovered index gives (17).

#pagebreak()
= Cancellation before taking norms

For $t>0$ let $Y_j$ equal $H_j$ when $M_j<=2t$ and zero otherwise,
and put $H_t=sum_(j!=i) Y_j$. Spherical cancellation gives
$
                    norm(bb(E) H_t) <= C Q L.
$
Indeed the truncation deletes a concentric ball about $x$ in
the integral over $p_j$. Every sphere centered at $x$ of radius
below $"dist"(x,partial D)$ contributes zero since the angular
average of $u_j u_j^top$ is $I/3$. Integrating the absolute bound
$2 abs(q_j)/d_j^3$ over the remaining radii costs $C abs(q_j)L$.

For $l=2,4$, the volume bound $bb(P){M_j>s}<=C abs(q_j)/s$
implies $bb(E) norm(Y_j)^l<=C abs(q_j)t^(l-1)$, by integrating
the tail up to $M_j=2t$. The same bounds hold for the centered
variables up to constants. Consequently
$
     bb(E) norm(H_t)^4 <= C (Q^4 L^4+ Q t^3 + Q^2 t^2).
$
To see this, expand the fourth moment of each entry of
$H_t-bb(E) H_t$. By independence and centering only one index
used four times or two indices used twice can contribute. Sum
over the nine entries and add back the mean.

There is also a lower volume bound $bb(P){M_j>2t}>=c abs(q_j)/t$
unless the probability is already one. Indeed a ball of radius
$s<=sqrt(3)$ centered anywhere in $D$ meets the cube in volume
at least $c s^3$, by using an inward octant up to radius $1/2$.
Independence now gives $bb(P){m<=2t}<=exp(-c Q/t)$.

On $t<=m<2t$ we have $H=H_t$. Hölder bounds this interval's
contribution to the left side of (18) by
$
   frac((bb(E) norm(H_t)^4)^(3/4),t^3) bb(P){m<=2t}^(1/4)
     <= C exp(-c' v)(v^3 L^3+v^(3/4)+v^(3/2)),
$
where $v=Q/t$. Sum over $t=Q 2^k$, $k in ZZ$. The exponential
handles large $v$, and the positive powers sum geometrically for
small $v$. This proves (18) and completes the paper proof of (17).

#pagebreak()
= The global expectation for signed charges

Keep the independent uniform sites in $D=[0,1]^3$ and the arbitrary
fixed nonzero signed strengths of (17). Let $Z(U)$ count equilibria in
$U$, $Z=Z(RR^3)$, and $D^c=RR^3 without D$.

*Theorem (paper proof).* Uniformly over the strengths,
$
    bb(E) Z <= C N, quad
    bb(E) Z(D^c) <= C N^(2/3), quad
    bb(E) Z({x:norm(x)>4}) <= C. quad (19)
$
All three orders are sharp even for equally many $+1$ and $-1$
charges. For these strengths the first two matching lower bounds hold
simultaneously with probability tending to one. A zero beyond radius
four occurs with probability bounded below. Together with (7),
Markov's inequality gives $k<=C N min(2^s,(1+s+log N)^3)$ under the
probability hypothesis there.

We prove the exterior bounds, then the matching examples. Far from
the cube we use cancellation of the first-order change with site
position. Near the cube we group sites by distance. The relevant
length near a face is the larger of $N^(-1/3)$ and the distance to
the face. Integrating the inverse cube of this length in the normal
direction will give the power $2/3$ in (19).

== Integrating a small field event

Write $g(z)=z/norm(z)^3$ and $F(x)=sum_i q_i g(x-p_i)$.
For $x in D^c$ we may subtract from $D F(x)$ any continuous family
of linear functions of $F(x)$, since this leaves the derivative
unchanged at a root. For linear $T_x:RR^3 -> RR^(3 times 3)$ put
$
   K(x)=D F(x)-T_x F(x), quad
   I_epsilon (x)=epsilon^(-3) bb(E) [
      1_{norm(F(x))<epsilon} norm(K(x))^3].
$
For each open $U subset.eq D^c$,
$
   bb(E) Z(U) <= C liminf_(epsilon arrow.b 0)
                   integral_U I_epsilon (x) dif x . quad (20)
$
Indeed, almost surely all roots are regular by page six. Around any
finite selection take disjoint inverse function neighborhoods in $U$.
In each, the integral of
$1_{norm(F)<epsilon} abs(det K)$ divided by the volume of the radius
$epsilon$ ball tends to one. In field coordinates this is the average
of $abs(det K)/abs(det D F)$, continuous and equal to one at the root.
Use $abs(det K)<=norm(K)^3$, then Fatou and Tonelli. The counts
are measurable as on page three. We can apply (20) to bounded
open regions and exhaust the exterior.

#pagebreak()
= Density at the scale of the sum

We first give a probability estimate in three dimensions. Fix a
constant $C_0$. Suppose independent vectors $U_i$ have densities
bounded by $C_0 s_i^(-3)$ and are supported in balls of radii
$C_0 s_i$ with arbitrary centers, $s_i>0$. Write
$S^2=sum_i s_i^2$. For every ball of radius $epsilon>0$,
$
      bb(P){sum_i U_i in B(b,epsilon)} <= C (epsilon/S)^3 , quad (21)
$
where $C$ depends only on $C_0$. When $s_i>=S/2$ for some $i$,
condition on all other vectors and use its density. The point is
to retain the same order when the individual scales are all small
compared with the combined scale $S$.

Otherwise use the following estimate. For any vector $Y$ with
density at most $C_0$ supported in $B(0,C_0)$, its characteristic
function $phi$ satisfies
$
       integral_(RR^3) abs(phi(xi))^p dif xi <= C p^(-3/2)
            quad (p>=2).
$
Indeed $integral abs(phi)^2<=C$ by Plancherel. For an independent
copy $Y'$,
$
    1-abs(phi(xi))^2=bb(E)[1-cos(xi dot (Y-Y'))].
$
All one-dimensional orthogonal projections of $Y-Y'$ have densities
bounded by a constant, by slicing $Y$ and conditioning on $Y'$.
For $norm(xi)<=c_0$ sufficiently small, the right side is at least
$c norm(xi)^2$ by the quadratic bound for $1-cos$ on $[-1,1]$
and the uniform positive lower bound on projected second moments.
Indeed each projected variable lies outside a fixed small interval
about the origin with probability at least half.
For $norm(xi)>=c_0$, the phase has probability at most $C eta$ of
being within $eta$ of $2 pi ZZ$. Its range has length $O(norm(xi))$
and its density is $O(1/norm(xi))$. This gives a uniform positive
gap. Integrate the resulting Gaussian bound near zero, and outside
use the $L^2$ bound times $(1-c)^(p-2)$.

Center and divide each $U_i$ by $s_i$ to apply this estimate, taking
the center of its support ball. With $p_i=S^2/s_i^2$, the integral
of the $p_i$-th power of the modulus of its original characteristic
function is at most $C s_i^(-3) p_i^(-3/2)=C S^(-3)$. Hölder,
using $sum_i 1/p_i=1$, gives this bound for the integral of the
absolute product. Fourier inversion proves (21).

#pagebreak()
= Weighting the small ball by a derivative

With the same assumptions, let each $U_i$ be paired with a random
matrix $K_i$. Assume the pairs are independent across indices, and
$
  norm(K_i-bb(E) K_i)<=T s_i.
$
Write $U=sum_i U_i$, $K=sum_i K_i$ and $b=norm(bb(E) U)/S$.
Then
$
  epsilon^(-3) bb(E)[1_{norm(U)<epsilon} norm(K)^3]
    <= C ( T^3 + tau frac(norm(bb(E) K)^3,S^3) ), quad (22)
$
where we can always use $tau=1$, and for $epsilon<=S$ can use
$tau=(1+b)^(-4)$. All matrix norms are operator norms in fixed
dimension three. Within each pair we allow arbitrary dependence.

First consider the centered matrix sum. For any subset of indices
its fourth moment is at most $C T^4 S^4$ by the expansion on page
fifteen. Its third moment is thus at most $C T^3 S^3$. Likewise the
centered vector sum on any subset has fourth moment at most $C S^4$.

If all $s_i<S/2$, partition into two groups each having sum of
squares at least $S^2/4$. Stop the first group when it reaches this
threshold. Bound the cube of the centered matrix norm by four times
the sum of the two corresponding cubes. For either group, condition
on its pairs and use (21) on the other group. This supplies the
factor $C (epsilon/S)^3$ on each third moment. If instead some
$s_i>=S/2$, use that single index for the density and the rest for
the moment. The corresponding centered matrix for the single
index is bounded pointwise by $T S$, so its contribution uses
just (21) for the whole sum.

For the mean matrix term (21) already gives $tau=1$. If $epsilon<=S$
and $b$ is sufficiently large, the small ball requires a centered
vector sum of norm at least $b S/2$. In the partition case one of
the groups must contribute at least $b S/4$. This costs $C b^(-4)$
by its fourth moment, while the other group supplies the density.
In the single index case that index contributes at most $2 C_0 S$
after centering. The rest must contribute at least $b S/4$, and the
single index again supplies the density. This proves (22).

#pagebreak()
= An integrable estimate at infinity

Take $r=norm(x)>=4$, $U_i=q_i g(x-p_i)$,
$s_i=abs(q_i)/r^3$, $S=norm(q)_2/r^3$. The assumptions
of (21) hold. The support lies in a ball of radius $C s_i$ about
$q_i g(x)$ by the derivative bound. The map from site to field term
is injective with absolute Jacobian $2 abs(q_i)^3/norm(x-p_i)^9$,
so the density bound holds as well.

== Removing the first-order change with position

To apply (22), choose the linear map
$
   T_x w = D^2 g(x)[D g(x)^(-1) w, dot], quad
   K_i = q_i (D g(x-p_i)-T_x g(x-p_i)).
$
The dot is the free argument of this matrix. Since $D g(x)$ has
singular values $2/r^3,1/r^3,1/r^3$, we have $norm(T_x)<=C/r$.
In the Taylor expansion in the site position the linear term of
$K_i$ vanishes exactly. Indeed
$T_x (D g(x) v)=D^2 g(x)[v,dot]$. Derivatives of $g$ of order
$j<=3$ at distance at least $r/2$ are bounded by $C r^(-2-j)$
by homogeneity. Therefore $K_i$ differs from its value at site
position zero by at most $C abs(q_i)/r^5$, and consequently
$
   norm(K_i-bb(E) K_i)<= C abs(q_i)/r^5=C s_i/r^2 .
$

Write $Q=sum_i q_i$ and $lambda=abs(Q)/norm(q)_2$.
The identical site laws give
$
    norm(bb(E) K)<=C abs(Q)/r^3, quad
    norm(bb(E) F) asymp abs(Q)/r^2 .
$
For the latter lower bound project each unit-strength term onto
$x/r$. The projection is bounded below by $c/r^2$ throughout $D$.
Thus $b asymp lambda r$. By (22), for $epsilon<=S$,
$
      I_epsilon (x)<=C (r^(-6)+r^(-3)
              frac((lambda r)^3,(1+lambda r)^4)).
$
Apply (20) first in $4<r<R$, where $S$ has a positive lower bound.
The result is uniform in $R$. For $lambda>0$ integrate the second
term radially by $t=lambda r$, obtaining the upper bound
$
    C integral_0^infinity t^2/(1+t)^4 dif t < infinity.
$
For $lambda=0$ that term vanishes. Letting $R$ tend to infinity proves
the last bound in (19), with no lower bound on the absolute net
charge or dipole moment.

#pagebreak()
= Conditioning on distance from the cube

Consider $x in D^c$ with $norm(x)<5$. This overlaps the previous
region and covers the sphere of radius four. Let $y$ be the nearest
point of $D$, $E$ the union of its twelve edges, and put
$
   a=min(1,norm(x-y)), quad ell=max(a,"dist"(y,E)), quad
   L=1+log(1/ell).
$
For a single uniform site $p$, set $d=norm(x-p)$. Partition $D$
by cubical shells around $y$ with radii $rho=4^(-k)$ starting at $k=0$ and ending at the unique
$a<=rho_"last"<4a$. Label the site by $rho$ if
$rho/4<norm(p-y)_infinity<=rho$. In the last cell include all sites
with $norm(p-y)_infinity<=rho_"last"$. Then
$
       d asymp rho, quad bb(P){"label"=rho} asymp rho^3 . quad (23)
$
Indeed $d>=norm(y-p)$ by metric projection and $d>=a$, giving
$d>=rho/4$ in all cells. When $a<1$ we have $d<=(1+sqrt(3))rho$
by the triangle inequality. For $a=1$ there is only the full cube
and $d<=7$. In each shell the outer cube intersects $D$ in volume
at least $rho^3$, whereas the inner cube has volume $rho^3/8$.

== Cancellation along the faces

Denote expectation over this one site by $bb(E)$. We have
$
  sum_rho norm(bb(E)[1_{"label"=rho} D g(x-p)]) <= C L. quad (24)
$
Each shell costs at most a constant by (23), including the last
one. There are at most $C L$ shells with $rho>=ell$. If $ell=a$,
there are no smaller ones. Otherwise $y$ lies inside a face.
For $rho<ell$ each nonfinal shell is exactly half of a cubical
annulus, up to null sets. On the full annulus $D g(y-p)$ integrates
to zero by coordinate symmetries and zero trace. Its integral over
the half annulus is half as large by central symmetry.

Replacing $y$ by $x$ in this last integral costs at most $C a/rho$.
Throughout the joining segment the distance to $p$ is at least
$rho/4$ by metric projection, so use $norm(D^2 g)<=C rho^(-4)$.
The geometric sum is bounded. This proves (24), confining the
logarithmic loss to points near the edges.

#pagebreak()
= Removing the expected derivative

For a single unit-strength site let $f=bb(E) g(x-p)$ and
$H=bb(E) D g(x-p)$. We have $norm(f)>=c>0$. Some coordinate
of $x$ lies outside $[0,1]$. The corresponding component of
$g(x-p)$ has constant sign and magnitude at least $c$ on at least
half the cube, since $d<=7$. Also $norm(H)<=C L$ by (24). Use
$
    T_x w=frac(f dot w,norm(f)^2) H, quad
    K_i=q_i (D g(x-p_i)-T_x g(x-p_i)).
$
This choice is continuous outside $D$ in our region. The unconditional
means of $K_i$ vanish, since $T_x f=H$. This is where the common sampling
law matters. Write $rho_i$ for the independent shell labels,
$mu_i=bb(E)[K_i bar.v rho_i]$ for the conditional means and set
$
     X_i=abs(q_i)/rho_i^2, quad S^2=sum_i X_i^2 .
$
The following two bounds play different roles.
$
  norm(K_i)<=C L X_i/rho_i, quad bb(E) norm(mu_i)<=C L abs(q_i). quad (25)
$
The first is pointwise by (23). For the second, sum the conditional
means in norm using
$
    frac(bb(E) norm(mu_i),abs(q_i)) <=
    sum_rho norm(bb(E)[1_{"label"=rho} D g(x-p)])+
    norm(T_x) bb(E) norm(g(x-p)).
$
Use (24), $norm(T_x)<=C L$ and $bb(E) norm(g(x-p))<=C$ by radial
integration. Taking absolute values before averaging the matrix in
each shell would lose the cancellation on page twenty.

Condition on all labels. Each $U_i=q_i g(x-p_i)$ has magnitude at
most $C X_i$. Its density is at most $C X_i^(-3)$ by (23) and the
Jacobian on page nineteen. The pairs are conditionally independent.
Use (22) with $s_i=X_i$, $tau=1$ and $T=C L max_i rho_i^(-1)$. Averaging over
the labels gives
$
  I_epsilon (x)<=C bb(E) [L^3 max_i rho_i^(-3)
          + frac(norm(sum_i mu_i)^3,S^3)]. quad (26)
$
The denominator here depends on the same labels as the numerator.
We estimate them together.

#pagebreak()
= The closest shells and a random denominator

Set $h=N^(-1/3)$ and $r=max(a,h)$. We claim the right side
of (26) is at most
$
           C L^3 r^(-3) (1+log(r/a)). quad (27)
$
For the labels $rho_i<r$, use $X_i<=S$ in (25). Their contribution
to the ratio before cubing is bounded by $C L sum_(rho_i<r) 1/rho_i$.
Also $max_i rho_i^(-1)<=1/r+sum_(rho_i<r) 1/rho_i$.
Such labels can occur only if $a<h$, when $r=h$. By (23), the first three
moments of $1_{rho_i<r}/rho_i$ are bounded respectively by
$C r^2,C r,C(1+log(r/a))$. Expanding the cube and using independence
gives
$
   bb(E) [(sum_(rho_i<r) 1/rho_i)^3] <=
    C (N(1+log(r/a))+N^2 r^3+N^3 r^6),
$
as required since $N r^3=1$ in this case.

== Grouping by the size of the denominator

For the remaining labels use dyadic $t<=S<2t$, $t=2^k$, $k in ZZ$.
Only consider nonempty events, so $z_i=abs(q_i)/t<2$ by $rho_i<=1$.
Define
$
    B(t)=sum_i bb(E) min(1,X_i^2/t^2)
       asymp sum_i frac(z_i^2,max(a,sqrt(z_i))). quad (28)
$
For each $i$, (23) bounds the sum over $rho>=s$ with
$s=max(a,sqrt(z_i))$ by $C z_i^2/s$. Below $s$, if $s>a$, the
sum costs $C s^3$, and if $s=a$ it is empty. For the reverse bound
take one shell with $rho asymp s$, which exists also for $1<s<sqrt(2)$.

Set $V_i=min(1,X_i^2/t^2)$. On $S<2t$ we have $sum_i V_i<4$.
Independence and $exp(-u)<=1-c u$ on $[0,1]$ therefore give
$
  bb(P){S<2t} <= exp(4) product_i bb(E) exp(-V_i)<= exp(4-c B(t)). quad (29)
$

#pagebreak()
= Controlling the conditional means

For each bin set $B=B(t)$ and let $Y_i=mu_i$ on
$rho_i>=r, X_i<=2t$, zero otherwise. Their sum equals the remaining
numerator matrix on this bin. We first bound its mean by
$
        norm(sum_i bb(E) Y_i)<= C L (t/r) (B+sqrt(B)). quad (30)
$
For indices with $z_i>=r^2$, (28) gives $sum z_i<=C B/r$
over these indices. Use the second estimate of (25). For $z_i<r^2$
and $r=a$ there is no truncation at all, so $bb(E) Y_i=0$.
If $z_i<r^2$ and $r=h$, (28) gives $sum z_i^2<=C r B$
over those indices, so Cauchy–Schwarz bounds their sum of $z_i$ by
$C sqrt(N r B)=C sqrt(B)/r$. Again use (25).

By the first bound of (25), $norm(Y_i)<=C L (t/r) min(1,X_i/t)$.
Thus for $j=2,4$ we have $sum_i bb(E) norm(Y_i)^j<=C (L t/r)^j B$.
The independent fourth moment expansion and (30) give
$
   bb(E) norm(sum_i Y_i)^4<=C(L t/r)^4(B+B^2+B^4).
$
For the remaining labels, use $S>=t$ in the denominator, then
Hölder and (29). The bin contributes at most
$
   frac((bb(E) norm(sum_i Y_i)^4)^(3/4),t^3) bb(P){S<2t}^(1/4)
     <= C (L/r)^3 exp(-c' B)(B+B^2+B^4)^(3/4).
$
The sum is at most $C (L/r)^3$. In fact the explicit sum on the
right of (28) decreases by at least a factor $2^(3/2)$ on doubling
$t$. Use geometric summation below one and exponential decay above
one. This proves (27).

== Integration in the exterior

For $0<s<=1$, the integral of $L^3$ on $a<=s, norm(x)<5$, outside
$D$, is at most $C s$. Over the face interiors use normal coordinates
and integrate $[1+log(1/"dist"(y,E))]^3$ along each face. Over the
edges and vertices use that their radius $s$ tubes have volume
$O(s^2)$ and sum dyadically with $L=1+log(1/a)$. For $s=1$ the
part at distance above one has bounded volume.

#pagebreak()
= Summing and testing the exterior bound

Integrate (27) over the same region. On $a>=h$ use successive
bands $s<=a<2s$ starting at $s=h$. Each costs at most $C s^(-2)$
since $r=a$ and the integral of $L^3$ is at most $C s$ there.
On $a<h$, the band $2^(-j-1) h<=a<2^(-j) h$, $j>=0$, costs
at most $C h^(-2) 2^(-j)(1+j)$. Both geometric sums are bounded by
$C h^(-2)=C N^(2/3)$. This proves (19) by (20), the far estimate
and (17).

== Both orders are attained with balanced unit charges

Let $N$ be sufficiently large and even, with equal numbers of $+1$
and $-1$ charges. Set $h=N^(-1/3)$ and fix the upward unit vector
$e=(0,0,1)$. We test the field at centers $x$ of two kinds.

+ Choose $x$ a distance $h$ above the top face, with projection
  in its middle square of side $1/2$.
+ Alternatively take $x$ anywhere in the concentric subcube of
  side $1/2$.

In coordinates $z=(y-x)/h$, the model field
$
           G(z)=g(z+2e)-4 g(z+4e)
$
has a regular root at zero. Indeed $D G(0)=(I-3e e^top)/16$.
Fix $c_0>0$ small enough that any field within $c_0$ of $G$ in
$C^1(B(0,1/2))$ has a regular zero there. For example use the
contraction on a small closed ball about zero with the fixed inverse
$D G(0)^(-1)$ as on page eleven.

Fix a small absolute $gamma>0$. Prescribe one positive site in
$B(x-2h e,gamma h)$ and four negatives in $B(x-4h e,gamma h)$.
These balls lie inside the sampling cube. Their contribution to
$h^2 F(x+h z)$ is within $c_0/4$ of $G$ in the indicated norm for
sufficiently small $gamma$, by smoothness away from the poles.
Require all other sites to avoid $B(x,R h)$ for a large fixed $R>6$.

The prescribed event has probability bounded below independently
of $N$ and $x$ once $R,gamma$ are fixed. There are
$(N/2) binom(N/2,4)$ disjoint choices of labels. Each costs a
factor $(4 pi gamma^3/(3N))^5$ for the five sites and at least
$(1-4 pi R^3/(3N))^(N-5)$ for the others. The latter is bounded
away from zero for all sufficiently large $N$.

#pagebreak()
= Controlling the other sites

Conditional on any such choice and event, the remaining sites are
independent and uniform on $D without B(x,R h)$ of volume at least
$1/2$. Their strengths sum to three. Write $W(z)$ for their total
contribution to $h^2 F(x+h z)$. For $norm(z)<=1$, the mean of
$W(z)$ is $O(h^2)$ by integration of the inverse square kernel.
By independence its centered second moment is at most
$
        C N h^4 integral_((R-1)h)^infinity t^(-4) t^2 dif t <= C/R.
$
Each component is harmonic on the unit ball. Thus
$
   bb(E) norm(W)_(C^1(B(0,1/2)))^2 <= C bb(E) integral_(B(0,1)) norm(W)^2
      <= C (h^4+1/R).
$
For the first inequality convolve on the half ball with a smooth
radial probability density supported in $B(0,1/4)$. Mean value
reproduces the function. Put one derivative on the density and use
Cauchy–Schwarz for both the value and derivative estimates.

Choose $R$ large, then $N$ large. With conditional probability at
least $1/2$ the remainder has $C^1$ norm below $c_0/4$.
Thus with probability at least a fixed $p_0>0$, the scaled field
lies within $c_0/2$ of the model and there is a regular root in
$B(x,h/2)$. Grids of spacing $2h$ give at least $c N^(2/3)$ disjoint
test balls outside the cube and $c N$ inside it. Linearity of
expectation proves both lower bounds.

== Approximating by nearby sites

To obtain a probability tending to one, set $J=N^(1/12)$.
At each test center $x$ use the contribution $V_x (z)$ to the
scaled field from sites within distance $J h$ of $x$. The remote
remainder $W_x (z)=h^2 F(x+h z)-V_x (z)$ is defined directly as the
sum over the other sites. Take the original independent sample
without conditioning. The remainder has mean zero by balance of
the signs. The same second moment proof, now integrating with the
indicator of $norm(x-p_i)>J h$, gives
$
           bb(E) norm(W_x)_(C^1(B(0,1/2)))^2 <= C/J .
$
Call the center a local success if there is no pole on the closed
test ball and $V_x$ lies within $3c_0/4$ of $G$ in $C^1$. These
events are measurable, since after excluding poles we may test
the suprema on a countable dense set. The probability is at least
$p_0-C/J$, by comparison to the full field just studied.

#pagebreak()
= Many successes on both grids

Fix either grid and let $M$ be its size. The grid dimension $d$ is
two or three and $M asymp h^(-d)$. Denote the local success
indicators by $A_x$. For centers with disjoint radius $J h$ balls,
$
      abs("Cov"(A_x,A_y)) <= C J^6/N .
$
Indeed a given site enters the two balls with respective probabilities
$a,b<=C (J h)^3$. Record its location separately for each ball, using
a blank symbol if absent. The joint law of these two records differs
from the product of its marginals by $2 a b$ in total variation.
For the four presence patterns the joint probabilities are
$
     1-a-b, quad a, quad b, quad 0 .
$
The product probabilities differ by $a b$ each in absolute value,
and on each common pattern the conditional location laws agree.
Replace these joint laws by product laws one site at a time. Each
replacement changes the probability of simultaneous success by
at most $2 a b$. After all replacements the two tests are independent
with unchanged marginal laws, proving the estimate.

At most $C J^d$ centers per center have overlapping balls, including
the center itself. Bound those covariances by one. Thus
$
    "Var"(frac(1,M) sum_x A_x) <= C (J^d/M + J^6/N) -> 0.
$
Since the mean is at least $p_0/2$ for large $N$, with probability
tending to one at least $p_0 M/4$ centers succeed. Also the expected
fraction with remote remainder of $C^1$ norm at least $c_0/4$ is
$O(1/J)$. By Markov, with probability tending to one this fraction
is below $p_0/8$. The full field therefore has regular zeros in at
least $p_0 M/8$ disjoint test balls. Applying this to both grids
gives, with probability tending to one as even $N$ grows,
$
       Z(D) >= c N, quad Z(D^c) >= c N^(2/3).
$

#pagebreak()
= A distant root with positive probability

Keep the same balanced signs. Take $x_0=(1/2,1/2,5)$ and three distinct points $a_j=x_0-d_j e$
in the interior of $D$, $d_j>0$. Choose a nonzero real triple
$(c_1,c_2,c_3)$ satisfying $sum_j c_j = sum_j c_j d_j^(-2) = 0$.
Then $sum_j c_j d_j^(-3)!=0$ by strict convexity of $t^(3/2)$ on
the three distinct positive values $t=d_j^(-2)$. Hence the field
of these three charges vanishes at $x_0$, and its derivative there
is a nonzero multiple of $I-3 e e^top$.

Spread each charge uniformly over a small ball centered at $a_j$,
taking disjoint balls inside $D$. The resulting signed density $psi$
is bounded and integrates to zero. Its field
$
       G(x)=integral_D g(x-p) psi(p) dif p
$
coincides off $D$ with that of the three charges by harmonic mean
value in the site variable. Thus $G$ has the same regular root.

== Changing the measure

Fix a large constant $K$ and independently sample site $i$ with
density $1+q_i K psi/sqrt(N)$ on $D$, positive for sufficiently
large $N$. The mean of $F/sqrt(N)$ is now $K G$, since $sum_i q_i=0$
and $q_i^2=1$. On $B(x_0,1)$ the centered second moment of this
normalized field is bounded by an absolute constant by independence
and the uniform bound on each kernel. As on page twenty-five the
expected square of its centered $C^1$ norm on $B(x_0,1/2)$ is also
bounded. Choose $K$ large enough. With probability at least half,
$F/(K sqrt(N))$ is close enough to $G$ for the regular root to persist.

Under the original uniform law the likelihood ratio $W$ of the changed
law satisfies
$
   bb(E) W^2 = (1+frac(K^2,N) integral_D psi^2)^N
            <= exp(K^2 integral_D psi^2).
$
By Cauchy–Schwarz the event of a regular root in $B(x_0,1/2)$ has
original probability at least $1/(4 bb(E) W^2)$, uniformly positive.
It can therefore coincide with both lower bounds on page twenty-six.

== Scope of the Lean proofs

For uniform cube sites, #raw("Conditioned.Sampling") and
#raw("Conditioned.Tail") prove (6) for dyadic probabilities by outer
measure. #raw("Conditioned.Typical") gives almost sure regularity,
finiteness and, for positive strengths, at least $N-1$ roots.
#raw("Challenge.Volume") proves (7), R2.H2.R2.H2 and equivalence of
R2.H2.R2.H1 with Polynomial Maxwell. The bounded-density extension,
charge perturbations, (8) with multiplicity, the stronger test
(10)–(12), (13) and all expectation arguments are paper proofs here.
