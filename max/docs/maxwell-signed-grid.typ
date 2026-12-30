#set document(title: "Transferring the isolated count to a finite grid")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Transferring the isolated count to a finite grid

*Theorem (paper proof).* Fix $N>=2$ distinct sites in three dimensions,
nonzero strengths of either sign and $0<epsilon<=1$. Independently
multiply every strength by a uniform sample on $[1,1+epsilon]$ or, in
the grid model, by a uniform sample from the midpoints of its $M$
equal subintervals. Write $Z$ for the number of isolated equilibria.
For any set $A$ of nonnegative integers,
$
  abs(bb(P)_"grid" (Z in A)-bb(P)_"continuous" (Z in A))
  <= eta, quad eta=(2N dot 18^(N+10))/M . quad (1)
$
The grid probability of a singular isolated equilibrium is at most
$eta$. Throughout, a zero at a site is excluded.

Thus #raw("maxwell-graph.typ") and $Z<=8^(N+3)$ give
$
  bb(E)_"grid" Z <= C N(1+log(N/epsilon))^3 + 8^(N+3) eta.
$
Indeed integrate the upper tail up to the absolute bound. For
$M=2^(9N+60)$ the last term is at most one. Every probability bound
for the continuous count transfers with additive error $eta$.
In particular the same bit budget as in #raw("maxwell-grid.typ") works
without positivity. The argument there also controls the probability of
poor conditioning in the positive case.

== A shorter grid for high probability

For the count alone one can use just $O(1+log(N/(epsilon delta)))$
bits per strength to obtain $Z<=C N(1+log(N/(epsilon delta)))^3$
with probability at least $1-delta$. In the chart argument of
#raw("maxwell-graph.typ") freeze the other grid multipliers. Attach
to each exceptional grid target its cell of side $h=epsilon/M$.
These cells have disjoint interiors and lie within $eta_0+sqrt(3)h$
of the exceptional image, with $eta_0=C N^d 2^(-m)$ from (2) there.
The same tube estimate bounds their total volume by
$C (N m)^C (eta_0+h)$. Divide by $epsilon^d$, exhaust the chart and
sum over charts as before. Take $m=ceil(C'(1+log(N/(epsilon delta))))$
and $M=2^m$ with $C'$ sufficiently large. The resulting error is at
most $delta$. This argument bounds the count tail directly. The
larger grid in (1) controls the full distribution and the expectation.

== What can change the count

If the sites are collinear, restrict attention to the line through them.
Every off-line equilibrium belongs to a circle of equilibria by rotation,
so contributes nothing to $Z$. In all other cases use the whole space.
Call this fixed set $X$. Let $B$ consist of parameter vectors for which
the total charge vanishes or a zero in $X$ has singular full derivative.

The continuous probability of $B$ is zero. The first event is a
hyperplane. For the second use the regularity proof in
#raw("maxwell-graph.typ"), including the exclusion of zero signed
inverse-cube mass on the affine span when its dimension is below three.
For collinear sites this exclusion is needed even when the restriction
is to their line.

Outside $B$ the isolated count is locally constant. Near each fixed
parameter with nonzero total charge $Q$, the field at distance $R$ from
the origin is $Q x/R^3+O(R^(-3))$ with the current total in the leading
term and a locally uniform remainder, by the mean value theorem.
Thus no zeros escape to infinity. Nor can they approach a pole, by
dominance of its own term. The zeros in $X$ are therefore compact and
regular, hence finite. They continue uniquely by the implicit function
theorem, in the line case by rotation symmetry. Compactness rules out
additional zeros in $X$.

#pagebreak()
= A uniform bound on each one-coordinate section

Fix every multiplier except one, denoted by $t$. Write $s_i$ for the
multipliers including $t$, $y_i=x-p_i$ and $u_i>0$ for the inverse
distances. Singularity at an equilibrium is witnessed by a unit vector
$v$. With scalar slack variables $w,z$ impose
$
  u_i^2 norm(y_i)^2=1, quad sum_i s_i q_i u_i^3 y_i=0, quad
  norm(v)^2=1, quad x in X,
$
$
  sum_i s_i q_i (u_i^3 v-3u_i^5 (y_i dot v)y_i)=0,
  quad w^2=(t-1)(1+epsilon-t),
$
$
  norm(x)^2 + sum_i u_i^2 + norm(v)^2+t^2+w^2+z^2 = R^2 .
$
Membership in $X$ uses at most two linear equations. There are $N+9$
variables, and the sum of the squared residuals has degree at most 18.
The last equation truncates an otherwise possibly unbounded incidence
set. As $R$ increases the projections onto $t$ increase to the full
singular section, since $z$ can absorb any extra squared radius.

For fixed $R$ all variables are bounded, and $u_i>=1/(R+norm(p_i))$
for $R>0$. Enclose all positive-branch solutions strictly inside a
compact box contained in that branch. The projection has at most
$18^(N+9)$ components by #raw("projection_bound"), using the disjoint
intervals of #raw("maxwell-grid.typ"). The same bound holds in the
increasing union. Representatives of finitely many distinct components
all occur together at some finite stage, where they must still be
separated. Adding the total-charge condition costs at most one point.
Thus every section of $B$ is a union of at most $H=18^(N+9)+1$
intervals of any endpoint type, including singletons.

== Comparing the two laws

For a fixed $A$ the event $Z in A$ outside $B$ occupies at most $H+1$
intervals in each section, by local constancy. The events used here are
measurable. Isolation and the existence of any fixed number of distinct
isolated equilibria are first-order real conditions after introducing
positive inverse distances, hence semialgebraic by quantifier elimination.

Replacing one coordinate distribution at a time costs at most $2/M$
per interval by counting endpoint cells. Thus the probability of $B$
on the grid is at most $2N H/M$. For the event restricted to its
complement the difference is at most $2N(H+1)/M$. Adding these errors
proves (1), since $2H+1<=18^(N+10)$.

*Verification boundary.* Lean verifies the compact projection bound
and the absolute isolated count. The transfer of laws is on paper.
