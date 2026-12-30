#set document(title: "Polynomial Maxwell with finite random bits")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Polynomial Maxwell with finite random bits

The smoothing argument in #raw("maxwell-smoothed.typ") samples real
strengths. We can replace each sample by $9N+60$ fair bits while
preserving the expected count bound. The budget covers choosing the
random indices only. The inputs may still be arbitrary reals.

*Theorem (paper proof).* Fix $N>=2$ distinct sites in $RR^3$, positive
strengths $q_i$, and $0<epsilon<=1$. Independently multiply each
strength by
$
  s_i=1+epsilon (J_i+1/2)/M, quad M=2^b,
$
where $J_i$ is uniform on ${0,...,M-1}$. Let $Z$ count the isolated
equilibria. For an absolute constant $C$ and $B=18^(N+10)$,
$
  bb(E) Z <= C N(1+log(N/epsilon))^3 + (2 N B dot 8^(N+3))/M.
$
For $b>=9N+60$ the second term is at most one. For $0<delta<=1$,
with probability at least $1-delta-2N B/M$ every equilibrium is
regular and
$
  Z <= C N (1+log(N/(epsilon delta)))^3.
$
A finite distribution can assign positive probability to a singular
configuration. The error term accounts for this possibility.

== What must be controlled at a grid point

Use $F_s,S_s$ from #raw("maxwell-smoothed.typ"). For $0<kappa<=1$ let
$E_kappa$ be the event that some equilibrium has least singular value
of $D F_s$ at most $kappa S_s$. On its complement the deterministic
estimate in #raw("maxwell-conditioning.typ") gives
$
  Z <= C N (1+log(1/kappa))^3.
$
Under continuous uniform sampling the probability of $E_kappa$ is
at most $C kappa N^(r+2) epsilon^(-r)$, where $r$ is the affine dimension.
For $kappa<1$ apply the strict inequality estimate at slightly larger
thresholds. For $kappa=1$ the probability bound follows by increasing $C$.

We transfer this one event at a time. Every section of $E_kappa$
obtained by fixing all but one multiplier consists of at most $B$
intervals, counting a singleton as an interval. The proof needs only
a bound on separated regions of a polynomial zero set. No bound on
the multiplicity of a singular root is required.

#pagebreak()
= Counting the intervals of bad multipliers

Let $t$ be the free multiplier. Put $y_i=x-p_i$ and use positive
variables $u_i$ for the inverse distances. Introduce a unit vector
$v in RR^3$, an eigenvalue ratio $lambda$ and two scalar slack variables
$z,w$. The equations are
$
  u_i^2 norm(y_i)^2 = 1, quad sum_i q_i s_i u_i^3 y_i = 0, quad
  norm(v)^2=1,
$
$
  sum_i q_i s_i (u_i^3 (1-lambda)v - 3 u_i^5 (y_i dot v)y_i)=0,
$
$
  lambda^2 + z^2 = kappa^2, quad w^2=(t-1)(1+epsilon-t).
$
The derivative is symmetric, so its least singular value is the least
absolute eigenvalue. Thus the desired section is exactly the projection
onto $t$ of this real system in the positive $u$ orthant. There are
$N+10$ variables. Each equation has degree at most nine, counting $t$
as a variable. The sum $P$ of the squared residuals has degree at most 18.

*Compactness.* All possible roots lie in the convex hull. They also
stay uniformly away from each site. Near a given site its own field
has magnitude at least $q_i / norm(y_i)^2$, while all other terms are
uniformly bounded there. Thus all $u_i$ are bounded above and bounded
away from zero. The remaining variables are bounded by the displayed
constraints. We can enclose all solutions strictly inside a compact box
$K$ contained in the positive orthant for $u$. The same argument with
all multipliers free shows that $E_kappa$ is compact.

*Projection.* Select one point from each of any finite number of
different components of the projected set. Between successive points
there is a missing value, hence an open missing interval by compactness.
Use two cuts in each gap and two exterior cuts to obtain disjoint closed
intervals about the selected points whose endpoints miss the projection.
Intersect $K$ with the corresponding closed slabs. Each resulting
compact set contains a zero of $P$ and every such zero is interior.
The number of slabs is at most $18^(N+10)$ by #raw("projection_bound").

The underlying Lean argument in #raw("Regions.lean") puts a small
positive level above zero, common to all slabs and strictly below every
boundary minimum. Apply the polynomial maximum argument to this level
minus $P$. It handles positive-dimensional fibers and needs no
regularity of the eigenvector or equilibrium.

#pagebreak()
= Transferring the tail and integrating it

A single interval has grid probability within $2/M$ of its continuous
probability by counting the two endpoint cells. Change one coordinate
distribution at a time, conditioning on the others. The interval bound
applies to every fixed choice of the other coordinates, so
$
  bb(P)_"grid"(E_kappa) <= C kappa N^(r+2) epsilon^(-r) + 2 N B/M .
$
Taking $kappa=c delta epsilon^r / N^(r+2)$ for a sufficiently small
absolute $c>0$ gives the probability assertion.

For the expectation we use the unconditional bound $Z<=L=8^(N+3)$.
It follows directly from #raw("isolated_equilibria_finite") in
#raw("Lift.lean"). The $N$ radial equations and three field
equations for fixed strengths have degree at most four. Their squared
residual sum has degree at most eight, and each isolated physical root
lifts to an isolated zero in the positive orthant.

Put $kappa_j=2^(-j) epsilon^r/N^(r+2)$ and
$A_j=C N(1+log(1/kappa_j))^3$ for integers $j>=0$ with $C$ as in the
deterministic bound. For $Z>A_j$ the event $E_(kappa_j)$ must occur.
Integrate the tail over $[0,L]$, using the trivial bound up to $A_0$
and the probability estimate on each successive interval
$[A_j,A_(j+1)]$ clipped to $[0,L]$. This gives
$
  bb(E) Z <= A_0 + C' sum_(j>=0) 2^(-j) (A_(j+1)-A_j) + (2 N B L)/M.
$
The sum is $O(N (1+log(N/epsilon))^2)$ by geometric decay.
The grid discrepancy costs the length of the integration interval
only once. Finally $2 N B L<=2^(9N+60)$ by $N<=2^N$ and $18<=2^5$.

== A restriction on possible large examples

If a configuration has $m$ isolated equilibria and $m/N$ is sufficiently
large, there are relative increases in the strengths by at most
$
  N exp(-c (m/N)^(1/3))
$
that reduce the count below $m/2$, whenever this expression is at most
one. Indeed take this width and $delta=1/2$ in the continuous theorem,
with $c$ sufficiently small. The same conclusion holds on the grid for
$b>=9N+60$ since $2N B/M<1/2$. For example, counts growing as
$N^(1+alpha)$ with fixed $alpha>0$ require sensitivity on at least a
stretched exponential scale. No bound on the worst count follows from
this sensitivity alone.

*Verification boundary.* Lean checks the polynomial projection lemma
and the absolute isolated count. The bad-event encoding, probability
estimates and their combination here are paper arguments.
