#set document(title: "A smoothed count for arbitrary charge signs")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= A smoothed count for arbitrary charge signs

Fix $N>=2$ distinct sites $p_i$ in $RR^3$ and nonzero real strengths
$q_i$ of either sign. Let $s_i$ be independent uniform variables on
$[1,1+epsilon]$ with $0<epsilon<=1$. Write $Z$ for the number of
isolated zeros off the sites of
$
  F_s (x)=sum_i s_i q_i (x-p_i)/(d_i (x)^3), quad d_i (x)=norm(x-p_i).
$

*Theorem (paper proof).* Almost surely every isolated zero is regular.
With an absolute constant $C$,
$
  bb(E) Z <= C N (1+log(N/epsilon))^3.
$
For every $0<delta<=1$, with probability at least $1-delta$,
$
  Z <= C N (1+log(N/(epsilon delta)))^3.
$
These estimates are uniform in the strengths and site geometry. One
site has no equilibria. When all signs agree we count all zeros, by
the weighted average identity and the regularity argument below.

== Which equations to count

Let $r$ be the affine dimension of the sites. In their affine span
solve the $r$ tangential equations in $d=r$ variables. For $r=2$ also
solve the three equations in $d=3$ variables outside that plane.
For $r=1$ every zero off the line is on a circle of zeros by rotation.
Thus the listed cases exhaust the isolated zeros.

The $d$ by $N$ matrix with columns $x-p_i$ has rank $d$ in each case.
Indeed its column differences span the direction space of the sites, and
off the plane one column supplies the remaining direction. In each
case we will solve exactly for $d$ multipliers as functions of position,
freezing the others. The choice of multipliers can change between
charts. The main issue is that the determinant used in solving can
be arbitrarily small.

We give a proof with rational coordinate functions. Their values stay
bounded but their derivatives can be large. A multiplicity estimate
bounds the integral of each absolute Jacobian using only the degrees
of the rational functions. This will control the effect of approximation
even near a drop in rank. Constants denoted by $C$ may change.

#pagebreak()
= Bounded rational coordinates on a whole shell

Apply the box and shell cover of #raw("maxwell-conditioning.typ") in
each spatial space, restricting the second case to off-plane points.
There are $O(N)$ pieces. On a box about $a$ take
$T=min_i d_i (a)$, $R_i=d_i (a)$ and coordinates $w=(x-a)/T$ with
$norm(w)<=1/10$. On a shell about $a$ put $x=a+t n$, $t>0$,
$norm(n)=1$. Take $R_i=t$ for inner sites and $R_i=d_i (a)$ for
outer sites. Then
$
  (d_i (a))/t<1/10 quad "for inner sites", quad
  t/(d_i (a))<1/10 quad "for outer sites".
$
Use two stereographic charts with parameters $v$ in the open ball
of radius two, covering the sphere. The unit direction is
$n=frac((2v,norm(v)^2-1),1+norm(v)^2)$ or its reflection in the
last coordinate. For $d=1$ use just the two directions. Thus shell
coordinates $w=(v,t)$ have dimension $d$.

Start a list $U(w)$ of bounded rational functions. Include $w$ on a
box, and $v,t/(1+t),n$ on a shell, so that $D U$ has rank $d$.
On a shell also include $max_("inner") (d_i (a))/t$ and
$max_("outer") t/(d_i (a))$, using zero for an empty maximum.
These are constants times $1/t$ and $t$. In either case
$
  z_i=((d_i (x))/R_i)^2-1
$
is a polynomial of bounded degree and bounded coefficients in $U$,
and $abs(z_i)<=0.21$. Indeed on a box expand
$norm((a-p_i)/R_i+(T/R_i)w)^2$. On a shell expand
$norm(n-(p_i-a)/t)^2$ or $norm((t/R_i)n-(p_i-a)/R_i)^2$.
Each ratio uses the corresponding maximum times a constant in $[0,1]$.
Vanishing numerators can simply be omitted.

== A fixed number of choices of basis

Write $alpha_i=q_i/R_i^3$, $b_i=alpha_i (1,p_i-a)$, with spatial
entries in the space of the current case. The columns $b_i$ span
dimension $r+1$, even in the off-plane case. Choose a basis $J$ of
$r+1$ columns maximizing absolute determinant in fixed coordinates
on their common span. On a shell each such determinant equals a
constant times $t^(-3k)$ where $k$ is the number of inner columns.
Keep just one maximizing candidate per $k$ and allow ties. This gives
at most $r+2$ choices over the entire shell.

#pagebreak()
= Solving for the random multipliers

Write $b_i=sum_(j in J) c_(j i) b_j$. By Cramer's rule
$abs(c_(j i))<=1$. Each coefficient is constant or a constant times
$t^3$ or $t^(-3)$ by column scaling. For each nonconstant type append
to $U$ its power of $t$ times the largest absolute prefactor among
that type, omitting empty types. These two bounded entries represent
all the coefficients by multiplication by constants of modulus at most
one.

Project by $(l,y) mapsto l(x-a)-y$ to obtain
$A_i=alpha_i (x-p_i)$. In the off-plane case the projected basis is
already independent and we take $I=J$. In the span choose $d$ projected
columns in $J$ maximizing absolute determinant and call their indices
$I$. The omitted column $A_k$ in $J$ has coefficients $u_j$ in this
basis of modulus at most one. Append these $d$ rational functions
to $U$. They have bounded degree by Cramer's rule, since each column
is rational of bounded degree in $w$ and there are at most four.
Thus
$
  A_i=sum_(j in I) a_(j i) A_j, quad a_(j i)=c_(j i)+u_j c_(k i),
$
with the second term absent off the plane. All $a_(j i)$ are bounded
degree polynomials with bounded coefficients in the list $U$.

Every chart has at most an absolute number of entries in $U$, all
rational of bounded degree with a common denominator of bounded
degree. Its parameter set is defined by at most $C N^C$ polynomial
sign conditions of bounded degree after clearing denominators. These
include basis comparisons, nonzero determinants, the spatial domain
and the off-plane restriction when applicable. Ties and overlaps only
increase upper bounds. The number of charts is $O(N)$.

== The exact map and its approximation

Fix the multipliers outside $I$. The equation is equivalent to
$s_I=Phi(w)=f(U(w))$, where
$
  f_j (U)=-(1+z_j)^(3/2)
    sum_(i in.not I) s_i a_(j i) (1+z_i)^(-3/2).
$
For $m>=1$ truncate both scalar powers at order $m$ about zero to
obtain a polynomial $g$ of degree $O(m)$ in the list variables.
The coefficients of either scalar series have modulus at most $2^k$
at order $k$ by the binomial recurrence. On $abs(z)<=0.21$ both the
tail and its first derivative are $O(2^(-m))$, since $0.42<1/2$.
Hence at the indicated list values
$
  norm(f)+norm(D f)<= C N, quad norm(f-g)+norm(D f-D g)<= C N 2^(-m).
$

#pagebreak()
= Integrated derivatives of the graph coordinates

We use an elementary degree estimate. For a nonnegative polynomial
of degree at most $D>=1$ in $d$ variables, at most $D^d$ pairwise
disjoint compact regions can contain zeros while avoiding zeros on
their boundaries. Indeed take any finite selection. On each region
a sufficiently small common perturbation by
$lambda sum_j w_j^(D+1)$, $lambda>0$, preserves an interior minimum,
by compactness and the strict boundary gap. At these minima every
$w_j^D$ equals a polynomial of degree less than $D$. Reduction in total
degree bounds the dimension of polynomial evaluations by $D^d$.
Projection onto a separating line and interpolation give the claimed
count. This also applies to isolated zeros by taking small disjoint
closed balls. See #raw("zero_region_bound") and #raw("isolated_zero_bound")
in #raw("Regions.lean") for these two formalized estimates.

For a rational map to $RR^d$ of degree at most $b>=1$ in $d$ variables,
every target has at most $(2b)^d$ regular preimages where denominators
are nonzero. Clear the equations separately and sum their squares.
Each regular preimage gives an isolated zero by the inverse function
theorem. Lean checks this step in #raw("Fiber.lean").
Consequently for each $d$-entry sublist $U_H$,
$
  integral abs(det D U_H) dif w <= C. quad (1)
$
Indeed integrate multiplicities over the bounded image, using ordinary
change of variables on a countable cover by open sets of injectivity
of the regular locus, made disjoint in order. Critical values of each
smooth map between equal dimensions are null. On a compact cube
in its open domain, subdivide into cubes of side $h$. In one meeting
the critical set, linearize at a critical point. Uniform continuity of
the derivative puts the image within $o(h)$ of a disk of radius $O(h)$
in a proper affine subspace. Summing volumes over $O(h^(-d))$ cubes
gives $o(1)$. Exhaust the open domain by countably many compact cubes.

== Comparison of the two Jacobians

Put $Psi=g compose U$, and $Phi_h=((1-h)f+h g) compose U$ for
$0<=h<=1$. With $J=(sum_H (det D U_H)^2)^(1/2)$, Cauchy–Binet
and multilinearity of determinants give
$
  abs(det D Phi_h - det D Psi) <= eta J, quad
  norm(Phi_h-Psi)<=eta, quad eta=C N^d 2^(-m). quad (2)
$
The integrals of $J$ are bounded by (1). Crucially $Psi$ is rational
of degree $O(m)$ in $w$, by the common denominator of the list.
For the parameter cube $Q=[1,1+epsilon]^d$, integrate over
$Phi^(-1)(Q)$ in the chart. The integral of $abs(det D Phi)$
is at most
$
  C m^d (epsilon+2eta)^d+C eta,
$
by counting regular preimages of $Psi$ over the enlarged cube.
Divide by $epsilon^d$, take $m=ceil(C(1+log(N/epsilon)))$ large
enough that $eta<=epsilon^d$, and sum over the charts. This proves
the expectation bound.

#pagebreak()
= A tube estimate for the probability bound

We record two elementary facts to control target values near which
the number of solutions can change.

*Images of hypersurfaces.* Suppose $P$ is a nonzero polynomial of
degree $a>=1$ and $R$ is a rational map from $RR^d$ to $RR^d$ with
a common denominator and degrees at most $b>=1$. The image of $P=0$
where defined lies in the zero set of a nonzero polynomial of degree
at most $C a b^(d-1)$.
Indeed substitute $R$ in all target monomials of degree at most $n$
and multiply by the denominator to power $n$. These are polynomials
of degree at most $b n$. Modulo multiples of $P$ their span has
dimension at most $C a (b n)^(d-1)$ for $n>=1$, by subtracting the
dimension of polynomials of degree at most $b n-a$ from that at
degree $b n$. Negative degrees give dimension zero.
There are at least $n^d/d!$ target monomials. Taking
$n=ceil(C a b^(d-1))$ with a large enough constant gives a nontrivial
dependence modulo $P$. Division by the nonzero denominator proves
the assertion.

*Volume of a tube.* For a nonzero polynomial of degree $a>=1$,
the volume in $[0,3]^d$ within distance $eta<=1/2$ of its zero set
is at most $C a^d eta$. Here $1<=d<=3$. Use a translated grid of
mesh $eta$, considering only a fixed enlargement of the cube.
Choose the translation so restrictions to all coordinate faces of
all dimensions are nonzero polynomials. This is possible because each
forbidden translation lies in a proper polynomial zero set and there
are countably many faces. A nonzero polynomial has a null zero set by
induction and Fubini.

The number of closed grid cells meeting the zero set is at most
$C a^d eta^(1-d)$. For $d=1$ this follows by counting roots. In higher
dimension the cells with a zero on a face satisfy this bound by
induction on each of $O(1/eta)$ coordinate slices. For cells with
zeros only in the interior, separate the grid into $2^d$ parity
classes so that closed cells in each class are disjoint. Apply the
compact region estimate to $P^2$ in each class. This proves the cell
count. Enlarging each cell by one mesh in all directions gives the
volume claim.

Thus a union of polynomially many such hypersurfaces, with polynomial
degrees in $N,m$, has tube volume at most $C (N m)^C eta$ in the cube.
The constants are independent of all polynomial coefficients.

#pagebreak()
= Preserving the count along the approximation

Work first on a compact subset $K$ of a chart obtained by bounding
all coordinates by $L$ in absolute value and requiring every strict
inequality $P>0$ defining the chart to satisfy $P>=1/L$. Express
nonzero conditions as strict inequalities on squares. Use increasing
integers $L$ and discard constant tests. These compact sets exhaust the
chart. Their boundaries lie on the zero sets of at most $C N^C$
nonconstant polynomials of bounded degree. Weak inequalities pose no
problem since a point where all tests are strict is interior.

We may assume $det D Psi$ is a nonzero rational function. To ensure
this, add to $g$ an arbitrarily small scalar multiple of the sublist
$w$ on a box, or $(v,t/(1+t))$ on a shell. At any one point in a
nonempty chart the perturbed determinant is a polynomial in that scalar
with nonzero leading coefficient. Avoid its finitely many roots and
keep (2) by increasing the absolute constant there.

Take $eta<=rho<=2eta$ and let $B$ consist of the boundary of $K$
and the points in $K$ with
$
  (det D Psi)^2 <= rho^2 J^2.
$
Choose $rho$ avoiding an identically zero difference.
This is possible since $J>0$. By (1) and change of variables the
compact image $Psi(B)$ has volume at most $C eta$, since the boundary
is null. Its boundary is contained in the images of the defining
hypersurfaces of $K$, the threshold equality and the critical set of
$Psi$. Indeed any preimage in the interior of $B$ with invertible
derivative gives an interior image point. Clearing denominators gives
only nonzero polynomial equations of degree $O(m)$, omitting empty
constant equations. A point outside the compact image has its
nearest image point on the boundary. Thus the tube estimates show that the
$eta$-neighborhood of $Psi(B)$ meets $Q$ in volume at most
$C (N m)^C eta$.

Outside this exceptional neighborhood, (2) guarantees that no solution
of $Phi_h (w)=s_I$ in $K$ is on its boundary or singular, for any $h$.
By the implicit function theorem and compactness the count stays
constant. Indeed each fiber is finite, its solutions continue uniquely
near the given $h$, and any additional solutions converging along a
sequence of parameters would have a limit in that fiber. Thus the
count at $h=0$ is at most $C m^d$ by the rational bound at $h=1$.
The conditional probability of exceeding this count is at most
$C (N m)^C eta/epsilon^d$, uniformly in $L$. Pass to the increasing
union to get the same estimate on the entire chart.

#pagebreak()
= Assembling the estimates

The probability estimate holds for every choice of the frozen
multipliers. No measurable selection of the auxiliary perturbation of
$g$ is required, since only the probability of a count for the original
map is being bounded. Averaging and taking the union over $O(N)$
charts gives exceptional probability at most
$
  C (N m)^C 2^(-m) epsilon^(-3).
$
Here $eta<=1/2$ is ensured by taking
$m=ceil(C'(1+log(N/(epsilon delta))))$ with an absolute constant
$C'$ large enough. With this choice the displayed expression is at
most $delta$, since $m^C 2^(-m/2)$ is bounded. Summing the retained
counts $C m^d$ gives the claimed probability bound.

== Regularity and measurability

For the exact map the derivative in the selected multipliers is the
invertible matrix of the columns $A_j (1+z_j)^(-3/2)$ for $j in I$.
Differentiating the field equation along the solved parameters shows
that invertibility of $D Phi$ is equivalent to invertibility of the
spatial derivative in the current space. Both box and spherical
coordinates have invertible spatial derivative. Critical values of
$Phi$ are null by the equal-dimensional argument on page four. Thus the spatial
derivative in the current space is almost surely invertible at every counted zero.

For $r<3$ and a zero in the span, the ambient derivative is block
diagonal, with normal block equal to
$(sum_i s_i q_i/(d_i (x)^3)) I$. Almost surely this sum never vanishes
at such a zero. Otherwise the $r+1$ equations
$
  sum_i (s_i q_i)/(d_i (x)^3) (1,p_i-a)=0
$
would hold in coordinates in the span with $a$ in the span.
Fix any $r+1$ affinely independent sites. Solving these equations for
their multipliers gives a smooth map from $r$ variables to $r+1$,
after freezing the others. Its image is null by covering compact
subdomains by small cubes and using local Lipschitz bounds.

The relevant events are measurable. For ordinary counts use the
compact exhaustion above and impose pairwise positive distances on
any finite list of witnesses. This leaves a countable union of compact
sets, as does projection to parameter space. For isolated counts use disjoint closed balls with rational
centers and radii avoiding the sites, each with exactly one zero in
the ball and that zero in its interior. These conditions are measurable
by ordinary counts. Any finite list of isolated zeros admits such balls.

*Scope.* The proof uses charge noise at fixed sites. Exceptional choices
of the multipliers can still have many isolated zeros. The uniform
deterministic polynomial bound remains open.
