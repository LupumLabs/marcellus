#set document(title: "Prescribing equilibrium circles with alternating unit charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))

= Prescribing equilibrium circles

Place $N>=2$ distinct sites $p_j$ with nonzero real charges $q_j$ on
the circle $C$ given by $x^2+y^2=1$, $z=0$. Away from the sites put
$
 V(X)=sum_j q_j/norm(X-p_j), quad F=-nabla V, quad
 S(X)=sum_j q_j/norm(X-p_j)^3 .
$
At an equilibrium let the order be the first nonzero Taylor degree
of $F$. Call the equilibrium exceptional if $S=0$.

*Structure theorem.* The full equilibrium set consists of finitely
many isolated points in the source plane and finitely many disjoint
circles perpendicular to that plane, allowing one straight line
perpendicular to it. Each of these curves has constant positive
order. With $k$ denoting the order of a point or curve,
$
 sum_(a in C, F(a)=0) k(a) + 2 sum_("curves" Gamma) k(Gamma) <= N-2 .
 quad (1)
$
The exceptional set consists exactly of those curves and the
equilibria on $C$ of order at least two. It therefore has at most
$floor((N-2)/2)$ connected components.

*Prescription theorem.* For $m>=1$ choose any multiset of $m$
parameters in $(-1,1)$. With $2m+2$ sites and alternating unit
charges $+1,-1$ around $C$, one can make the exceptional set
exactly the union of
$
 Gamma_(t) = { (x,0,z) : 2x/(1+x^2+z^2)=t }
$
over the chosen parameters. Each curve has order equal to the
multiplicity of its parameter. For $t!=0$ it is the circle with
center $(1/t,0,0)$ and radius $sqrt(t^(-2)-1)$. For $t=0$ it is
the whole $z$-axis. Thus the minimum number of sites for these
prescribed curves and orders is exactly $2m+2$.

With variable magnitudes one may also prescribe the collapsed
circles $t=plus.minus 1$ as isolated points, each with twice the
multiplicity as its order. Page 6 proves sharpness also for odd
site counts. The counts leave room for isolated equilibria with
$S!=0$ away from $C$.

#pagebreak()
= The zero potential locus

Write $X=(x,y,z)$, $P={z=0}$ and $r=norm(X)$. At any equilibrium
the field equation gives $sum_j q_j p_j/norm(X-p_j)^3=X S(X)$,
hence
$
 z S(X)=0, quad V(X)=(1-r^2)S(X). quad (2)
$
In particular every equilibrium outside $P$, every exceptional
equilibrium and every equilibrium on $C$ has zero potential.

Invert about the first site. For $Y!=0$ put
$X=p_1+Y/norm(Y)^2$. The other sites become
$
 Y_j=(p_j-p_1)/norm(p_j-p_1)^2 in
 ell={ Y in P : p_1 dot Y=-1/2 } .
$
The distance identity for inversion gives
$
 V(X)=norm(Y) W(Y), quad
 W(Y)=q_1+sum_(j=2)^N frac(q_j,norm(p_j-p_1) thin norm(Y-Y_j)).
$
Thus the zero potential equilibria correspond exactly to
$W=nabla W=0$, omitting $Y=0$. Their orders are preserved since the
potential order is one higher than the field order and both the
coordinate change and the nonvanishing factor preserve it.

== Counting by a meridian

The gradient of $W$ is the gradient for $N-1$ collinear charges.
By the axial index identity on pages 2–4 of
#raw("maxwell-line-growth.typ"), the sum of its orders at the
axial equilibria plus twice the sum of the meridian orders at its
off-axis equilibrium circles is at most $N-2$. Indeed the omitted
term in the identity is a nonnegative order at infinity. The
additive constant in $W$ has no effect. The meridian order agrees
with the full order, since away from the axis one can use axial,
radial and angular coordinates and the potential is independent of
the angle.

Keep just the equilibria where $W=0$. The axial ones invert to
points of $C$ and exhaust its equilibria by (2). Each off-axis orbit
is a whole circle perpendicular to $P$. It inverts to such a
circle or, if it contains $Y=0$, to a line. Both meet $P$ normally,
since inversion preserves angles and $P$. Only one orbit can contain
zero. Distinct orbits have disjoint images and none contains a site.
This proves (1). Every curve is exceptional by (2) and continuity
at its intersection with $P$.

#pagebreak()
= Isolated equilibria

At an equilibrium on $C$, the Hessian of $V$ is a nonzero scalar
times an orthogonal conjugate of the Hessian of $W$ at its axial
preimage, by the inversion formula and $W=nabla W=0$. The derivative
of inversion preserves the direction perpendicular to $P$ up to
scale there. Rotational symmetry about $ell$ makes the two
transverse eigenvalues of that Hessian equal, and harmonicity makes
the axial eigenvalue minus twice either one. Therefore
$
 S(X)=-partial_(z z) V(X)=0
$
is equivalent to the whole Hessian vanishing. This is precisely
order at least two. A zero potential equilibrium away from $C$
lies on one of the curves by page 2. This proves the assertion
about the exceptional set.

#link("https://arxiv.org/pdf/2609.03965#page=2")[Enciso and Peralta-Salas,
Theorem 1.1] gives finiteness when $S!=0$ for arbitrary nonzero real
charges. Appendix A of that paper recalls examples of equilibrium
lines and circles with mixed signs. Here is a separate planar
argument for finiteness in the present geometry.

== Ruling out planar critical loops

In $P$ the restriction $U$ of $V$ satisfies
$
 op("div")((1-r^2)nabla U)=U
$
by direct differentiation of each kernel. The planar critical set
off the sites is semialgebraic, hence has finitely many connected
components, each connected by piecewise smooth paths. It is exactly
the spatial critical set in $P$ by reflection. On a component with
nonzero potential, $U$ is constant. The component is compact since
$U$ tends to zero at infinity and diverges in magnitude at the
sites. It avoids $C$ by (2).

At each point of this component the planar Hessian has nonzero
trace by the displayed equation. Thus one first derivative cuts
out a smooth analytic arc locally. Restricting the other to that
arc shows that the common zero is isolated or the whole local arc
is critical. A nonsingleton component would be a smooth simple
closed curve. Take the side of this curve disjoint from $C$. The
angular derivative $Z=x partial_y U-y partial_x U$ solves the same
equation by rotation, as does $H=1/norm(X-p_1)>0$. Hence
$
 op("div")((1-r^2)H^2 nabla (Z/H))=0 .
$
The ratio vanishes on the boundary and tends to zero at infinity
since $Z=O(r^(-2))$. The maximum principle gives $Z=0$ on that
side, and analyticity gives it throughout the punctured plane.
Radial symmetry contradicts the finite nonempty set of poles.

#pagebreak()
= A one-variable test for opposite pairs

Choose $-1<u_1<dots<u_L<1$. At
$(u_j,plus.minus sqrt(1-u_j^2),0)$ put charges $plus.minus c_j$,
respectively, with every $c_j!=0$. The potential is odd in $y$,
so the test for an equilibrium at $(x,0,z)$ is just
$
 partial_y V(x,0,z)=frac(2,(1+x^2+z^2)^(3/2)) g(t)=0, quad
 t=2x/(1+x^2+z^2),
$
$
 g(t)=sum_(j=1)^L c_j f_(t)(u_j), quad
 f_(t)(u)=sqrt(1-u^2)(1-u t)^(-3/2).
$
No site lies in this testing plane. The range of $t$ is $[-1,1]$.
Its gradient within the plane is nonzero except at $(x,z)=(plus.minus 1,0)$.
In fact $1 minus.plus t=((x minus.plus 1)^2+z^2)/(1+x^2+z^2)$.
A zero of $g$ of order $h$ therefore gives order $h$ of the
displayed normal derivative along an interior fiber, or $2h$ at
a collapsed endpoint fiber.

These are the full field orders. Indeed, with
$A(x,z)=partial_y V(x,0,z)$, harmonicity and oddness give the
convergent local expansion
$
 V(x,y,z)=sum_(j>=0) frac(y^(2j+1),(2j+1)!) (-Delta_(x,z))^j A(x,z).
$
If $A$ has order $k$ at the point in the testing plane, every term
has order at least $k+1$ and the linear term in $y$ attains it.

== The obstruction to extra zeros

Any nontrivial combination of $L$ kernels $(1-u_j t)^(-b)$, $b>0$,
has at most $L-1$ zeros on $[-1,1]$ counted with multiplicity.
For $G(t)=sum_j d_j (1-u_j t)^(-b)$, differentiation gives
$
 ((1-u_1 t)^b G(t))' =
 b(1-u_1 t)^(b-1) sum_(j=2)^L d_j (u_j-u_1)(1-u_j t)^(-b-1).
$
Induct on the active terms using Rolle's theorem with multiplicities.
The one-term case is immediate, the prefactors are positive even at
the endpoints, and no remaining active coefficient is killed. In
particular a nontrivial combination cannot vanish identically.

#pagebreak()
= Exact unit magnitudes

Let the distinct prescribed parameters $t_i in (-1,1)$ have
multiplicities $h_i>=1$ summing to $m$. We seek $L=m+1$ nodes with
$c_j=(-1)^(j-1)$. To obtain them consider the $m$ functions on
$[0,pi]$
$
 A_(i,l)(theta) =
  (partial_t^l f_(t)(-cos theta))|_(t=t_i)
 quad (0<=l<h_i).
$
They are smooth up to both endpoints and vanish there, since the
square root is $sin theta$ and the denominators stay positive.

Apply the #link("https://pinkus.net.technion.ac.il/files/2021/02/hr.pdf#page=1")[Hobby–Rice
theorem, in the form of Pinkus, Theorem A] to all the derivatives
$A'_(i,l)$ and the additional function $1$, with Lebesgue measure.
It gives a sign function starting at $+1$ and alternating at
$r<=m+1$ distinct interior switches
$0<theta_1<dots<theta_r<pi$, whose integral against each test
function is zero. The extra constant forces $r>=1$. Integration
over the successive intervals, using the zero endpoint values,
gives
$
 2 sum_(j=1)^r (-1)^(j-1) A_(i,l)(theta_j) = 0
 quad "for every" i,l .
$
Thus the alternating sum defining $g$ with nodes
$u_j=-cos theta_j$ vanishes to at least the prescribed orders.
By the obstruction on page 4, $m<=r-1$. Hence $r=m+1$, the
multiplicities are exact and there are no further zeros on the
closed parameter interval.

The upper semicircle in order of increasing $u$ carries the
alternating signs. Traversing the lower semicircle in reverse order
with all signs negated alternates also at both joins. The chosen
nodes are interior, so the sites are distinct. Each order $h_i$
costs $2h_i$ in (1), including the straight line when $t_i=0$.
These costs exhaust $N-2=2m$. Thus no further equilibrium curve
or equilibrium on $C$ is present. The constructed set is exactly
the exceptional set. Taking distinct parameters attains the
component bound.

#pagebreak()
= Fixed nodes, collapsed circles and odd counts

Keep any $m+1$ distinct nodes in $(-1,1)$ and now let the nonzero
magnitudes vary. The $m$ prescribed conditions
$g^((l))(t_i)=0$ for $0<=l<h_i$ are linear in the $m+1$ upper
charges, and now $t_i=plus.minus 1$ are allowed. Every choice of $m$
columns is independent by the zero bound on page 4. Thus the kernel
is one-dimensional with all entries nonzero. Its signs alternate,
since the $m$-column determinants all have the same sign by
continuity on the connected space of strictly ordered $m$-tuples,
and the kernel vector is given by alternating cofactors.

The orders from page 4 are exact. In particular a parameter $1$
or $-1$ of multiplicity $h$ gives an isolated equilibrium of order
$2h$ at $(1,0,0)$ or $(-1,0,0)$ respectively. Once again (1) is
exhausted. These endpoint assertions use variable strengths.
The unit-charge argument on page 5 uses the vanishing of all the
tests at both ends of the integration interval.

== An additional site

For $N=2m+3$ with $m>=1$ begin with $2m+2$ sites and $m$ distinct
interior parameters. Write
$
 a=frac(2(x,y),1+norm(X)^2), quad
 B(a)=sum_j q_j (1-a dot p_j)^(-1/2),
$
using planar coordinates for the sites. Then
$V(X)=(1+norm(X)^2)^(-1/2) B(a)$. For $norm(a)<1$ each critical
zero of $B$ gives an exceptional curve by this identity and (2).
Indeed the fiber is the line for $a=0$, or the circle of page 1
rotated to the direction of $a$ with $t=norm(a)$.

Initially $B$ is odd in its second variable, with normal derivative
$g(t)$ at $(t,0)$. Thus each $(t_i,0)$ is a critical zero with
invertible Hessian, since the mixed derivative is $g'(t_i)!=0$.
Introduce an extra distinct site of small strength $epsilon$ and
allow $m$ of the original upper strengths to move. The critical
points of $B$ continue smoothly. The derivative of their values
in these strengths is the matrix with entries $(1-t_i u_j)^(-1/2)$,
since the point motions contribute zero. This matrix is invertible
by page 4. The implicit function theorem keeps all the values zero
for sufficiently small nonzero $epsilon$. The original strengths
remain nonzero. This gives $m$ distinct exceptional curves, proving
sharpness. For $N=2,3$ the bound is zero.

*Verification status.* These are paper proofs. The winding identity
used on page 2 is also a paper result.
