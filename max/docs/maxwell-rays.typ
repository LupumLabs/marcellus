#set document(title: "A weighted count of equilibria by rays from the sites")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= A weighted count of equilibria by rays from the sites

A zero of the Coulomb field can be detected from a nearby ray by a sign
change of just one Cartesian component. We choose a site from which the
field varies appreciably along the ray. This works even when the field
derivative has a kernel.

*Theorem (paper proof).* Fix $N>=1$ distinct sites $p_i$ in $RR^3$ and
positive charges $q_i$. Away from the sites put
$
  d_i=norm(x-p_i), quad d=min_i d_i, quad
  F(x)=sum_i q_i (x-p_i)/d_i^3, quad S=sum_i q_i/d_i^3.
$
At each point write $H=D F(x)$, $L=norm(H)$ in operator norm, and define
the positive length $D(x)$ using the weights
$
  lambda_i=(q_i/d_i^3)/S, quad
  D(x)^2=sum_i lambda_i d_i^2=(sum_i q_i/d_i)/S .
$
Take any finite set $Z$ of equilibria with $L>0$. Choose pairwise
disjoint open balls $B(x,r_x)$ for $x in Z$, with $0<r_x<=d/2$ and
$
  norm(D F(y)-H)<=L/64 quad "for every" y in B(x,r_x).
$
Then
$
  sum_(x in Z) (r_x/D(x))^2 <= 110592 N (2N-1). quad (1)
$
For instance, take the minimum of $d/2$, half the distance to the
nearest other point of $Z$ when present, and any positive radius
given by continuity for the derivative estimate. An explicit choice
for that last radius is $d L/(12288 S)$. Indeed, a site's contribution
to $H$ is $q_i d_i^(-3)(I-3u_i u_i^top)$ with $u_i=(x-p_i)/d_i$.
Since $norm(D u_i)<=1/d_i$, its derivative has norm at most
$12 q_i/d_i^4$. Within distance $d/2$ all site distances stay at least
half their values at $x$, giving $norm(D^2 F)<=192 S/d$ there.

== Selecting a site

Fix $x in Z$. Summing the site contributions gives the symmetric
trace-zero matrix
$
  H=S(I-3 sum_i lambda_i u_i u_i^top).
$
Let $e$ be a unit eigenvector for the smallest eigenvalue $mu$.
The three eigenvalues sum to zero, so $-mu>=L/2$. Consequently
$
  sum_i lambda_i (u_i dot e)^2=(1-mu/S)/3 >= 1/3 .
$
Sites with $abs(u_i dot e)>=1/2$ carry total weight at least $1/9$,
since the rest contribute at most a quarter of their weight. Assign
$x$ to a closest such site $j$. Then $d_j<=3D(x)$ by the weighted
second moment, and $norm(H u_j)>=abs(mu) abs(u_j dot e)>=L/4$.

#pagebreak()
= Counting the rays that detect a zero

Write $r=r_x$. From the assigned site $p_j$ take a ray with unit
direction $v$ at an acute angle $theta$ to $u_j$, allowing also
$theta=0$, with
$
  sin theta < r/(32d_j).
$
Then $norm(v-u_j)<=2sin theta<1/16$ and $norm(H v)>3L/16$.
Some Cartesian coordinate $k$ therefore satisfies
$abs((H v)_k)>L/10$, since $3/(16 sqrt(3))>1/10$.

Let $x+h$ be the nearest point of the ray to $x$. We have
$h dot v=0$ and $norm(h)=d_j sin theta<r/32$. Both test points
$
  y_± = x+h ± (r/2)v
$
are on the ray since $d_j cos theta>r/2$. They lie strictly inside
the ball. Integrating the derivative estimate from $x$ to each gives
$
  F(y_±)=H h ± (r/2) H v + E_±, quad norm(E_±)<=L r/64.
$
In coordinate $k$ the signed main term has magnitude greater than
$L r/20$, while the two errors together have magnitude at most
$L r (1/32+1/64)<L r/20$. Thus $F_k$ changes sign on a segment
inside the ball.

== The one-dimensional input

On any fixed line, write $t$ for arclength, $a_i$ for the projected
site coordinates and $b_i$ for the perpendicular distances. Each
Cartesian component of $F$ is a linear combination of
$
  R_i^(-3/2), quad (t-a_i) R_i^(-3/2), quad R_i=(t-a_i)^2+b_i^2 .
$
Group equal profiles. #link("https://arxiv.org/pdf/2609.00336#page=2")[Oliveira, Theorem 2]
with exponent one gives at most $2N-1$ distinct zeros off the sites
for each nonzero combination, including when some $b_i=0$. A component
that vanishes identically cannot supply a sign change. Disjointness
therefore limits each ray to detecting at most $3(2N-1)$ assigned balls.

== Averaging over directions

For uniform $v$ on the sphere, the angular cap above has probability
$(1-sqrt(1-s^2))/2 >= s^2/4$ with $s=r/(32d_j)$. This is at least
$(r/D(x))^2/(4096 dot 9)$. Sum these probabilities over the balls
assigned to each site, then over all $N$ sites. The ray bound gives
(1) since $3 dot 4096 dot 9=110592$.

In particular at most $110592 N(2N-1)/eta^2$ chosen equilibria have
$r_x>=eta D(x)$ for $eta>0$. An unweighted count still requires
control of smaller radii and zeros with $D F(x)=0$.
