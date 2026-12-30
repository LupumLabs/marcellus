#set document(title: "Large reachable sets in Coulomb transfer graphs")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ct = link("maxwell-contact-transfers.typ")[contact transfer test]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let ii = math.upright("i")
#let Im = math.op("Im")
#let Re = math.op("Re")
#let span = math.op("span")
#let diag = math.op("diag")

= Large reachable sets at weak contacts

In the #ct it suffices in one regime to bound
the number of weak labels reachable from any
one label, possibly after a small deletion.
We construct positive charges for which the
reachable sets can still have linear size after
any such deletion.

*Theorem.* For all sufficiently large $m$ take
$n=1001m+1$. There are $n$ distinct sites in
the real unit ball with four-column margin
$L=C log n$ including infinity, in the notation
of the #pa. The anchor has strength one,
$m$ weak sites have strength $e^(-n)$, and the
other strengths belong to $[1/8,3/4]$.

For every
$
                     C_* log n<=T<=n/20,                     quad (1)
$
deleting any at most $m/4$ weak labels in the
test leaves some vertex reaching at least $m/4$
vertices. The constants are absolute. In fact
we can prescribe *any* $40m$ distinct unordered
pairs on the weak labels and obtain the directed
edges both ways on every prescribed pair still
present. We will choose the pairs to get the
deletion conclusion.

Each of these edges can use two exact contacts,
switch count zero on the stronger charges, and
a simple zero of their field. We also produce
actual transfers on polar curves through simple
zeros of the full field. Those starts are
nonreal. The construction allows separate local
pieces for different edges. This distinction
matters for applications to the real count.

#pagebreak()
= Coordinates and the stronger conclusion

Take the anchor $p_1=(0,0,1/2)$ and use physical
complex coordinates $x$ with
$
 Q_l=(x-p_l) dot (x-p_l), quad R_l^2=Q_l, quad
 G_l=Q_l/Q_1, quad v_l=R_l/R_1 .
$
The dot product is bilinear. Use Hermitian norms.
Where the distances are nonzero put
$
 F=sum_l q_l frac(x-p_l,R_l^3), quad
 H=R_1 (F,-(x-p_1) times F).
$
This is the normalized field of the #pa at
$z=(x-p_1)/Q_1$. In particular the test with
the stronger field alone uses the same formula
with the sum restricted. Our neighborhoods have
$abs(Q_1)$ bounded above and away from zero.

*Polar conclusion.* For each prescribed pair
$i,j$ there are five distinct simple full-field
zeros near its two-contact witness. For a set
of unit complex row pairs $a,b$ of probability
tending to one under independent uniform choices,
all these zeros are regular on $a H=b H=0$.
From each one, for both orders of the pair and
each $T$ in (1), a path on the smooth polar curve
stays in
$
                          norm(H)<e^(-T-1)
$
and reaches, with $s_l=-log abs(G_l)$,
$
                s_i=T, quad s_j>=n/3, quad
                    s_l<=C log n quad (l!=i,j).               quad (2)
$
Thus these are actual points of the small field
regions used in the test. One can also require
the simultaneous area bounds from the #pa.

We write $P(n)$ for varying absolute polynomial
upper bounds. We choose $C_*$ sufficiently large
after the exponents in those bounds.

#pagebreak()
= Pairs and their circles

There is a list of $40m$ pairs joining every two
disjoint subsets of size at least $m/4$ by some
edge. Indeed sample $40m$ independent uniform
unordered pairs. For two fixed such sets the miss
probability is at most $(7/8)^(40m)$. There are at
most $3^m$ choices of the sets. Remove duplicates
and fill with unused pairs. After a deletion as
on page one, if all components have size below
$m/4$, collect whole components until reaching
size $m/4$. This gives a set of size below $m/2$
with no edge to the remaining set of size at least
$m/4$, a contradiction.

Put the weak sites at
$
             p(t)=(t,t^2,t^3)/20, quad t=h/m,
                                     quad 1<=h<=m.
$
For a prescribed pair $e$ use its midpoint $o$,
half-length $r$ and unit chord direction $u$.
Take a unit normal $N$ perpendicular to $u$ and
complete with a unit vector $v$ so $u,v,N$ are
orthonormal. Use
$
         x_e=o+ii r N, quad c(theta)=o+r U(theta),
              quad U(theta)=u cos theta+v sin theta .
$
The real sites null to $x_e$ are the points $c(theta)$
on this circle.
In particular the two endpoint vectors $x_e-p_l$
are $r n_l$ where $n_l=plus.minus u+ii N$.
Here $c/m<=r<=1/10$, and $abs(Q_1)$ satisfies
the bounds of page two by the size of the circle.

For every other weak site $p_l$,
$
       abs(Re Q_l (x_e))=abs((p_l-p_i) dot (p_l-p_j))>=c/m^2.
$
Indeed the coordinate differences in each factor
all have the same sign, and one may keep just
the first coordinate.

#pagebreak()
= Twenty-five stronger sites per pair

On each circle use the five directions
$theta_k=2 pi k/5$, $0<=k<5$. Near each one we
will place five sites with
$
       G_l (x_e) approx delta exp(2 ii phi_h), quad
            phi_h=h pi/6, quad 1<=h<=5, quad delta=m^(-50).
$
First choose one base point in a sufficiently
small fixed arc around each direction, with
$abs(Re Q_l (x_(e')) )>=m^(-10)$ for its squared
distance to every *other* witness. Here the index
$l$ denotes the proposed point.

Indeed on the circle each of those real parts
is a trigonometric polynomial of degree at most
one, of supremum at least $c/m^2$ by evaluating
at an endpoint outside the other pair. For a
polynomial of this kind normalized to supremum
one, the angular length where its modulus is
below $h$ is at most $C sqrt(h)$ for small $h$.
Rotate to a constant plus a cosine multiple.
If the multiple is below $1/4$ in modulus there
are no such points. Otherwise use the inverse
cosine, which is Hölder of exponent $1/2$. Thus
the excluded length is $O(m^(-3))$ even after
summing over the other pairs.

At a chosen base point with unit direction $U$
place a site $o+R U+y N$ for each target
$D=Q_1 (x_e) delta exp(2 ii phi_h)$. Set
$
           y=-frac(Im D,2r), quad R=sqrt(r^2+Re D-y^2).
$
Its squared distance at $x_e$ is exactly $D$
since it equals $R^2+y^2-r^2-2 ii r y$. The
displacement is $O(delta/r)$.

#pagebreak()
= Enforcing the margins

Move each new site further by at most $delta^2$
to a rational grid of spacing $m^(-110)$, keeping
the anchor and weak sites fixed. The original
weak sites have no coplanar four by the Vandermonde
determinant. Also no three of them are coplanar
with the anchor. In the coordinates before the
factor $1/20$, the plane through three parameters
has equation
$
                  Z-e_1 Y+e_2 X-e_3=0
$
with $e_j$ the elementary symmetric functions of
those parameters. At the anchor this is
$10-e_3!=0$.

Now choose each new point off the planes through
all earlier triples. There are $O(m^3)$ planes
and an available grid cube of side at least
$c m^(10)$ in grid units. Each plane uses at most
the square of the number of grid levels per side.
This preserves the condition on coplanarity and
therefore also excludes three collinear sites.
All points stay inside the unit ball. The common
denominator is polynomial in $m$, so nonzero
minors of the lifted columns give polynomial
lower bounds for their least singular values.
For four sites use affine independence and with
infinity use noncollinearity. This proves the
required margin.

At each witness the intended values of $G_l$
for its own group now have relative error
$O(delta)$. Every other stronger site has
$abs(G_l)>=c m^(-10)$, as do all the other weak
sites. For all nonzero ratios there use the
roots
$
        v_l=sqrt(abs(G_l)) exp(ii (arg G_l)/2),
                              quad 0<=arg G_l<2 pi ,
$
and choose a square root $R_1$ at each witness.
Thus the sign list of the stronger sites is
constant in every cyclic order.

#pagebreak()
= Interpolating values and derivatives

Let $F_S$ be the sum for the stronger sites,
including the anchor. In the frame $u,v,N$ put
$
             M=diag(1,-2,1).
$
At each witness we prescribe
$
       F_S=0, quad D F_S=mu M, quad
                   mu=-frac(3 r^2 tau,R_1^5 delta^(5/2))       quad (3)
$
with one sufficiently small absolute $tau>0$.
These are linear constraints in the real weights.
The derivative is symmetric and trace free,
since for a single term of weight one it is
$
           frac(I,R_l^3)-frac(3 d_l d_l^t,R_l^5),
                                      quad d_l=x-p_l .
$
Thus each witness imposes sixteen real conditions.
Multiply its two rows of blocks by
$
            R_1^3 delta^(3/2)/r, quad
                  -R_1^5 delta^(5/2)/(3r^2)
$
respectively, giving the target $(0,tau M)$.

For the group at this witness the scaled columns
in that frame are close to
$
         (e^(-3 ii phi_h) w_k,
                    e^(-5 ii phi_h) w_k w_k^t), quad
                w_k=-U(theta_k)+ii N.                        quad (4)
$
Indeed $d_l/r$ differs from $w_k$ by at most the
arc width plus $O(delta/r^2)$, and the identity
term after scaling is $O(delta/r^2)$. The root
angles are stable by the strict angular choices.
Columns of all other groups and the anchor have
total norm $o(1)$ per witness, even using the
worst denominator $c m^(-10)$, $r>=c/m$ and
$O(m)$ sites.

#pagebreak()
= Positive weights

For fixed $k$, the five phase columns
$
         (e^(-3 ii phi_h),e^(-5 ii phi_h))
$
span $CC^2$ over the reals. For the cosine rows
take the pairs at $pi/6,pi/3$ and their reflections
about $pi/2$, using differences. For the sine
rows use sums. The cosine vectors at these two
angles are $(0,-sqrt(3)/2)$ and $(-1,1/2)$, and
the sine vectors are $(1,1/2)$ and $(0,-sqrt(3)/2)$
before the minus signs. The positive weights
$
                    (1,sqrt(3),2,sqrt(3),1)/4
$
annihilate both phase sums.

The $w_k$ span $CC^3$ and $w_k w_k^t$ span the
trace-free symmetric matrices. Indeed a linear
form evaluated on $w_k$ uses the independent
functions $1,cos theta,sin theta$. For a quadratic
form the five frequencies through order two are
independent on the five equally spaced angles
by the Fourier matrix. Vanishing of the first
harmonics kills the two mixed terms involving
$N$. Vanishing of the second forces a scalar
horizontal block, and the constant term then
gives the same diagonal entry at $N$. Thus only
multiples of the trace functional vanish on all
five matrices.

Consequently (4) has a fixed bounded real right
inverse on the sixteen-dimensional target.
Take its direct sum with the maximum norm across
groups. The actual scaled map differs in operator
norm by an arbitrarily small fixed constant, by
first taking small arcs and then large $m$. It
therefore still has a bounded right inverse by
the geometric series.

#pagebreak()
= Exact edges

Keep the anchor weight one and start the other
stronger weights at the positive values on page
seven. The scaled residual is bounded, in maximum
norm, by $C tau$ plus an arbitrarily small constant.
The right inverse thus corrects it exactly with
each change below $1/8$, taking all these constants
small enough. This gives (3) simultaneously.
All remaining strengths are $q=e^(-n)$ on the
weak sites.

The stronger labels of the #ct are exactly the
ones used in $F_S$ throughout (1). At each pair
witness all its other squared distance ratios have
moduli at least $c m^(-50)$. Consequently (1) of
that test holds after taking $C_*$ large, with
the two labels alone as contacts. The sign choice
of page five satisfies its switch restriction.
By (3) the tested vector itself is zero, giving
the two directed edges with no error. This proves
the reachability assertion on page one, including
after deletion. The vanishing is transverse since
$mu M$ is invertible.

== The two contact directions

At a witness we have the identities
$
      n_l^t M^(-1) n_l=0 quad (l=i,j), quad
                         n_i^t M^(-1) n_j=-2 .                quad (5)
$
Indeed $M$ acts as the identity on the chord and
normal directions. Thus the response to a force
along one of the two contact columns is tangent
to its own contact divisor and transverse to the
other. We show that these identities give the
polar conclusion, now including all the charges.

#pagebreak()
= Scaling about one witness

Fix the order $i,j$ and the roots at the other
labels as on page five. In a ball of radius
$1/P(n)$ at $x_e$ they extend holomorphically,
with values, inverses and any fixed number of
derivatives bounded by $P(n)$. This follows
from their polynomial separation from zero.
In this ball the stronger field has expansion
$
         F_S (x)=mu M(x-x_e)+O(P(n) norm(x-x_e)^2) .
$
The other weak labels beyond the two contribute
$O(P(n) q)$. We have both $abs(mu)$ and its
reciprocal bounded by $P(n)$.

Choose a fifth root
$
                       l^5=q r^2/mu .
$
Here $r$ is the circle radius for this pair.
For a parameter $s>=1$ use
$
      t=l^2 s^(6/5), quad x=x_e+(t/r) Y, \
      R_i=l s^(3/5) Z, quad R_j=l s^(-2/5) Z .                 quad (6)
$
These formulas also allow complex $s$ near one.
The ratio of the two roots is $s$. Use the scaled
field $B=r F/(mu t)$. The contact equations and
field are
$
 Z^2 &=2 n_i dot Y+(t/r^2) Y dot Y, \
 s^(-2) Z^2 &=2 n_j dot Y+(t/r^2) Y dot Y, \
 B &=M Y+(n_j+s^(-3) n_i)/Z^3+E .                             quad (7)
$
For $Y,Z,1/Z$ bounded by any fixed polynomial,
$E=O(P(n) abs(t))$ as long as $abs(t)$ is
sufficiently small by a polynomial factor.
Indeed $q r^2=mu l^5$, so the terms from $r n_i$
and $r n_j$ give exactly the indicated fractions.
The remaining linear terms have size at most
$P(n) abs(t)$ and $q/abs(t)<=P(n) abs(t)$.
These bounds hold also for first derivatives
in $Y,Z$ by the same estimates or Cauchy.

#pagebreak()
= Five simple zeros

In (7) first solve the full field system with
$s$ free near one. Omit the terms containing
$t$ on the first two lines and put $E=0$.
Using the last line to eliminate $Y$ at $B=0$,
equations (5) give
$
                          Z^5=4, quad s^(-2) Z^5=4s^(-3).
$
Thus $s=1$ and all five roots are simple. Indeed
after multiplication by units the two equations
become $Z^5=4$ and $s=1$, and the first elimination
uses the invertible matrix $M$.

In fixed small disjoint neighborhoods of these
five solutions the omitted terms and their first
derivatives are $O(P(n) abs(l)^2)$, also for $s$
derivatives by holomorphic continuation. Each
solution persists with this bound on its change
and remains simple, by the implicit function
theorem or iteration using the inverse linearization.
In particular both indicated roots are nonzero.
The transformation (6) is invertible near each
point in the ambient variables $(x,R_i,R_j)$,
first recovering $s=R_i/R_j$. Multiplying equations
by the nonzero scaling factors preserves simplicity.
The two distance equations are unramified, so
these are simple full-field zeros on the original
graph. All are nonreal since $norm(Im x_e)=r$
and the changes are exponentially small.

For the reverse order use the same $l$. The five
limiting points in these coordinates correspond by
$s mapsto 1/s$, with the two roots equal in the
limiting scale. Thus local uniqueness gives the
same five full zeros for either order. Witnesses
from different pairs are separated by inverse
polynomial distances by the estimate at the
other weak labels on page three.

#pagebreak()
= Choosing the polar rows

For field vectors $f$ use the two-row map
$
   A(x)f=mat(a;b) (f,-(x-p_1) times f), quad A=A(x_e).
$
Here the rows act on the displayed six-vector.
Let $w$ be a unit vector in $ker A$ and put
$
          b_l=n_l^t M^(-1) w quad (l=i,j).
$
With probability tending to one, simultaneously
at all witnesses, $A$ has a right inverse of norm
at most $P(n)$ and
$
                        abs(Im(b_i overline(b_j)))>=1/P(n).    quad (8)
$

To see this, first take independent standard
complex Gaussian rows before normalizing. At
one witness the resulting matrix has the law
$D U$ with $D$ a standard two by three Gaussian
matrix and $U$ a fixed invertible three by three
matrix of bounded condition and bounded inverse.
Indeed the covariance is the Gram matrix of the
embedding on page two without $R_1$, whose
singular values are bounded above and at least
one. The row norms before normalization are at
most $n$ except with exponentially small probability.
The first row of $D$ has norm at least $n^(-4)$
and the second has distance at least $n^(-4)$
from its span except with probability $O(n^(-8))$,
by testing one independent complex Gaussian
coordinate in the orthogonal space. Together
with the upper norm bound this gives the right
inverse estimate also after row normalization.

The kernel line has the distribution of the span
of $U^(-1) g$ for a standard complex Gaussian
three-vector $g$, by unitary invariance. This
permits a separate probability estimate for (8),
which is invariant under phase choices.

#pagebreak()
= A uniform polar family

Evaluate the two functionals for $b_i,b_j$ on
$U^(-1) g$ before normalization. The resulting
complex Gaussian pair has covariance bounded
above and below since the functionals are
uniformly independent. Conditional on the second
value $z$, the imaginary part of the first times
$overline(z)$ has real density bounded by
$C/abs(z)$ for $z!=0$. This follows by orthogonal
projection of the Gaussian coefficient vectors.
The reciprocal is integrable in the plane against
the second Gaussian density. Hence the probability
of modulus below $n^(-5)$ for this imaginary
part is $O(n^(-5))$. The normalizing vector
has norm at most $C n$ except with exponentially
small probability. This proves (8) after the
union bound over all pairs. The simultaneous area
event can be included by page thirteen of the
#pa. Its union bound for the mean logarithms
fails with probability at most $e^(-n)$ upon
increasing the absolute constant there.

Now put $A(x) B=0$ in (7) and fix $s>=1$. To
obtain the leading equations replace $A(x)$ by
$A$, drop the terms in $t$ and put $E=0$.
For some scalar $d$ this gives
$
      Y=M^(-1) (d w-(n_j+s^(-3) n_i)/Z^3) .
$
The two remaining equations by (5) are
$
       Z^5=2d b_i Z^3+4, quad
       s^(-2) Z^5=2d b_j Z^3+4s^(-3).
$
Therefore
$
             Z^5=4 frac(b_j-b_i s^(-3),b_j-b_i s^(-2)) .       quad (9)
$
At $s=1$ we recover the five solutions of page ten.
We next continue them through the whole range needed.

#pagebreak()
= Stability for large root ratios

For every $0<=y<=1$ we have
$
                   abs(b_j-y b_i)>=1/P(n)
$
by (8), multiplying by $overline(b_i)$ and taking
imaginary parts. Thus (9) has five continuous
root choices over $1<=s<infinity$, with $Z,1/Z$
polynomially bounded. The same bounds hold on a
complex disk of radius $1/P(n)$ at $s=1$ by
continuity with polynomial derivative bounds.
For the leading solutions $norm(Y)<=P(n)$, and
$
                   abs(d)<=P(n) abs(s)^(-2)
$
by the second equation above (9).

The Jacobian in $(Y,Z)$ of the two contact and
two polar equations of the leading system has
inverse bounded by $P(n)$. In fact the elimination
on page twelve with right-hand errors in the polar
rows first adds a bounded linear correction to
$Y$ of size at most $P(n)$ times these errors,
by the right inverse of $A$. In the two remaining
equations use $d Z^3$ as an independent variable.
The determinant in the variables $Z^5,d Z^3$
has modulus $2 abs(b_j-b_i s^(-2))$. Changing
back has inverse differential bounded by $P(n)$.
This proves the estimate, including the complex
disk near one after shrinking it.

Thus for $abs(t)<=1/P(n)$ sufficiently small, (7)
with $A(x) B=0$ has unique nearby solutions with
changes $O(P(n) abs(t))$. Indeed on inverse
polynomial balls the second derivatives of the
leading system are bounded by a polynomial, and
the perturbation including its first derivatives
has the stated size by page nine and linearity
of the change in $A(x)$. Iterating with the leading
inverse linearization gives a contraction on
smaller inverse polynomial balls. The resulting
branches are regular and continue by uniqueness.

#pagebreak()
= Paths from the full zeros

For each order and each of the five full zeros,
its value of $s$ differs from one by at most
$P(n) abs(l)^2$. It belongs to the nearby polar
branch on page thirteen by uniqueness. First
continue to $s=1$ on the short complex segment
and then along the real interval of $s$ until
$
                            abs(t)=10 e^(-T).
$
We may use this whole interval in (6) since
$abs(l)^2=e^(-2n/5)$ times a factor bounded above
and below by polynomial bounds. The initial
$abs(t)$ is much smaller than the target by (1).
Take $C_*$ large enough for the final value also
to lie within the polynomial smallness requirements.
Along these paths all roots are nonzero and the
rank assertion on page thirteen gives smoothness
by the invertibility of (6).

The scaled field satisfies
$
          norm(B)<= P(n) (abs(s)^(-2)+abs(t))
$
by the leading field $d w$ and the perturbation
estimate. Hence
$
      norm(H)<=P(n)(abs(l)^2+e^(-2T))<e^(-T-1).
$
Here $abs(t) abs(s)^(-2)=abs(l)^2 abs(s)^(-4/5)$
and the physical scaling costs only polynomial
factors. The bounds include the initial short
segment.

Throughout, $abs(G_j)<=P(n) abs(l)^2$, and
$abs(G_i)=abs(t) abs(Z)^2/abs(Q_1)$. At the
far end $s$ is exponentially large, so
$abs(Z)^5=4+o(1)$ by (9) and page thirteen.
Since $abs(Q_1)<1$ here, $abs(G_i)>e^(-T)$.
At the full zero it was much smaller. Continuity
gives (2). The other labels retain their
polynomial clearance since the whole path
remains polynomially close to $x_e$ to as high
a power as needed by taking $C_*$ large.

#pagebreak()
= Scope of the obstruction

In particular for any choice of threshold with
$C_* log n<=T=o(n)$ the graph on this array can
retain a linear reachable set after any deletion
of $o(n)$ labels among the weak sites. This is
a statement at the specified logarithmic site
margin. As in the #ct one may enlarge that margin
parameter by an absolute constant factor so its
lower threshold condition includes the requirement
$T>=C_* log n$.

The witnesses on page eight are exact zeros of
the stronger field. The paths on page fourteen
show that requiring actual points of a polar
curve and small field throughout a local transfer
can still allow the prescribed graph. For example
one can traverse from a point of (2) through
a simple nonreal zero to a point with the two
roles reversed. The graph test itself only needs
the exact witnesses and does not require the paths.

There are two important limits. First, no path
has been obtained from a physical zero into these
neighborhoods. Second, even two edges sharing
a label can have their witnesses and paths in
disjoint neighborhoods. A test requiring successive
transfers to occur in a common small-field
component would need a different analysis.
Consequently this example does not imply a large
real count or rule out improved bounds using
such a component condition.

All arguments here are on paper.
