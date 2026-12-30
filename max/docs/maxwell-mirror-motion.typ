#set document(title: "Splitting high-degree Coulomb arcs under arbitrary motion")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let cc = link("maxwell-contact-curves.typ")[the contact curve argument]
#let PP = math.bb("P")
#let grad = math.nabla
#let ord = math.op("ord")
#let deg = math.op("deg")
#let re = math.op("Re")

= Splitting high-degree Coulomb arcs

Take $n=2N$ distinct sites in $RR^3$ in pairs $p_i, p'_i$
exchanged by reflection in a plane or inversion in a sphere $S$.
No pair lies on $S$. On $S$ write
$
     norm(x-p'_i)=kappa_i norm(x-p_i), quad kappa_i>0.
$
Thus $kappa_i=1$ for a plane. Take any nonzero real $q_i$
and $q'_i= -kappa_i q_i$. The potential
$
 V(x)=sum_i (q_i/norm(x-p_i)+q'_i/norm(x-p'_i))
$
vanishes on $S$. Equilibria are zeros of its gradient off the
sites. Assume that no two whole pairs lie on a line and no
three whole pairs lie on a circle.

Look at the equilibria on $S$ where the normal derivative of
$V$ has a simple zero as a function on $S$. Each lies on one
smooth local arc. Measure its degree by complex irreducible
closure after adjoining $x dot x$ to the coordinates.

*Theorem.* Let $K$ be any compact subset of these points where
the degree is greater than $10 000 N$. There are a neighborhood
of $K$ and a neighborhood of the given array such that every
array in the latter has at most
$
                60 N^2 2^N                                  quad (1)
$
isolated equilibria in the former. The count also bounds the
sum of multiplicities of isolated complex zeros nearby on
the local physical sheet.

All sites and strengths may move independently. There is no
regularity, direction, rate or relative scale condition on the
perturbations. The neighborhoods can depend on the original
array and on $K$. The result is local and is proved on paper.

#pagebreak()
= Why the high-degree case

The exceptional surfaces in #cc are mirrors with all sites
paired and complete cancellation on the chosen sheet. The
examples there on pages 16 and 17 give plane mirrors with
physical arcs of degree at least
$
                         3(N-1) 2^(N-1).
$
These exceed our threshold for $N>=13$. A simple zero of the
normal derivative on the mirror corresponds to spatial Hessian
rank two. The reflection examples have such arcs.

For comparison, that note controls births on rank-two arcs
under a change of one strength or a generic motion of one
site. The problem with arbitrary motions is that the first
variation of the potential can be constant on the whole arc.
Even detecting the order of the first effective change along
a prescribed parameter can cost arbitrarily much. A motion
of a single charge can start with $t^j$ for any $j$.

Here a rigidity theorem resolves the issue for high degree.
An infinitesimal motion invisible on even one such arc must
preserve the cancellation to first order on a moving mirror.
We prove this by interpolation on $S$. Contacts between
different motion classes form matchings and permit only one
tangent direction. The number of classes and their sizes
need no restrictions.

Then, for each nearby array, the first pair determines an
exact comparison mirror. The deviations of the other pairs
from reflecting across that mirror supply the right unit
of smallness, even if much smaller than the original
displacements. In this unit the first variation always
suffices. Its derivative can be counted using just one
radical per pair, giving the exponential base $sqrt(2)$ in
the original number of sites.

This argument treats neither all low-degree arcs nor points
where the whole Hessian vanishes. It gives no estimate for
roots far from the chosen compact set.

#pagebreak()
= Coordinates on the mirror

Write $X=(h,y,w)$ with $y$ a triple. Use the real bilinear
form and its complexification
$
 B(X,tilde(X))=h tilde(w)+w tilde(h)-2y dot tilde(y).
$
The quadric $Q$ of null lines in $PP^4$ contains the affine
chart $X(x)=(1,x,x dot x)$. Set
$
  ell_p (X)=B(X(p),X), quad m(X)=B(U,X),
$
where $m(1,x,x dot x)=0$ defines $S$. We take a fixed real
nonzero defining form. Its vector $U$ satisfies $B(U,U)<0$
by the plane or positive-radius sphere equation. Use $S$
also for $Q ∩ {m=0}$, a smooth complex quadric surface.

Reflection in $U^perp$ sends the null line of $p_i$ to that
of $p'_i$. Indeed for $m(1,x,x dot x)=norm(x-c)^2-R^2$
the reflected vector
$
        X(p_i)-2 frac(m(X(p_i)),B(U,U)) U
$
has first coordinate $norm(p_i-c)^2/R^2$, and dividing by
it gives inversion. For a plane the first coordinate stays
one and the spatial part is the ordinary reflection. Thus
$
        ell_(p'_i)/kappa_i^2 = ell_(p_i)+b_i m, quad
        b_i= -2 frac(m(X(p_i)),B(U,U)) != 0 .                 quad (2)
$
In particular the first coordinate before division is
$1/kappa_i^2$. All formulas vary smoothly for nearby mirrors,
including across the plane case, since all the images are
finite at the base array.

Put $g_i=ell_(p_i)|_S$ and $c_i=q_i b_i/2$. At a physical
point take $h=1$ and positive square roots $r_i=sqrt(g_i)$.
By (2) the full spatial differential on $S$ is
$
 dif V = G dif m, quad G=sum_i c_i/r_i^3 .                     quad (3)
$
Here $m$ in the differential is evaluated in the affine chart.

#pagebreak()
= Incidence hypotheses and local arcs

The forms $g_i$ on $U^perp$ correspond to the orthogonal
projections of $X(p_i)$ there. These vectors have positive
square in signature $(1,3)$. Any two are independent. Otherwise
their spans with $U$ agree, and the two null lines in that
two-space give the same pair. Thus $g_i=g_j=0$ on $S$ consists
of two nonreal conjugate points with independent local
coordinates $g_i,g_j$ in a trivialization. Indeed the
orthogonal two-space is negative definite over the reals.

These points have $h!=0$. If $h=0$, the vector $y$ is null
and orthogonal to every difference of the four real sites by
(2). Those differences span at least a plane, which forces
$y=0$ and then $w=0$. Also any three $g_i$ are independent.
Otherwise the six site columns $X(p)$ span at most three
dimensions together, so the six sites lie in a plane and
on a circle in it. To see this, their affine span has dimension
at most two and cannot be a line. Their last coordinate is
then affine on the plane, giving the circle. Independence
implies no triple meeting on $S$ since the orthogonal line
has negative square.

At a zero of (3) with $d_S G !=0$, the physical Hessian has
zero tangent block and nonzero mixed row, hence rank two.
The local complex arc of $G=0$ is smooth. Its projected
closure $C subset S$ is an irreducible algebraic curve. Indeed
the equations with $r_i^2=g_i$ are algebraic on $h=1$,
the lift is étale off the divisors, and the germ is a smooth
point of the lifted zero set. Take the closure of the
projection of its irreducible component.

We will use exactly the geometric facts above about the
forms, their intersections and infinity. No genericity of
the weights or irreducibility of the entire zero set of
(3) is needed.

#pagebreak()
= Rigidity on one arc

*Lemma.* Take arbitrary real linear forms $M_i$ on $U^perp$.
Suppose that in the affine chart $h=1$ the function
$
                   H=sum_i frac(c_i M_i,r_i^3)               quad (4)
$
is constant along one of the arcs on page four. If its
projected degree is greater than $10 000 N$, then all the
forms $M_i$ are identical.

*At infinity.* Use the compact normalization of the lifted
curve to continue the equations. In a local nonvanishing
projective frame let $s_i^2=g_i$, with signs continued from
the given sheet. One may take the local parameter to a
further square root as needed. Then
$
             sum_i c_i/s_i^3 = 0, quad
             H=sqrt(h) sum_i frac(c_i M_i,s_i^3).
$
A zero of one $g_i$ requires a zero of another since a
single divergent term in the first sum is impossible.
All such contacts are finite by page four. There is at least
one point at infinity since $C$ has positive degree and is
not contained there. Hence the constant in (4) is zero.
In particular both sums without the $sqrt(h)$ factor vanish.

At a contact of $i,j$ use $h=1$ and set $u=g_i$. Along the
branch the other terms stay bounded, so
$
        c_i/r_i^3 + c_j/r_j^3 = O(1).
$
It follows that
$
       g_j = lambda u+O(abs(u)^(5/2)), quad
       lambda^3 = c_j^2/c_i^2.                              quad (5)
$
Indeed dividing by the first term gives an error
$O(abs(u)^(3/2))$, and the three possible cube roots are
distinct. These conclusions on the projection hold along
every branch since the lifted normalization maps onto the
normalization of $C$.

#pagebreak()
= Mixed contacts are matchings

Group the labels into $l$ blocks of identical forms $M_i$.
A contact of $i,j$ from different blocks is called mixed.
Subtracting $M_j$ times the first sum on page five from the
second gives
$
                    M_i-M_j= O(abs(u)^(3/2))
$
there. The difference vanishes at the contact and, by
reality, at its conjugate. These two points span the
projective line cut out by $g_i=g_j=0$ in the ambient
three-space of the mirror. Therefore
$
                    M_i-M_j=a g_i+b g_j
$
for real $a,b$. By (5), $a+b lambda=0$. The difference is
nonzero as a form, so both coefficients are nonzero and
$lambda$ must be real. It is the unique positive root.

In particular at a mixed contact there is *one* possible
direction in (5). Moreover, between any two blocks the
pairs of labels with a contact on $C$ form a matching.
Indeed if one label $i$ met two labels $j,k$ in the other
block, $M_i-M_j=M_i-M_k$ would have both representations.
This contradicts independence of $g_i,g_j,g_k$.

== The cost at a point

For an integer $m_0>=1$, prescribe order at least
$m_0 ord u$ on every branch through the point. In the
coordinates $g_i,g_j$ and a local trivialization, require
the degree $a$ homogeneous Taylor term for $0<=a<m_0$ to
vanish to order $ceil(frac(2(m_0-a),3))$ at each of the allowed
directions on the projective line. This suffices by (5).
For $s=1$ or $3$ directions the number of linear conditions
on a section is at most
$
  sum_(0<=a<m_0) min(a+1,s ceil(frac(2(m_0-a),3)))
       <= frac(s,3+2s) m_0^2+4m_0 .                        quad (6)
$
Integrate $min(t,2s(m_0-t)/3)$ for $0<=t<=m_0$.
On each unit interval the summand is at most the integrand
plus four. The two quadratic costs are $1/5$ and $1/3$.

#pagebreak()
= Balancing the interpolation costs

Suppose $l>=2$. In a block of size $b$ give every label
the same weight $w_b=max(1,frac(4N,l b))$. Denote its total
by $a_b=b w_b$ and let $T$ sum these totals over all blocks.
Repeated sizes are counted once per block. Then
$
                          4 N<=T<=5 N.
$
At each contact point for labels $i,j$ use the sum of their
weights as the target, before rounding. Let $P$ sum the
quadratic terms in (6) for these targets. Each pair of
labels supplies at most two contact points.

Within a block the cost is at most
$
             frac(2,3) binom(b,2) (2w_b)^2
                      = frac(4,3) (1-1/b) a_b^2 .
$
Between two blocks of sizes $b<=d$, the matching gives cost
$
                    <= frac(2,5) b (w_b+w_d)^2.
$
This is at most $4/5 (a_b^2/b + a_d^2/d)$ by squaring,
and also at most $8/5 a_b a_d$ since $w_d<=w_b$ and
$a_b<=a_d$.

For $l=2$ or $3$ the block totals are all $a=frac(4N,l)$.
The first mixed bound gives
$
 P<= a^2 (frac(4l,3) + (frac(4(l-1),5)-frac(4,3)) sum_b 1/b)
       <= frac(2,3) T^2 .
$
For $l>=4$ each block total is at most $T/4$. The second
mixed bound gives
$
 P <= frac(4,5) T^2 + (frac(4,3)-frac(4,5)) sum_b a_b^2
    <= frac(14,15) T^2 .                                     quad (7)
$
The weights let the same estimate cover one very large
block paired with several small ones.

#pagebreak()
= The degree cutoff

Put $W_i=ceil(1000 w_b)$ for a label in a block of size $b$.
For each contact of $i,j$ apply (6) with $m_0=W_i+W_j$.
The quadratic terms have grown by at most $1001^2$ and
the linear error adds at most a fraction $20/2000$ since
$m_0>=2000$. Thus the total number of conditions is at most
$
                1.01 dot 1001^2 dot frac(14,15) T^2
                       < (990 T)^2 .
$
On the quadric surface $S$, forms of degree $e=floor(990 T)$
give a space of dimension $(e+1)^2$, by subtracting the
multiples of the quadric equation. Hence one such form,
nonzero on $S$, satisfies the conditions.

Write $d=deg C$. On its normalization each $g_i$ has zeros
of total order $d$. At each such point exactly two vanish
and their orders agree by (5). Thus if the interpolated form
did not vanish identically on $C$, the imposed orders would
sum to at least
$
                 d sum_i W_i >= 1000 T d > e d ,
$
impossible for a form of degree $e$. Therefore $C$ is
contained in a proper section of $S$ and
$
                   d<=2e<=9900N.
$
This proves the lemma.

In particular, for $deg C > 10 000 N$ the kernel in (4)
modulo constants has dimension exactly four. It consists of
the common linear forms, since any such form multiplies (3)
and gives zero. At lower degree the matchings and the relations
on $M_i-M_j$ on page six remain necessary. The Taylor
conditions used for (6) are only sufficient. We may no
longer conclude that all the forms agree.

#pagebreak()
= Infinitesimal changes of the array

Consider a general velocity in the space of arrays. Its
first variation of $V$, restricted to the mirror at $h=1$,
is exactly (4), with the forms given by
$
 c_i M_i =
    (dot(q)_i + dot(q)'_i/kappa_i) g_i
     + q_i/2 (frac(dot(ell)_(p'_i),kappa_i^2)
                   -dot(ell)_(p_i))|_(U^perp).               quad (8)
$
Here each dot on a distance form means differentiation in
the site position. The factors $kappa_i$ on the right are
held fixed at their base values.

If only the primed member of a pair varies, (8) identifies
its four real velocity coordinates with the four coefficients
of $M_i$. Indeed, before restriction, $ell_(p'_i)$ and its
three site derivatives are independent by the displayed
coordinates of $X(p)$ on page three. They all vanish at
$X(p'_i)$ by nullity and differentiation. Thus their span
does not contain $m$, and they remain independent on
$U^perp$. The scalar factors in (8) are nonzero, using
$ell_(p'_i)|_(U^perp)=kappa_i^2 g_i$.

For a motion maintaining perfect cancellation as the
mirror itself varies, differentiating (2) and
$q'_i= -kappa_i q_i$ gives $M_i=dot(m)|_(U^perp)$ for
every $i$. Conversely choose any lift $dot(m)$ of a common
form, move the unprimed sites and strengths at the
prescribed velocities, and generate their partners by the
moving mirror. Uniqueness for the primed velocities shows
this realizes the given tangent vector.

Thus on a high-degree arc an arbitrary first variation
constant along the arc is tangent to the family of
cancelling arrays. For the application it suffices to
know that a nonzero velocity moving only primed members
and fixing the first pair cannot give such a constant.

#pagebreak()
= Removing the motion of the mirror

For a nearby real array, put tildes over the data. From
its first pair form the new mirror with equation
$
 tilde(m) =
 frac(1,b_1) (frac(ell_(tilde(p)'_1),tilde(kappa)_1^2)
                              -ell_(tilde(p)_1)), quad
 tilde(kappa)_1= -frac(tilde(q)'_1,tilde(q)_1)>0.              quad (9)
$
At the base this is $m$. The first two sites are exchanged
by its reflection. Indeed the difference of two independent
real future null vectors has negative square, and reflection
perpendicular to that difference interchanges those vectors.
Use $X(tilde(p)_1)$ and
$X(tilde(p)'_1)/tilde(kappa)_1^2$ here.

Define the comparison array by keeping all unprimed
members of the nearby array, generating the primed sites
from (9) and taking the cancelling primed charges. This
is well-defined near the given array by (2), agrees with
the whole first pair, and tends to the base array. Let
$delta$ be the Euclidean distance between the nearby array
and its comparison in the $4n$ real coordinates.

Along any sequence tending to the base with $delta>0$,
pass to a subsequence on which the array difference,
nearby minus comparison, divided by $delta$ tends to
a unit vector $v$. It moves only primed members and
fixes the first pair. By the lemma and (8) its variation
$H_v$ is nonconstant on *every* arc in question.

The absolute amount by which the comparison itself
moved does not enter this last conclusion. In particular
we do not expand around the original array with an
error quadratic in the original displacement. Such an
error could be much larger than $delta$.

#pagebreak()
= Reducing to one variable

Take a point of $K$. Write $x=(t,z)$ in local linear
coordinates, $t$ scalar and $z$ two-dimensional, with
the block $V_(z z)$ invertible there. This is possible
by real symmetry and rank two. For array $A$ near the
original $A_0$, the equations $partial_z V_A=0$ define
a single analytic graph $z=z(t,A)$ nearby. Work on
complex neighborhoods with positive real part of every
squared distance, using the principal square roots.

The remaining equation on the graph is
$
       Phi(t,A)=partial_t (V_A (t,z(t,A)))=0 .
$
It vanishes identically in $t$ at the base. Indeed the
arc is contained in the graph and projects locally onto
an interval, since a tangent with zero $t$ component
would contradict the invertible block. For the same
reason $Phi$ vanishes identically for every nearby
comparison array $A_*$ as well. A simple zero of the
normal derivative persists on the moving mirror by the
implicit function theorem. This supplies an arc in the
same chart. Shrink the neighborhoods so the graph lies
over a connected disk.

For the sequence of nearby arrays $A$ on page ten with
$delta>0$,
$
    frac(Phi(t,A),delta) -> frac(d,d t) H_v (t,z(t,A_0))        quad (10)
$
locally uniformly on that disk. Subtract $Phi(t,A_*)=0$
and integrate the parameter derivative along the straight
segment from $A_*$ to $A$. In computing the first variation
of the reduced potential at $A_0$, the derivative of $z$
drops out by $partial_z V=0$. Differentiation in $t$ gives
(10). Its right side is not identically zero.

Each zero of order $a$ of that derivative admits a disk
in which at most $a$ zeros remain for the sequence by
Rouché. Their orders are precisely their complex local
multiplicities for the original system, by the invertible
implicit equations. At any other point a neighborhood is
eventually free of zeros.

#pagebreak()
= Paying for all the orders at once

The case $N=1$ has no arcs. In the $N+3$ affine
variables $(x,r)$ use the equations
$
 m(X(x))=0, quad r_i^2=g_i (X(x)), quad
 P=sum_i c_i product_(j!=i) r_j^3=0 ,
$
where $g_i$ can be extended by $ell_(p_i)$. Put
$
    W=product_i r_i^3, quad
    T=sum_i c_i M_i (X(x)) product_(j!=i) r_j^3
$
using (8) for $v$ and extending the linear forms arbitrarily.
On the local curve $H_v=T/W$. Append one equation, the
determinant of the matrix of differentials of the $N+2$
equations followed by the row $W dif T - T dif W$.

At each point of $K$ use the positive lift. The first
$N+2$ rows are independent since the radicals are nonzero
and (3) has a simple zero on $S$. The determinant on this
curve is therefore a unit times the derivative in (10),
by using $t$ and the first equations as local coordinates.
Thus its zeros there are isolated solutions of the square
polynomial system, with exactly the required orders.

The first equations have degrees at most $2$, then $2$
for each radical, then $3(N-1)$. The last row has degree
at most $6N-2$ since $deg T<=3N-1$, and the determinant
has degree at most $10N$. Affine Bézout, counting isolated
complex solutions with multiplicity even in the presence
of other components, gives
$
            2 dot 2^N dot 3(N-1) dot 10N <= 60 N^2 2^N .
$
We have used Bézout once for the whole compact set,
independently of the number of arcs or local charts.
Nothing requires the other complex signs to satisfy any
regularity condition.

#pagebreak()
= Uniform conclusion and limits

If (1) failed in every pair of neighborhoods, we could
choose arrays tending to the base and count in neighborhoods
shrinking to $K$. Use the physical holomorphic branches in
a common open set as on page eleven. For $delta=0$ the
implicit charts near $K$ contain only a smooth curve of
zeros locally, for all sufficiently close arrays of this
type. A finite cover suffices by compactness. In particular
these charts contain no isolated real zeros either, since
the real implicit graph is defined on a real interval.

We may therefore use the subsequence with $delta>0$ and
one fixed limiting velocity $v$. Take one Rouché
neighborhood per zero of the limiting derivative in $K$.
There are only finitely many by page twelve. Cover the rest
of $K$ by neighborhoods eventually free of zeros, retaining
a finite cover in total. These neighborhoods together
contain the shrinking sets eventually. Their bounds sum
to at most (1), a contradiction. This proves the theorem.

== What the argument needs

The proof uses the real structure of the original sites and
velocities to force a unique mixed direction at the conjugate
contacts. The local count then uses complex multiplicities
on the positive branches. It does not count all lifts of a
perturbed system.

A small-degree component can itself support invisible
motions that change the pairing. For instance suppose two
pairs have normal field cancelling on a circle obtained by
$g_2=lambda g_1$, $lambda>0$. Taking $M_1=0$ and
$M_2=g_2-lambda g_1$ gives zero variation there and a
genuine displacement out of the cancelling family by (8).
Concretely, reflect $(0,0,1),(1,0,1)$ in the plane $z=0$
with unprimed charges $1,-2 sqrt(2)$. Then $lambda=2$
gives the unit circle centered at $(-1,0,0)$ and the
normal derivative has a simple zero along it.

The next nonconstant term on the reduced graph need not
appear at first order. A general low-degree argument would
have to control such further terms or use another invariant.
Even the present high-degree result does not control the
choice of a limiting array for a given root cluster.
