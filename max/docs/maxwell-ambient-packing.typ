#set document(title: "Ambient packing through arbitrarily deep Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 15pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let lp = link("maxwell-local-packing.typ")[local packing theorem]
#let cp = link("maxwell-complex-planes.typ")[complex plane argument]
#let pa = link("maxwell-polar-area.typ")[polar area estimates]
#let rd = link("maxwell-ruling-data.typ")[ruling estimates]
#let ii = math.upright("i")
#let vol = math.op("vol")
#let card = math.op("card")
#let lap = math.op("Δ")
#let grad = math.nabla
#let wedge = $∧$

= Packing through deep contacts

We extend the #lp to allow arbitrarily
small distance squares on the complex
sheets of the Coulomb problem. Up to three
roots and their field contributions become
extra coordinates. We obtain clearance for
an actual curve in this ambient space.
The cost in the logarithm remains linear
in the number of sites and the logarithm
of the ordinary chart scale.

The key estimate is on a holomorphic graph
of two variables. No matter how many
distance squares are small at its center,
at most one can stay very small throughout
a substantial patch. If the graph comes
close to a contact cone we use its null
rulings. At intermediate depths we use
the equations for high normal derivatives
in two ways. They can force the singular
term to be small or give small values on
an almost tangent straight line.

We give the graph estimate and deduce
packing, including for a universal pair of
linear combinations of the field. We also
give the cylinder construction needed for
nearby exact solutions. All proofs here
are on paper.

#pagebreak()
= Data

Let $n$ be sufficiently large and
$L>=ell=log(n+2)$. Take $n$ sites $p_i$
in the real unit ball in three dimensions.
Assume least singular value at least
$e^(-L)$ for columns indexed by any four
distinct labels among
$
                     (1,p_i,norm(p_i)^2), quad (0,0,1).
$
The middle block in the last column is
zero. We use this margin also on sublists,
and use changing absolute constants $C$.
Take fixed complex strengths with
$
            0<abs(q_i)<=e^L, quad abs(q_1)>=e^(-L).
$
Use an arbitrary sublist $I$ of the sites
containing the anchor $1$.
With bilinear products and Hermitian norms
put
$
 z in CC^3, quad b_i=p_i-p_1, quad k_i=norm(b_i)^2, \
 u=z dot z, quad G_i=1-2b_i dot z+k_i u=v_i^2!=0, \
 C_i=(z-u b_i,z times b_i), \
                    W_i=frac(q_i C_i,v_i^3), quad H=sum_(i in I) W_i .
$
Both signs are allowed at each root, even
the anchor. A choice of signs on a graph
means continuous choices.

*Theorem 1.* Take $h>=L$. In complexified
real orthonormal coordinates $z=(x,w)$
without translation
use a holomorphic graph $x=lambda(w)$
over a ball in $CC^2$ of radius $e^(-h)$,
with $norm(z)<=e^h$ and all the indicated
squares nonzero. Then
$
                       sup norm(H)>=e^(-C n h).               quad (1)
$
In particular there is no factor involving
the largest negative log modulus of a square.

#pagebreak()
= Ambient coordinates

Put $X>=L$. Choose any $J subset.eq I$
of at most three labels, excluding the
anchor $1$.
Use the smooth threefold over the open
set of nonvanishing squares, with coordinates
$
        xi=(z,(v_i,W_i)_(i in J)), \
          v_i^2=G_i, quad v_i^3 W_i=q_i C_i quad(i in J) .   quad (2)
$
The other roots are supplied by ordinary
local branches. Use a center $xi_0$ on (2) with
$
   norm(xi_0)<=e^X, quad
             abs(G_i (z_0))>=e^(-X) quad(i in I without J).
$
Choose a sufficiently large absolute $B_0$.
Throughout $norm(z-z_0)<=100e^(-B_0 X)$
choose any one determination of each
ordinary root. They exist, with small
relative changes, since the squares are
quadratic with first derivatives bounded
by $e^(C X)$ there.

Use the part of (2) in the closed ball
of radius $e^(-B_0 X)$ in $xi$ at $xi_0$,
called the chart. Include any signs at the
extra coordinates meeting this condition.
As on page seven of the #pa the field
$
                  H=H^0 (z)+sum_(i in J) W_i                quad (3)
$
extends holomorphically to the enlarged
ambient ball, using the sum $H^0$ over
the ordinary labels. Its derivatives
through order two cost $e^(C X)$ there.
Individual reciprocal exceptional roots
need no such bound.

#pagebreak()
= Sublevel estimates

Take two independent uniform complex
unit rows on $CC^6$. Let $A$ have these
rows and put $P=A H$, with first entry
$P_1$. For fixed data as on page two
there is an event of probability at least
$1-e^(-n)$ on which the following results
hold simultaneously on *all* the charts
of page three, for all lists, choices of
branches and $h>=X$.

*Theorem 2.* Consider one of the tests
$
    norm(H)<=e^(-C_0 n h), quad norm(P)<=e^(-C_0 n h), \
                      abs(P_1)<=e^(-C_0 n h)
$
with $C_0$ sufficiently large absolute.
Use $d=2$ for the first two tests and
$d=4$ for the scalar test. In the chart
the specified set is covered by
$
                    (n h)^C e^(d h)                          quad (4)
$
balls of radius $e^(-h)$ in the ambient
coordinates. Moreover its projection
onto *any* real $(d+1)$-plane has volume
at most $e^(-12h)$ in that plane.
The assertion for $H$ uses no choice of
rows.

Even if some exceptional squares have
modulus $e^(-R)$ with $R$ much larger than
$n h$, no $R$ is needed in these costs.
This concerns a chart bounded in the
specified ambient coordinates. On a field
sublevel $norm(H)<=3$ with $abs(q_1)=1$,
$max abs(q_i)<=1$, the spatial and field
contribution bounds of the #pa allow
$X=C L$, using all the labels and taking
the small squares at the center for $J$.

#pagebreak()
= A cylinder in the ambient space

*Theorem 3.* On the same event there are
on each chart two complex linear coordinates
$s,t$ of $xi-xi_0$ in a unitary frame and
positive radii with
$
     e^(-B_j h)<=r_j<=2e^(-B_j h) quad(1<=j<=3),
           quad B_3>B_2>B_1>B_0 ,
$
where the $B_j$ are fixed absolute constants.
The frame and radii can depend on the
chart and $h$. Use the following closed
part of the threefold (2),
$
      norm(xi-xi_0)<=r_1, quad abs(s)<=r_2, quad abs(t)<=r_3.
                                                                  quad (5)
$
For $a=e^(-C_1 n h)$ with $C_1$ absolute,
we have throughout (5)
$
     abs(P_1)>=10a quad "if" norm(xi-xi_0)=r_1, \
     norm(P)>=10a quad "if" abs(s)=r_2 .                     quad (6)
$

On the interior given by strict inequalities,
consider the maps
$
                       (s,t,P_1), quad (t,P).
$
The first is finite proper over
$abs(s)<r_2$, $abs(t)<r_3$, $abs(P_1)<a$.
The second is finite proper over
$abs(t)<r_3$, $norm(P)<a$. Here one uses
the inverse image of the indicated target.
Their degrees are at most $C n$ and
$C n^2$, respectively. They may be zero.
The variables $s,t$ are ambient coordinates.
They need not be part of local coordinates
on the threefold at a ramification point.

#pagebreak()
= Nearby curves

Both conclusions about these maps,
including constancy of the degrees, hold
also on replacing $P$ by $P'$ holomorphic
on a neighborhood in the threefold with
$
                     norm(P'-P)<=a
$
on (5). In particular suppose
$norm(P(xi_0))<=a/2$. Then the second
degree is positive, by using this value
as the target at $t=0$. For *every*
$abs(t)<r_3$ there is an exact zero of
$P'$ inside (5), hence within $e^(-h)$ of
the center. No multiplication of the
required log precision by the degree is
used in this statement.

For $P'=P$ this gives an actual curve of
the two rows. The proof works on the open
graph, where the roots are nonzero, even
as their moduli tend to zero through a
sequence of data. For each fixed array
the part inside (5) is compact, since
$norm(W_i)$ diverges as $v_i$ tends to
zero for a nonzero charge. We check this
at the vertex as well. Components on the
axes of denominator-cleared polynomial
systems are never used to infer existence.

We first prove Theorem 1, including the
changes needed near a deep square. We
then explain why three-dimensional real
projections in the larger space still
force holomorphic graphs in the original
variables. The last steps apply the random
row argument of the #lp to (2) and choose
the faces of (5).

#pagebreak()
= Contact geometry

For $i!=1$ write
$
    y_i=b_i/k_i, quad R_i=z-y_i, quad
                S_i=I_3-frac(2b_i b_i^top,k_i) ,
$
with $I_3$ the identity. Then $S_i$ is
real orthogonal and
$
 G_i=k_i R_i dot R_i, quad
        C_i=(S_i R_i-b_i (R_i dot R_i),R_i times b_i) .        quad (7)
$
For distinct labels the site distances
are at least $e^(-C L)$ by subtracting
columns. Thus $k_i$ and all pair distances
among the $y_i$ and zero lie between
$e^(-C L)$ and $e^(C L)$ by inversion.
Thus we can apply the #lp with site and
pair margins of log cost $O(L)$. As on page five of the
#rd, for fixed $j$ the real vectors
$
              y_j, quad y_j-y_i quad(i!=1,j)
$
are pairwise independent with sine of
angle at least $e^(-C L)$. Translate the
columns by $-p_1$ and use the anchor.
The remaining columns are $(b_i,k_i)$,
or $(0,1)$ at infinity. Dividing by $k_i$
and subtracting the normalized column at
$j$ gives the claimed conditioning.

From (7), whenever $abs(G_i)<=1/4$,
$
          norm(C_i)>=norm(R_i)/2>=abs(v_i)/(2 norm(b_i)).     quad (8)
$
Indeed the quadratic term has norm at
most $sqrt(abs(G_i)) norm(R_i)$.
Consequently $norm(W_i)$ diverges at least
as fast as $abs(q_i)/(2 norm(b_i) abs(v_i)^2)$.
This proves the compactness used on page
six. It includes approach along null
directions and to the vertex itself.

#pagebreak()
= A fact about several small squares

For $h>=L$ and $norm(z)<=e^(C_2 h)$,
at most three squares have modulus less
than $e^(-C_3 h)$ and if there are two or
three such labels their columns $C_i$ have
least singular value at least $e^(-C_3 h)$.
Here $C_3$ is sufficiently large after
the fixed $C_2$. These are the arguments
on pages four and six of the #pa, which
use no field bound once the spatial bound
is supplied. At exact contacts with
$u!=0$, the first blocks have bilinear
Gram matrix with zero diagonal and
off-diagonal entries
$-u^2 norm(b_i-b_j)^2/2$. In sizes two
and three its determinant is nonzero.
At $u=0$ three contacts are precluded by
using the column at infinity. For two,
a dependence would require a nonzero null
$z$ parallel to a nonzero real difference
vector. The quantitative estimates are
uniform by the fixed-dimensional argument
there with margin $e^(-h)$, enclosing
the bounded variables in boxes of sizes
$e^(C h)$ with integer $C$.

== One graph

In Theorem 1 suppose throughout the graph
$
                norm(H)<=epsilon=e^(-B n h)
$
for $B$ sufficiently large, chosen last.
Use a positively oriented frame, changing
a coordinate sign if needed. On the graph
$G_l$ is nonvanishing holomorphic and
bounded by $e^(C h)$, so
$C h-log abs(G_l)$ is positive harmonic
with sufficiently large absolute $C$.
We use Harnack on the middle half of the
parameter ball.

#pagebreak()
= Isolating the deep square

At the parameter center, at most one
label can have depth $-log abs(G_l)>M h$
for a sufficiently large absolute $M$.
Otherwise by Harnack two distinct labels
$i,j$ have on the middle half
$
                         abs(G_i)+abs(G_j)<=e^(-c M h) .
$
Here and in this argument $c>0$ is
absolute. Neither is the anchor. Subtract
$G_i/k_i$ and $G_j/k_j$. By (7), dividing
by the norm of the real linear part gives
$
            abs(a x+b dot w+d)<=e^(-c M h+C h)
$
with $(a,b)$ a real unit vector. The
gradient in $w$ satisfies the same bound
after increasing $C$ on the middle third
by Cauchy. Since $norm(grad lambda)<=e^(C h)$
there, $abs(a)>=e^(-C h)$. The graph is
therefore within $e^(-c M h+C h)$ vertically
of the real affine plane $a x+b dot w+d=0$.

On this last graph, $G_i/k_i$ as a function
of $w$ has coefficient $1+(b_1/a)^2>=1$
at the square of the first coordinate of
$w$. It has the same coefficient after
translation to the parameter center.
But its supremum on the middle third is
at most $e^(-c M h+C h)$ by the comparison
and the polynomial formulas. Cauchy's
estimate gives a contradiction.

Fix this $M$. All labels except possibly
one now have $abs(G_l)>=e^(-C h)$ on
the middle half by Harnack. If all do,
Theorem 1 of the #lp gives a contradiction
on a smaller ball.

#pagebreak()
= Working away from the vertex

Denote the exceptional label by $j$, and
its central depth by $d$. We may take
$d>=M_1 h$ with $M_1$ any sufficiently
large fixed constant. Otherwise the same
application of the #lp works with increased
fixed log cost. On the middle half we have
$
           c d<=-log abs(G_j)<=C d, \
    H=H_*+W_j, quad H_*=sum_(l in I without {j}) W_l .
                                                                  quad (9)
$
The bounds $abs(G_l)>=e^(-C h)$ in $H_*$
are independent of $M_1$. Thus $H_*$ on its
local ambient branches has radii $e^(-C h)$
and bounds $e^(C h)$ near this graph. All
constants in the following estimates can
be fixed with $M_1$ sufficiently large,
independently of its further increase.

Take a parameter ball of radius $e^(-C h)$
inside the middle third where
$norm(w-(y_j)_w)>=e^(-C h)$, using a fixed
fraction of the original radius. Such a ball
exists by varying even one coordinate.
This gives $norm(C_j)>=e^(-C h)$ by (8).
Also
$
                       abs(partial_x G_j)>=e^(-C h) .         quad (10)
$
In fact the gradient of $G_j$ restricted to
the graph is at most $e^(-c d+C h)$ by (9)
and Cauchy. After division by $2k_j$ it is
$
              (x-(y_j)_x) grad lambda+w-(y_j)_w .
$
Use the upper bound on $grad lambda$ and
the choice of ball. We retain these bounds
on its smaller concentric balls as needed.

#pagebreak()
= Projection at very large depth

We first dispose of
$
                             d>=A_1 n h
$
for a sufficiently large absolute $A_1$.
On a slightly smaller parameter ball
replace $x=lambda(w)$ by a nearby $x_*(w)$
solving $G_j=0$. This is holomorphic and
$
                        abs(x_*-lambda)<=e^(-c d+C h)
$
by (9), (10) and the quadratic formula.
Equivalently factor out $partial_x G_j$
in the linearization and use the square
root near one in the formula. The small
root is unique within $e^(-C h)$, taking
this radius sufficiently small. Derivatives
of $x_*$ on an inner ball cost $e^(C h)$.

Continue the other roots by closeness
from the graph. The identity
$H_* wedge C_j=H wedge C_j$ gives on the
new graph
$
           norm(H_* wedge C_j)<= e^(C h)(epsilon+e^(-c d)).
                                                                  quad (11)
$
The exterior product removes the
singular summand before projection.

Take a central point $z_*$ of this graph
and write $z_*=y_j+r v$, where $v$ is a
unit null vector and $r=norm(z_*-y_j)$
is between $e^(-C h)$ and $e^(C h)$.
The new graph contains
$
                    z_*+t v, quad abs(t)<=e^(-C_4 h)
$
for sufficient fixed $C_4$. Indeed this
line lies on the cone by (7). The parameter
change fits, and by the derivative bound
and uniqueness the line stays on the
chosen determination. Shrink the radius
so $abs(r+t)>=r/2$ there. We next give
the lower bound contradicting (11).

#pagebreak()
= A ruling lower bound

Put $B_j=(S_j v,v times b_j)$ so along
the line $C_j=(r+t) B_j$. We claim
$
             sup norm(H_* wedge B_j)>=e^(-C n h) .           quad (12)
$
This is the undifferentiated test of the
#rd. We recall a proof at the present
log scale. Put $G_l (z_*+t v)=G_l (z_*)(1+c_l t)$
for $l!=j$ on our list, with $c_1=0$.
All slopes have modulus at most $e^(C h)$.
For $l!=1,j$ we have
$
               c_l G_l (z_*)=2 k_l (y_j-y_l) dot v .
$
At most one such slope has modulus below
$e^(-C_5 h)$, for large fixed $C_5$.
Indeed the real and imaginary parts of
$v$ are orthogonal of length $1/sqrt(2)$.
The corresponding real differences would
both be nearly perpendicular to their
plane, contrary to page seven.

For the anchor together with this possible
label $o$, use the columns at $y_j$.
The second blocks of $C_1 (y_j),C_o (y_j),B_j$
are
$
                  0, quad y_j times b_o, quad v times b_j .
$
The last has norm at least $e^(-C h)$
and has zero dot product with $v$.
In contrast
$
                        abs(v dot (y_j times b_o))>=e^(-C h).
$
Indeed $y_j times b_o=-k_o y_j times (y_j-y_o)$
has length at least $e^(-C h)$ by page
seven. It is perpendicular to the difference
nearly normal to the plane of $v$, and
thus has comparable length in that plane.

#pagebreak()
= Extracting the anchor

The first block of $C_1 (y_j)$ is $y_j$.
It follows that the indicated columns
including $B_j$ have least singular value
at least $e^(-C h)$, also for just the
anchor and $B_j$. The constants do not
grow with $C_5$ once large enough.

Write $A_l+t D_l=C_l (z_*+t v) wedge B_j$,
$a_l=frac(q_l,v_l (z_*)^3)$. Divide the order $k$
Taylor coefficient of $H_* wedge B_j$ by
$binom(-1/2,k)$. As on page seven of the #cp,
the generating function of these quotients
in powers $w^(-k-1)$ is
$
        sum_(l!=j) a_l lr((frac(A_l,w-c_l)+
                    frac(2(c_l A_l-D_l),(w-c_l)^2))) ,        quad (13)
$
summing on the list in use. If (12) fails
with sufficiently large exponent, Cauchy
makes the first $2n$ quotients smaller
than $e^(-C_6 n h)$ with $C_6$ as large
as needed, since $abs(binom(-1/2,k))>=2^(-k)$.

Choose a circle at zero of radius between
$e^(-C_5 h)/4$ and $e^(-C_5 h)/2$ separated
from all slopes by at least $e^(-C_5 h)/20$.
Clear the product of all $(w-c_l)^2$.
Its coefficient sum and inverse modulus
on this circle are at most $e^(C n h)$,
now allowing dependence on $C_5$.
The numerator is the polynomial part at
infinity determined by the first $2n$
quotients. Thus the function on the circle
has norm at most $e^(-C_6 n h/2)$.

#pagebreak()
= The central block

Integration of (13), also after multiplying
by $w$, therefore bounds the norms of
$
             sum a_l A_l, quad sum a_l (3c_l A_l-2D_l)
$
by $e^(-C_6 n h/2)$, summing only over the
slopes inside. These include the anchor
and possibly $o$. Combining the bounds
at $t=-r$ gives
$
 norm(sum a_l C_l (y_j) wedge B_j)
   <= e^(-C_6 n h/3)+ e^(-(C_5-C)h) max abs(a_l),
$
with the same restricted list. The last
term comes from $r c_l A_l$, with its $C$
independent of $C_5$. By page thirteen
the left side is at least $e^(-C h) max abs(a_l)$,
for example by taking distance from the
span of $B_j$. Since $abs(a_1)>=e^(-L)$,
choosing $C_5$ and then $C_6$ sufficiently
large gives a contradiction. This proves
(12) and excludes (11) for large $A_1,B$.

== Intermediate depths

We can henceforth suppose
$
                    M_1 h<=d<=A_1 n h .                    quad (14)
$
Take the graph over the ball selected on
page ten. Use the notation from pages
seven through nine of the #lp,
$
 U=z dot z, quad delta=1+grad lambda dot grad lambda, \
           H_k=(partial_x^k H)(lambda,w).
$
The point of (14) is to allow a cost
$O(d)$ a bounded number of times. We
cannot pay this loss for each of $n$
derivatives.

#pagebreak()
= Two bounds for the normal derivatives

On an inner half ball, for $0<=k<=n^2$,
equation (10) of the #lp gives
$
       norm(U^(2k+2) delta^(2k) H_k)
                               <=epsilon e^(C (k+1)h).       quad (15)
$
We verify why *this* estimate is independent
of $d$. Its first derivative calculation
uses the smallness on the graph, tangential
Cauchy estimates, the inversion identities
with powers of $u$ cleared and the upper
bounds for graph derivatives. Its harmonic
recurrence
$
 delta H_(k+2)= 2 grad lambda dot grad H_(k+1)
         +(lap lambda) H_(k+1)-lap H_k
$
uses derivatives in $w$ on this same graph.
After multiplying through by
$U^(2k+6) delta^(2k+3)$ each order costs
only $e^(C h)$ as on page nine there,
since the parameter radius is $e^(-C h)$.
The graph data are holomorphic even when
the ambient neighborhoods are very small.
There is no ambient Cauchy estimate in
this calculation.

The *other* estimate uses those ambient
neighborhoods. By (9), uniformly for
$k>=0$,
$
                     norm(H_k/k!)<=e^(C_7 (k+1)d) .          quad (16)
$
Here we used a ball of radius $e^(-C d)$
at each graph point, available by the
polynomial formulas with (9). We also use
the better estimate $e^(C (k+1)h)$ for
the corresponding derivatives divided by
$k!$ of $H_*$, using its larger radius.

Fix $A_2$ sufficiently large after $C_7$ and
the preceding fixed bounds.

#pagebreak()
= A detectable normal square

First suppose $abs(delta)>=e^(-A_2 d)$
at some point of the concentric ball
of one eighth the original radius on
page ten. We can move within the quarter
ball to a parameter value $p$ where
$
                min(abs(U),abs(delta))>=e^(-C d).
$
Indeed this is the argument on page
thirteen of the #lp, using a ball of
radius $e^(-C d)$ where the lower bound
on $delta$ persists up to a factor two.
If $U$ is uniformly much smaller there,
Cauchy gives small $x grad lambda+w$,
where $x=lambda(w)$, while some
$norm(w)$ in the inner half is at least
a fixed fraction of its radius. Then $x$
has a lower bound $e^(-C d)$ there and
$
      x^2 delta=U+(x grad lambda-w) dot (x grad lambda+w)
$
is a contradiction. In particular at $p$,
$
               norm(H_k)<=epsilon e^(C(k+1)d)
                               quad (0<=k<=n^2) .            quad (17)
$

We compare this estimate to the singular
term. Denote the graph point over $p$ by
$z_p$. At this point set
$
   alpha=frac(partial_x G_j,G_j), quad
   beta=frac(k_j G_j,(partial_x G_j)^2), quad
                        a_j=frac(q_j,v_j^3) .
$
By (9), (10),
$
           abs(alpha)^(-1)+abs(beta)<=e^(-c d+C h).
$
On writing a displacement in $x$ as
$t/alpha$, the contribution of label $j$
has germ
$
       a_j C_j (z_p+(t/alpha,0,0))
                                (1+t+beta t^2)^(-3/2) ,
$
with power chosen to be one at zero.

#pagebreak()
= Forcing the term to be small

For every $1<=k<=n^2$ the degree $k$
coefficient of the last germ in $t$
has norm at least $abs(a_j)e^(-C h)$.
In fact, after removing $a_j$, replace
the numerator by $C_j (z_p)$ and take
$beta=0$. The new coefficient has norm
at least $e^(-C h)$ by (8), page ten and
$abs(binom(-3/2,k))>=1$.
On the circle $abs(t)=1-1/(k+2)$ the change
in the function is at most $e^(-c d+C' h)$.
Use $abs(1+t)>=1/(k+2)$ and expand in
$frac(beta t^2,1+t)$, whose modulus is below
$1/2$. The numerator changes by at most
$e^(-c d+C h)$ and all fixed powers of
$k+2$ cost $e^(C h)$. Cauchy therefore
proves the assertion for $M_1$ sufficiently
large in (14).

Returning to $x$, use (17) and the
exterior derivative bound on page fifteen.
We obtain
$
 abs(a_j)e^(-C h) abs(alpha)^k
                <=epsilon e^(C(k+1)d)+e^(C(k+1)h) .          quad (18)
$
Choose $k=ceil(frac(A_3 n h,d))$ with fixed
$A_3$ large after $A_1$, and take $B$
sufficiently large after $A_3$ and the
constants in (18). Indeed
$(k+1)d<=(A_3+2 A_1)n h$ and $k<=n^2$
for large $n$. The first term on the
right is at most one. Thus
$
                abs(a_j)<=e^(-c' k d)<=e^(-c' A_3 n h)
$
for fixed $c'>0$, using $d>=M_1 h$.

#pagebreak()
= Discarding a negligible pole

The ratio of $abs(q_j/v_j^3)$ anywhere
on the graph patch to its value at
$z_p$ is at most $e^(C d)$ by (9).
Hence
$
                 norm(H_*)<=epsilon+e^(C d+C h-c' A_3 n h)
$
there. This contradicts Theorem 1 of
the #lp applied to the remaining list
on that patch, for sufficiently large
$A_3$ by (14). The anchor is retained.
Here $M_1$ needed in (18) can be fixed
before $A_1,A_2,A_3$. In particular the
loss in the exterior derivative bound
in (18) is independent of $A_2$. The
cost depending on $A_2$ in its first term
is absorbed by $B$.

== The almost null case

We are left with
$
                      abs(delta)<=e^(-A_2 d)
$
on the eighth ball of page sixteen.
We show a straight line contradiction
as in the #lp, accounting now for the
smaller convergence radius in (16).
Put $s_*=A_4 n h$ with $A_4$ sufficiently
large after $A_1,A_2$ and the constants
of (16). Enlarge $B$ after this choice.

Use concentric parameter balls in this
eighth ball with radii ranging from
one eighth to one quarter of its radius
in $n$ equal steps. If $abs(delta)<=e^(-s_*)$
on the first, take $s=s_*$ and its central
point. Otherwise the negatives of the
logs of the suprema of $abs(delta)$
range downwards from at most $s_*$
to at least $A_2 d$. Some two successive
values differ by at most a factor two.

#pagebreak()
= A line with small field

In the latter case let $s$ be the smaller
value and choose a point on the inner
of the two balls with $abs(delta)>=e^(-3s)$.
By page sixteen, with $s$ in place of
$A_2 d$, move to a point where
$min(abs(U),abs(delta))>=e^(-C s)$. The
movement can be less than one tenth the
step in radius. Around the new point use
a ball of radius a fixed fraction of that
step, at least $e^(-C h)$. There
$abs(delta)<=e^(-s)$.
Averaging as on page fourteen of the #lp
gives on the inner quarter ball
$
              norm(H_k)<=epsilon e^(C(k+1)s)
                           quad (0<=k<=n^2) .                quad (19)
$
Indeed the negative parts of the logs
of $abs(U),abs(delta)$ have means $O(s)$
by submean at the center and the log
upper bounds. Use (15) with submean
for $log norm(H_k)$ on half-radius balls
about points of the quarter ball.

In both cases we have $s>=A_2 d$ and
$abs(delta)<=e^(-s)$ on a ball of radius
$e^(-C h)$ or larger. Through the central
graph point there is a straight unit null
line on $abs(t)<=e^(-C_8 h)$ staying over
the quarter ball with
$
                         abs(x-lambda(w))<=e^(-s/2) .
$
This is (12) on pages ten and eleven of
the #lp, with parameter log radius $C h$.
The construction uses only the graph,
its derivative bounds and the small
normal square. Thus $C_8$ is independent
of $A_4$ and $B$.

#pagebreak()
= Controlling the line slopes

By increasing $A_2$ at the outset, the
vertical displacements just obtained are
well within the radii of (16), with
$
               e^(C_7 d) abs(x-lambda(w))<=e^(-s/4).
$
The squares stay nonzero on the entire
line disk, since their relative changes
from the graph are small by (9). Choose
the roots from the graph by the square
root of their ratios near one. This
gives holomorphic continuation along
the line, even if the line disk is wider
than the ambient branch radius at its
central point.

Use the Taylor series in $x$ from the
graph as on page fourteen of the #lp.
In the first case on page eighteen we
have $s=s_*$ and use only the constant
term and (16). In the second take
$m=ceil(frac(s_*,s))<=n^2$ and use (19) through
order $m-1$, with $m s<=2s_*$.
In either case the supremum of $norm(H)$
on the line disk is at most
$
                n^2 epsilon e^(C s_*)+2e^(C_7 d-frac(s_*,4)).      quad (20)
$

For every square on this line write
$G_l (t)=G_l (0)(1+c_l t)$ in line
coordinates. Since the entire disk is
free of zeros and the squares are affine
in the line parameter,
$
                             abs(c_l)<=e^(C_8 h) .
$
This includes the exceptional slope no
matter how small the central square.
We next check explicitly that this suffices
for a lower bound on the line at cost
$O(n h)$ in the logarithm.

#pagebreak()
= The null line test with a small denominator

Use pages five through eight of the #cp
at the center of this line. The argument
there gives
$
            max_(0<=k<2n) norm([t^k] H)>=e^(-C n h).          quad (21)
$
Here are the checks for applying the proof
when some squares are below $e^(-C h)$.

The three-label bound on slopes near
zero uses only upper bounds on the
central squares. In its notation, the
pairings of the null tangent vector
$T_v$ with the site columns equal $c_l G_l$
and $norm(T_v)>=1$. The marked class
estimate (6) there uses only site margins,
upper bounds on $z$, and smallness of
$c_l G_l$ on the class. It holds for
arbitrary scalars multiplying the columns
and their line derivatives.

For the generating function as in (13),
now use the full columns without taking
the exterior product. When clearing the
denominators the coefficient sum of
$product_l (w-c_l)^2$ costs $e^(C n h)$
by page twenty. The circle near the
anchor is chosen with clearance $e^(-C h)$
from every slope by the three-label
bound. The two central sums have the
same estimates as on page fourteen.
In absorbing the terms with $c_l$ we
use the maximum modulus of the multipliers
on the central class, which is at least
$abs(q_1)$. No upper bound is needed on
the multipliers. This verifies (21).

Cauchy on the line disk now gives lower
bound $e^(-C n h)$ for its supremum.
This contradicts (20) by (14), taking
$A_4$ sufficiently large and then $B$.
This completes the proof of Theorem 1.

#pagebreak()
= Real sections in the ambient space

The ambient complex dimension in (2) is
$k=3+7 card(J)<=24$. For a local step take
$b>=L$, $e^(-B_0 b)<=r<=1$ and use
$
                xi=xi_*+r Y, quad Y in CC^k .
$
On $norm(Y)<20$ assume $norm(xi)<=e^(3 b)$
and $abs(G_l)>=e^(-3b)$ for all ordinary
labels with one fixed choice of branches.
Then (3) is holomorphic there and bounded
by $e^(C b)$. On the unit ball the part of
(2) is closed by (8).

Take a compact semialgebraic set $S$ in
this part of the closed unit ball in $Y$.
Allow at most $(n b)^10$ real polynomial
tests of degrees at most $(n b)^10$.
We claim that for a sufficiently large
absolute $K$, for every real orthogonal
projection $pi$ onto three dimensions,
$
       norm(H)<=e^(-K n b) " on " S
                    ==> vol_3 (pi S)<e^(-1000 b).            quad (22)
$
Here $H$ is the exact field (3).

Suppose the conclusion fails. Pages
fifteen through twenty of the #lp apply
in bounded real dimension. In particular
one can take a section $Y(s)$ over a real
three-ball of radius $e^(-C b)$, with
holomorphic continuation bounded in norm
by two on the complex ball of that radius,
decreasing the radius by a fixed factor.
Use $s$ locally for these three independent
parameters. We recall the dimension check.

#pagebreak()
= Complexification

There are at most 48 real coordinates to
select lexicographically in a compact fiber.
The descriptions and polynomial equations
for the selected coordinates therefore
still have cost $(n b)^C$ by the same fixed
dimensional decomposition. The real cube
in a continuity region is obtained with
inverse radius polynomial in $n b$ and
$e^(1000 b)$ on pages seventeen and eighteen
of the local proof. Avoiding discriminants,
leading coefficients and the two omitted
values per coordinate gives holomorphic
continuation on a complex ball with the
same type of bound. Montel on lines and
Cauchy yield $norm(Y)<=2$ after a fixed
shrink as on pages nineteen and twenty-one
there. These assertions only use
$log(n b)<=C b$.

The equations in (2) hold on this complex
ball by continuation from the real ball.
No $v_i$ there can vanish. Otherwise take
points tending to a zero with $v_i!=0$,
possible since the root is nonzero on
the real part. Equation (8) contradicts
boundedness of $W_i$, for the fixed
nonzero $q_i$. Thus we still have genuine
singular terms upon complexification.
Ordinary roots are already holomorphic.

Apply the real-to-complex estimate on
page twenty of the #lp to (3) along
this section, after dividing by $e^(C b)$.
On a fixed smaller complex ball
$
                 norm(H)+norm(D H)<=e^(-c K n b),           quad (23)
$
where $D$ uses the three parameters.
This includes one further fixed shrink
and Cauchy. We only have to recover
a rank estimate in $z$ from the section.

#pagebreak()
= Reading the derivative in position

At the real center the derivative of the
original coordinates satisfies
$
            norm(D xi a)>= r norm(a) quad(a in RR^3)
$
since $pi Y(s)=s$ on the real section.
We claim there, for all complex unit
vectors $a$,
$
                 norm(D xi a)<=e^(C b) norm(D z a)+r/2 .     quad (24)
$
First consider the extra roots $v_i$.
Each is holomorphic, nonvanishing and
bounded by $e^(3 b)$. If its central modulus
is at most $e^(-C_9 b)$, Harnack applied to
$4 b-log abs(v_i)$ makes it at most
$e^(-c C_9 b)$ on a half ball, for sufficiently
large fixed $C_9$. Cauchy then gives
$norm(D v_i)<=r/100$ at the center by
taking $C_9$ large enough. For the
others, differentiating $v_i^2=G_i$
gives $norm(D v_i a)<=e^(C b) norm(D z a)$.

For the derivatives of $W_i$, use the
small list $J'$ of labels in $J$ with
$abs(G_i)<=e^(-C_(10)b)$ at the center.
Take $C_(10)$ sufficiently large after
page eight. Every $W_i$ outside this list
including the ordinary terms has
$
                  norm(D W_i a)<=e^(C b) norm(D z a)
$
by differentiation. If $J'$ has one member
use subtraction in (3) and (23) for its
derivative. This is the case that allows
the vertex of the cone to be approached
arbitrarily closely, without dividing by
the size of the column.

#pagebreak()
= Completing the projection bound

If $J'$ has two or three members write
$a_i=q_i/v_i^3$. The columns $C_i$ on that
list have a left inverse of norm at most
$e^(C b)$ by page eight. Hence
$abs(a_i)<=e^(C b)$ since $W_i$ is bounded
by $e^(3 b)$. Use
$
 sum_(i in J') C_i D a_i a
   = D H a - sum_(i in I without J') D W_i a
                                  - sum_(i in J') a_i D C_i a ,
$
where $D a_i a$ means the derivative of
the scalar in direction $a$. The inverse
gives a bound for each of these scalar
derivatives and then for $D W_i a$ of
the form
$
                 e^(C b) norm(D z a)+e^(-c' K n b).
$
This proves (24) in every case.

It follows that $norm(D z a)>=e^(-C b)$
for every real unit $a$. The second
complex singular value of $D z$ has
the same lower bound since the complex
orthogonal complement of a first right
singular vector intersects $RR^3$
nontrivially. Thus a two by two minor
has modulus at least $e^(-C b)$. Use
the quantitative inversion on page
twenty of the #lp, fixing the remaining
complex input coordinate and using the
derivative bounds $e^(C b)$ from Cauchy.

We obtain an actual holomorphic graph in
$z$ over two complex coordinate variables
on a ball of radius $e^(-C b)$, with (23)
for the field on its continued roots. The
constant in the radius bound is independent
of $K$. For sufficiently large $K$ this
contradicts Theorem 1, proving (22).

#pagebreak()
= Using one or two rows

Continue on the unit ball of page twenty-two.
Take a vector polynomial $Q(Y)$ of degree
$O(n b)$ within $e^(-K' n b)$ of (3) on
this ball, by Taylor approximation on
the larger ball. Choose $K'>K+10$ fixed.
Only the ordinary field needs approximation.
All sets below defined there on (2) by
boundedly many norm tests on $Q$ satisfy
the complexity requirements for (22)
for sufficiently large $n$.

The compact set $S_0$ on (2) in this
closed ball where
$
                       norm(Q)<=e^(-(K+1)n b)
$
has every real three-projection of volume
at most $e^(-1000 b)$ by (22). All higher
coordinate projections have volume at
most $C e^(-1000 b)$ by the bounded range.

Take $m=1$ or $2$, use the first $m$ rows
$A_m$ of $A$, and write
$
                 j=7-2m, quad d=j-1.
$
Use the compact set $S_m$ on (2) in the
closed unit ball where
$
                      norm(A_m Q)<=3e^(-K' n b).
$
This includes the test $norm(A_m H)<=e^(-K' n b)$,
and also $norm(H)<=e^(-K' n b)$, by the
operator norm bound $sqrt(2)$. To estimate
the real $j$-projections we treat the part
outside $S_0$ by random rows. The fibers
for this estimate have to be taken inside
the graph of dimension six over the reals.

#pagebreak()
= Fiber dimensions

Fix a projection $pi$ onto any $j$ real
coordinate axes in $Y$. For almost every
base value, its fiber on the part of (2)
in the ball has real dimension at most
$
                       6-j=2m-1 .
$
Indeed (2) is smooth of complex dimension
three on the indicated open graph, by
the equations for nonzero roots. Use
Sard at regular values of the projection
on it, then restrict to the ball. The
empty fiber needs no estimate.

In such a fiber outside $S_0$ the image
of $Q/norm(Q)$ has real dimension at most
$2m-1$ and semialgebraic complexity at
most $(n b)^C$. For
$
                      delta=3 e^(-(K'-K-1)n b)
$
a net at distance $O(delta)$ with centers
on the unit sphere therefore costs at most
$(n b)^C delta^(-(2m-1))$ by pages fifteen
and sixteen of the #lp. At a fixed center
$v$ the probability of $norm(A_m v)<=C delta$
is at most $C' delta^(2m)$ by the bounded
planar density for one row and independence.

If the fiber meets $S_m without S_0$,
one of these events occurs. Integration
over base values in the bounded range
and Markov's inequality give
$
 "Pr"(vol_j (pi(S_m without S_0))>e^(-1000 b))
                                  <= (n b)^C delta e^(1000 b) .
$
Measurability holds by the semialgebraic
descriptions. The net was used only to
estimate the probability at a fixed
base value.

#pagebreak()
= Simultaneous estimates

Take integers $k_0=ceil(X)$ and $b>=k_0$.
As on page twenty-four of the #lp take
a maximal $r_0$-separated set of allowed
centers for $X=k_0$ and each $I,J$, now
in $xi$, with
$
                       r_0=e^(-B_0 (k_0-1)).
$
The scaled coordinates of page twenty-two
with $r=2r_0$ cover every chart as in that
argument, with all choices of ordinary
signs included. Indeed its center is
within $r_0$ of a net point and its radius
is at most $r_0$. Take $B_0$ large enough
at the outset so the twentyfold enlargement
keeps the required ordinary bounds by the
polynomial formulas. Use bounded ambient
dimension for the count. The total number
of choices for given $k_0,b$ is at most
$exp(C(n+k_0))$, including all index lists,
signs, $m$ and projections. Summing the
last probability bound over these choices
and $b>=k_0>=ceil(L)$ costs at most $e^(-n)$
by the term $-(K'-K-1)n b$ in $log delta$.

On the resulting event the volumes for
all coordinate projections of $S_m$ onto
$j$ or more axes are at most $C e^(-1000 b)$.
Use (16) of the #lp. At any mesh $tau$
between $e^(-18b)$ and one, at most
$
                          (n b)^C tau^(-d)
$
cubes suffice. Terms for $j$ or more
coordinates cost a bounded amount before
the polynomial factor since $48 dot 18<1000$.
All other terms have the indicated power.

#pagebreak()
= From packing to clearance

At mesh $e^(-15b)$ these cubes yield
total projected volume at most
$(n b)^C e^(-15b)$ onto *any* real
$j$-plane, since $j=d+1$. They are used
in $Y$ coordinates with scaling $r<=1$.
Use $b=ceil(C_(11) h)$ for a sufficiently
large fixed constant. This volume is at
most $e^(-12h)$. In the same estimate
take mesh $e^(-h)/10$ for the radius
$e^(-h)$ assertion. Taking $C_0=2 C_(11)K'$
in Theorem 2 gives both conclusions for
one or two rows, and for the full field
by using $m=2$. The full-field conclusion
follows deterministically since the event
has positive probability for the fixed
data and contains all the charts.

== Choosing the coordinates

On this event fix the individual chart
and $h$. Take fixed $B_1>B_0+10$ and then
$B_2>B_1+10$ sufficiently large. Use
$
          r=e^(-B_1 h), quad sigma=e^(-B_2 h) .
$
Choose $r_1,r_2$ independently and uniformly
in $[r,2r]$, $[sigma,2sigma]$, respectively.
Choose two coordinates $s,t$ in a Haar
unitary frame in ambient space centered
at $xi_0$, independently of the radii.
The complex dimension is at least three.
For a fixed vector of norm $l>0$, the
one- and two-coordinate densities after
division by $l$ are bounded, with absolute
bounds by the dimension restriction.

We choose $B_3>B_2$ last and put
$r_3=e^(-B_3 h)$.

#pagebreak()
= Clearing both boundaries

Use the scalar estimate of Theorem 2
at $h'=B_2 h$. At most $(n h')^C sigma^(-4)$
balls of radius $sigma$ cover the specified
small set. To meet the outer face of (5),
a ball center must have distance at least
$r/2$ from $xi_0$. Both coordinates
$s,t$ of the center have to be at most
$3sigma$ in modulus. This costs probability
at most $C(sigma/r)^4$. The independent
$r_1$ test costs at most $2 sigma/r$.
Thus the total probability is at most
$
                      C(n h')^C sigma/r^5 .
$
Choose $B_2$ large enough after $B_1$ that
this is below $1/10$, using $h>=log(n+2)$.

Next write $rho=e^(-B_3 h)$ and use the pair
estimate at $h''=B_3 h$ with at most
$(n h'')^C rho^(-2)$ balls of radius $rho$.
For one to meet $abs(s)=r_2$ with $abs(t)<=rho$,
its center must be at distance at least
$sigma/2$ from $xi_0$, with $abs(t)<=2rho$.
This costs at most $C(rho/sigma)^2$. Given
the frame the $r_2$ condition costs at
most $2rho/sigma$. Thus the total probability
is at most
$
                        C(n h'')^C rho/sigma^3 .
$
Choose $B_3$ so this too is below $1/10$.
These unconditional estimates suffice by
the union bound. Neither uses any regularity
of the faces inside the threefold. Taking
$C_1>C_0 B_3+10$ now gives (6) simultaneously.

#pagebreak()
= Properness and degree

For the map $(s,t,P_1)$, preimages of
compact subsets of the stated target are
closed in the compact set (5) and avoid
its boundary by (6) and the specified ranges
of $s,t$. For $(t,P)$ use both parts of (6)
and the range of $t$. These arguments apply
with every indicated perturbation. Thus both
maps are proper over the respective targets.
Their fibers there are compact analytic
subsets of affine space and hence finite.
All solutions are counted with positive
local degrees by holomorphy between complex
manifolds of equal dimension. Degree
invariance along paths of targets and
straight homotopies of the maps applies
since the solutions stay away from the
boundary. This proves the constancy and
the proximity claim of page six.

In (3) replace $H^0$ by a Taylor polynomial
of degree $ceil(C n)$ about $z_0$. On (5)
the resulting change in $P$ is at most
$a$, since the Taylor series is bounded
in the larger ball of radius $e^(-B_0 h)$
by $e^(C X)$ before truncation, and
$r_1<=2 e^(-B_1 h)$. Use geometric decay
as on page thirty-two of the #lp with $C$
large enough after $C_1$.

At an interior solution the equations in
(2) have independent rows in the extra
variables, using $2v_i$ and $v_i^3$ on the
diagonal in triangular order. The target
equations for the Taylor model therefore
give an isolated solution of this enlarged
polynomial system, with the same local
multiplicity by eliminating the extra
variables.

#pagebreak()
= Counting the genuine solutions

There are at most three blocks of extra
equations. Their degrees are at most four
and their number is absolutely bounded.
For the scalar target there are two
linear constraints $s,t$ and one equation
of degree $O(n)$. For the pair target
there is one linear constraint $t$ and
two equations of degree $O(n)$.
Bézout for isolated zeros gives the bounds
$C n$ and $C n^2$, respectively, including
multiplicities. The count only uses genuine
solutions in the compact part. There is
no requirement that the enlarged algebraic
system be zero-dimensional on the axes.
This completes Theorem 3.

== Scope

For inverse polynomial site margins and
ordinary reciprocal squares the estimate
uses $h=O(log(n+2))$ if inverse polynomial
widths suffice. Even at very small nonzero
exceptional squares the log cost for field
accuracy is $O(n log(n+2))$ at those scales.
The output concerns the ambient distance
to a solution of two rows and the degrees
of local maps. It imposes no lower bound
on the smallest singular value of the
spatial projection along such a solution.

In particular the linear coordinates in
(5) may involve the field contributions
of the exceptional poles. They can change
from chart to chart. A common selector
of signs on a large region, or a projection
comparison at a specified fixed frame,
would need a further argument.
