#set document(title: "Interpolation and real residues on a Coulomb polar curve")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.73in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let degthm = link("maxwell-trace-obstruction.typ")[the complex degree theorem]
#let orient = link("maxwell-oriented-contacts.typ")[the oriented estimate]
#let wedge = [∧]
#let cast = link("https://arxiv.org/pdf/2510.11865#page=6")[Castelnuovo's bound, Theorem 1.4]
#let ii = math.upright("i")
#let id = math.upright("I")
#let PP = math.bb("P")
#let ord = math.op("ord")
#let res = math.op("Res")
#let sgn = math.op("sgn")
#let sig = math.op("sig")
#let deg = math.op("deg")
#let rk = math.op("rank")

= Interpolation on a Coulomb polar curve

Can a residue argument remove the orientation sign in
#orient? We study the curve on which two components of
the force vanish. There is a natural symmetric matrix of
differentials on this curve. Its residue at each real
equilibrium has signature minus one, with a choice of
weight. Each conjugate pair has signature zero.

We give three results on this approach.

+ Allowing large pole divisors gives an exact signature
  identity. On real arcs the terms are precisely the jumps
  in the one-dimensional proof of Rolle's theorem.
+ For a different calculation using only a smaller space
  of functions, the polar curve has high genus. We prove a
  lower bound for the total rank of the local residue forms
  outside the sample. It exceeds the sample rank by a fixed
  proportion under the scalar series hypotheses below.
+ We give interpolation functions indexed by pairs of sites.
  They account for the leading dimension of the sample, but
  their full local modules need at least $(47-o(1))D$
  coefficients outside the sample, even retaining the
  vector directions.

All three statements are about a common force field on
the whole curve. The second is a restriction on one method
of counting dimensions. It allows arbitrary linear
combinations in a scalar series. It leaves open more
general vector spaces and cancellations between the local
forms. These paper arguments give no improvement to the
unrestricted count of equilibria.

#pagebreak()
= The curve and the matrix

Take $n>=5$ distinct sites $p_i$ in real three-space with
no three collinear, no four coplanar and no right triangle.
Use nonzero real strengths $q_i$. On the complex graph put
$
 X_i=x-p_i, quad r_i^2=X_i dot X_i != 0,
 quad F=sum_i q_i X_i/r_i^3 .
$
All products in the coordinates of space are bilinear.
Use oriented orthonormal axes with last axis $e$.
Let $C$ be the smooth projective model of
$
                  F_1=F_2=0, quad y=F_3 .
$
Use generic strengths and direction, in the sense verified
below. The sample $Z$ consists of the zeros of $F$ on the
open graph. By #degthm they are simple and number
$
  D=2^(n-3) (n-1)(9(n-1)(n-2)+16) .
$
Write $J=D_x F$ along the radical graph. On the open curve
use the differential $Omega$ and the symmetric matrix $A$
defined by
$
 d F_1 wedge d F_2 wedge Omega
   &= frac(d x_1 wedge d x_2 wedge d x_3, product_i r_i), \
 d y&=det J dot (product_i r_i) Omega,
 quad A= frac(W J Omega,y).                                   quad (1)
$
The first equation uses any local extension, with unique
restriction to the curve. For the weight $W$ one can take
any real rational function with all zeros and poles at the
boundary, meaning the points outside the open curve.

At $z in Z$ the residue matrix is $W J/(det J product_i r_i)$.
At a real lift $J$ is real symmetric, invertible and trace free,
so $sig J=-sgn det J$. Taking $W=product_i r_i$ thus gives
signature $-1$ there. Other products allow any sign parity.

#pagebreak()
= Two ways of counting local dimensions

For meromorphic columns $f,g$ of length three use the
symmetric pairing
$
                 res_P (f^top A g)
$
and take its rank on a specified space of germs. Only finitely
many coefficients, or jets, are needed for bounded poles.
For conjugate points take both summands on data respecting
conjugation. Their combined signature is zero. Their real
rank is the sum of their complex ranks.

The sample rank with regular columns is $3D$. By the
residue theorem a space of global columns is totally
isotropic in the direct sum of the local forms. Suppose
evaluation on $Z$ has rank $3D-o(D)$. One strategy would
be to pay for all the other local forms at total rank
$3D+o(D)$, with small signature. Then the sample itself
would have small signature by the two inertia bounds.

*Scalar series obstruction.* Use the model with triple
rings (3) and all other points normalized, or any further
real partial normalization, including $C$ itself. Take a
real linear series of scalar meromorphic functions on
that model with the following properties.

+ They generate a line bundle, viewed as a sheaf of
  meromorphic functions, at every point.
+ They are regular at $Z$ with no common zero there,
  and their dimension is at least $D-o(D)$.
+ In the open curve outside $Z$, the total order of
  vanishing of $det J$ at locations where the series allows
  poles is $o(D)$.

For the full local spaces of three independent entries in
this line bundle, the total rank *outside* $Z$ is at least
$
                        (7/2-o(1)) D .                          quad (2)
$
On the smooth model the coefficient improves to $11/2$.
All asymptotics are as $n$ grows. The argument does not
require a birational map defined by the series.

#pagebreak()
= Genericity in the open graph

We record the geometry used in (2). Work first over $CC$.
The open graph is smooth and irreducible. Indeed the squared
distances have independent square classes since they are
distinct irreducible quadratics, each of rank three after
translation. Thus adjoining the radicals gives a field of
degree $2^n$ at the generic point, and the graph is finite
étale over the complement of the quadrics.

Fix strengths with full simple sample. Off this sample
the projective map $[F]$ to $PP^2$ is dominant since near
a simple zero the three components give local coordinates.
A general fiber is smooth by generic smoothness. At the
sample itself every choice of direction gives independent
transverse rows.

Here the general fiber is also geometrically irreducible.
To see this, take the projective closure of the graph of
the map and resolve it, keeping the smooth open part.
Above a simple zero the graph is locally the blowup at
a smooth point and its exceptional plane gives a section
of the map to $PP^2$. In the Stein factorization the
intermediate integral variety finite over $PP^2$ therefore
has a section as well. Its image is closed of full dimension,
so the finite map is an isomorphism. The general proper fiber
is connected and smooth, hence irreducible. Its part over the
open graph with $F!=0$ is dense for general direction. The
transverse rows at a simple zero show that the zero itself
is in the closure.

We also take every signed sum of strengths nonzero.
All further generic conditions will follow from open
conditions on the direction and dimension counts in
strengths and direction. The resulting nonempty Zariski
open conditions can be met by real data with any prescribed
strength signs.

#pagebreak()
= Finite boundary points

We describe the branches and the order of $Omega$. As in
#degthm a finite point off the sites can have at most
three vanishing radii, and the corresponding $X_i$ are
independent. A single such $X_i$ is a nonzero null vector,
so it cannot be parallel to the real direction $e$.
Thus one vanishing radius off-site is impossible on $C$.

At a site write $r_i=t$, $x=p_i+t v$, $v dot v=1$.
The two transverse equations give $v_perp=O(t^2)$, where
the subscript denotes the components perpendicular to $e$.
Hence $v$ is bounded. Each exterior signing has two simple
branches, from $v=plus.minus e$. The volume in these
coordinates has order two and the two transverse derivatives
in $v_perp$ each contribute a factor $t^(-2)$ in the
Jacobian. Thus $ord Omega=2+4-1=5$ and $ord y=-2$.

For a pair $a,b$ the limit lies on the conic
$X_a dot X_a=X_b dot X_b=0$ and must satisfy
$
                   e dot (X_a times X_b)=0 .
$
Indeed the two projected columns must be dependent.
For generic $e$ the linear cut on the conic gives two
simple finite points and avoids all other distance zeros.
In coordinates centered at the midpoint, the conic is
a circle of negative squared radius in the perpendicular
plane. The cut is a diameter line. In particular the
points are nonreal.

The projected columns are nonzero, so the two vanishing
radii are comparable in modulus. Write $r_a=t$, $r_b=t v$
and use a parameter along the conic. In $t^3 F_perp$,
variation of $v$ changes the nonzero coefficient of the
second column. The simple determinant cut gives the other
independent variation. Each of three cube choices is
simple for each exterior signing. The volume has order
three, using the two radical coordinates. Hence
$ord Omega=3+6-2=7$ and $ord y=-3$.

#pagebreak()
= Nine branches at a triple

For a triple $I$ the two possible positions are
$
                     c_I plus.minus ii R_I nu_I ,
$
where $c_I$ is the circumcenter, $R_I$ the circumradius
and $nu_I$ a real unit normal. They are nonreal. At either
position, fix the $2^(n-3)$ choices of the exterior radicals
one at a time. Renumber the triple as $1,2,3$ locally.

The three columns $X_i$ give a basis. Write $e=sum b_i X_i$
and the exterior part of $F$ as $sum c_i X_i$ near this point.
All $b_i$ are units for generic direction. The equations are
$
        q_i/r_i^3+c_i=b_i y quad (1<=i<=3).
$
With $t=r_1$ they give $y=t^(-3)$ times a unit and
$r_i^3=t^3 U_i$ with $U_i$ analytic units. Indeed one
solves the first equation for $y$ and substitutes in the
others. The three radii are coordinates on the ambient
graph since the three squared distances are independent
coordinates downstairs.

Taking local cube roots of the units is an invertible
change of variables $s_i=r_i/U_i^(1/3)$ for $i=2,3$.
Thus the curve germ is
$
                   s_2^3=t^3, quad s_3^3=t^3 .                quad (3)
$
All nine branches off the origin solve the original
equations. The spatial volume has order five in
$t,r_2/t,r_3/t$. After multiplying the transverse force by
$t^3$ its derivative in the two ratios is invertible at the
limit, by the basis property and $b_1!=0$. Consequently
$ord Omega=5+6-3=8$ on each branch.

Write $N$ for the total number of these branches. Then
$
        N=18 dot 2^(n-3) binom(n,3),
        quad D=3N+O(2^n n^2).                                  quad (4)
$

#pagebreak()
= The projective boundary

Compactify the position by $[1:x:x dot x]$. At infinity
use the following chart, fixing a nonzero entry of $(X,u)$
to one and retaining the simultaneous sign identification
$(t,rho) tilde.equiv (-t,-rho)$.
$
 x=X/t^2, quad x dot x=u/t^2, quad X dot X=t^2 u, \
 rho_i=t r_i, quad
 rho_i^2=u-2 X dot p_i+t^2 norm(p_i)^2 .
$
These coordinates cover every unbounded sequence after
taking subsequences. Where $rho_i$ are nonzero write
$
       a=sum_i q_i/rho_i^3, quad B=sum_i q_i p_i/rho_i^3,
       quad F=t (a X-t^2 B).
$

At the vertex $X=0$ use $u=1$, $X=t v$, $v dot v=1$.
Here $a$ tends to a nonzero signed sum. The equations
force $v_perp=O(t)$, so again $v$ is bounded and
$v=plus.minus e$ gives simple limits. There are $2^n$
branches after the simultaneous identification. The
spatial volume has order $-4$ and $F_perp$ scales by
$t^2$ for each row. Thus
$
                ord Omega=n-8, quad ord y=2.
$

For $X!=0$ at $t=0$, the vector $X$ is null and independent
of $e$. At most two $rho_i$ can vanish. Three would make $X$
perpendicular to two independent real directions. The
limiting equations to use for excluding such zeros are
obtained from
$
            a=t^2 alpha, quad det(X,e,B)=0,
            quad B=alpha X+beta e
$
on the curve, where $alpha$ extends as a linear function
of $B$ in a local frame. A single vanishing $rho_i$ is
impossible by the first equation. For two, the two rows
on their large coefficients have independent limits since
$det(X,e,p_i-p_j)!=0$ for generic $e$ at either of the two
null directions orthogonal to $p_i-p_j$.

#pagebreak()
= Ordinary branches at infinity

It remains to work at $X!=0$ and with every $rho_i!=0$.
On the smooth surface $t=0$ the equations are
$
                   a=0, quad det(X,e,B)=0 .
$
They are independent linear conditions in $q$, since the
sites affinely span space. Thus the incidence is smooth of
the dimension of strength space. By generic smoothness,
for generic strengths the solutions are finite and simple.
The extra condition $beta=0$ would be a third independent
condition, so it does not occur. These dimension arguments
apply also with the direction as a parameter in the stated
open set.

Consequently $t$ is a local parameter, and $y=-t^3 beta$
has order three. There is no further ramification from the
simultaneous sign identification since the limiting $rho_i$
are nonzero. To compute the volume take $X_1=1$ in a
suitable frame and solve $X dot X=t^2 u$ for a nonzero
$X_3$. The derivative in $u$ is $t^2/(2X_3)$. Thus
$d x_1 wedge d x_2 wedge d x_3$ has order $-5$ in
$t,X_2,u$. In a moving transverse frame the two force
components have factors $t,t^3$ before the two regular
rows of page seven. The frame is invertible since $X,e$
are independent. This proves
$
                       ord Omega=n-9 .
$

Write $M$ for the number of these ordinary branches.
At all branches at infinity each $r_i$ has one simple
pole. Its finite zeros are simple. The triples containing
$i$ give $3N/n$ such zeros and the site contributes $2^n$,
canceling the vertex. For each of the $n-1$ pairs containing
$i$ there are $2 dot 3 dot 2^(n-2)$ branches. Comparing
degrees of the zeros and poles of $r_i$ gives
$
  M=frac(3N,n)+6(n-1)2^(n-2), quad n M=3N+O(2^n n^2).                      quad (5)
$

#pagebreak()
= Two genera

The calculations give the following list. The orders in
the last column follow directly from (1), using the order
of $d y$ and the orders of the radicals.

#align(center)[
#table(columns: (auto, auto, auto, auto), inset: 6pt,
  stroke: 0.5pt + luma(175),
  [Location], [$ord Omega$], [$ord y$], [$ord det J$],
  [Site], [$5$], [$-2$], [$-9$],
  [Pair], [$7$], [$-3$], [$-13$],
  [Triple], [$8$], [$-3$], [$-15$],
  [Ordinary infinity], [$n-9$], [$3$], [$11$],
  [Vertex], [$n-8$], [$2$], [$9$],
)]
On the open graph $Omega$ has neither zeros nor poles.
Consequently the genus $g$ of $C$ satisfies
$
           2g-2=8N+n M+O(2^n n^2)=11N+o(N).                 quad (6)
$
Here and below $O(2^n n^2)=o(N)$ by (4).

Let $C_*$ be the curve with the triple germs (3), normalized
everywhere else. Equivalently, take the closure with the
finite radial coordinates and normalize except at these
points. One may take the partial normalization by using
the normalization algebra away from these points and
the original local rings there.

At a triple the completed normalization is the sum of nine
power series rings. In degree $j$ the image of (3) has basis
the characters of the two cube choices with exponents
$a,b in {0,1,2}$ and $a+b<=j$. Indeed use the monomials
$t^(j-a-b)s_2^a s_3^b$. Thus the dimensions start
$1,3,6,8,9$ and remain nine. The colength is
$8+6+3+1=18$. The normalization exact sequence now gives
the arithmetic genus
$
            p_a (C_*)=g+18 N/9=(15/2)N+o(N).                 quad (7)
$

#pagebreak()
= The local rank calculation

At a smooth point take a parameter $s$, real at a real
point. Write the symmetric matrix of differentials
locally by invertible congruence as
$
                  op("diag")(a_i s^(m_i)) d s ,
$
where $a_i$ are nonvanishing series. The three integers
$m_i$ here are local orders, unrelated to the site labels.
To see this diagonal form, choose an entry of least order.
If necessary take a sum of basis vectors to get a diagonal
entry of that order. Clear its row and column over the
power series ring and repeat. The matrix is generically
invertible since $J$ is invertible at $Z$.

Allow poles of order $k$ in each component, with negative
$k$ imposing vanishing. For the pairing of page three,
each diagonal term has rank
$
                         (2k-m_i)_+ ,                           quad (8)
$
where $u_+=max(u,0)$. Indeed remove the unit by a local
square root up to a constant sign at real points. The form
on the coefficients starting at order $-k$ is a signed
reversal matrix of the indicated length, with zero
pairings beyond it. At a real point the signature of
this term is $sgn a_i (0)$ if the length is odd and
zero otherwise.

At a triple on $C_*$ use the sum of residues over its
nine branches. The local space for a line bundle in a
meromorphic trivialization is a common generator times
the ring (3), in each of the three components. Thus one
takes the local form on the normalization with the
generator's pole orders and restricts it in codimension
$3 dot 18$. Restriction costs at most twice the codimension
in rank. For any intermediate model $C'$ use the same
argument with its own local colengths in the normalization.
If $Delta$ is their sum, then $0<=Delta<=2N$ and
$p_a (C')=g+Delta$. These calculations work on germs
because all pairings factor through finite jets.

#pagebreak()
= The cost outside the sample

We now prove (2). Let $d$ be the degree of the line
bundle in the scalar series hypotheses. On $C$, write
$k_P$ for the pole order of its local generator, so
$sum_P k_P=d$. This uses degree preservation on pulling
back a line bundle to the normalization, also immediate
from the length correction in the normalization sequence.
The generator is a unit at $Z$.

At all boundary points taken together, (1) and page nine
give
$
   sum_"boundary" ord det A
   &=18 N+3 n M+O(2^n n^2) \
   &=27 N+o(N).                                                quad (9)
$
Indeed the determinant differential has order
$ord det J+3 ord Omega-3 ord y+3 ord W$. The weight
orders sum to zero on the boundary since its divisor is
supported there.

Outside the boundary and $Z$, $A$ is regular, with
determinant order $ord det J$. For nonpositive
$k_P$ zero rank already bounds $6k_P$ from above. For $k_P>0$ we can
lose at most the determinant order from $6k_P$ by (8).
The total of these losses is $o(N)$ by hypothesis.

At the boundary apply (8) first on the normalization.
The further loss at the triples in passing to $C'$ is
at most $6 Delta<=12N$. Thus for the total
rank $R$ of the extra forms one has
$
                       R>=6d-27 N-6 Delta-o(N).                        quad (10)
$
These are ranks on the full local spaces. Restriction to
the evaluated global sections can have much smaller rank.
The estimate concerns a calculation that pays for the
local forms separately.

#pagebreak()
= Degree forced by the scalar series

Let $r$ be the projective dimension of the series, so
$r>=3N-o(N)$. It maps $C'$ finitely with some degree $b$
onto an integral curve $Y$ of degree $d/b$ in its span.
By #cast
$
   p_a (Y) <= sum_(j>=1) (d/b-1-j(r-1))_+ .
$
We claim $d>=(29/4)N+Delta/2-o(N)$. It suffices to
consider $d<=(33/4)N$, as $Delta<=2N$. Since $d/b>=r$
by nondegeneracy, we have $b<=2$ for large $n$.

If $b=2$ there is a nontrivial involution on $C$ with
quotient the normalization of $Y$. It moves some $r_i$,
since their squares recover $x$ by affine spanning.
Hence it has at most $2(M+2^n)$ fixed points. Indeed
compare this $r_i$ and its transform as maps to $PP^1$
and pull back the diagonal of bidegree $(1,1)$.
This is $o(N)$ by (5). Riemann–Hurwitz gives quotient
genus at least $(11/4)N-o(N)$ by (6). But the displayed
bound gives at most $(33/8-3)N+o(N)$ even for $p_a (Y)$.

Thus $b=1$, and $p_a (Y)>=p_a (C')=g+Delta$ by the
structure sheaf sequence of the finite birational map.
Only the first two terms in the sum can contribute.
Both must contribute since the first alone is at most
$(33/4-3)N+o(N)<g$. Hence
$
 (11/2)N+Delta<=2d-9N+o(N),
$
as claimed. By (10) this proves (2), since
$
 R>=(33/2)N-3 Delta-o(N)>=(7/2)D-o(D).
$
For $C'=C$ one has $Delta=0$, giving the stronger bound.

#pagebreak()
= What large divisors do

There is a different use of the residue theorem that
escapes the hypotheses on the smaller scalar series.
Work on the smooth curve $C$ and allow a real divisor
$E=sum_P k_P P$, with $k_P=0$ on $Z$. At $P$ write
$m_(P i)$ for the orders in (8). Take $E$ of sufficiently
large degree, in particular
$
      deg E>max(2g-2, sum_P max_i m_(P i)).
$
All but finitely many orders are zero. On the direct sum
of local forms, including the sample, divide each by its
radical. The resulting real dimension is
$
     L &=sum_(P,i) (2k_P-m_(P i))_+ \
       &=6(deg E+1-g)+sum_(P,i) (m_(P i)-2k_P)_+.              quad (11)
$
Indeed $det A$ is a cubic differential and hence its
orders sum to $3(2g-2)$.

Use all global real columns with poles allowed by $E$.
They inject into these local quotients. A column in the
kernel has every entry of order at least
$k_P-max_i m_(P i)$ at each $P$, by the reversal matrix
calculation. This bound holds also where a local term
has length zero. The sum is positive, impossible for a
nonzero meromorphic entry.

By Riemann–Roch and conjugation the real dimension of
the columns is $3(deg E+1-g)$. They are totally isotropic
by the residue theorem. Thus the absolute signature is
bounded by the last sum in (11). One can arrange that
sum to vanish by taking all $2k_P>=max_i m_(P i)$ and
adding enough further poles away from the sample. The
orders at $Z$ are all $-1$.

#pagebreak()
= The real identity

With those large poles the total signature is zero.
This conclusion involves extra terms even at points
where $A$ is regular. At a real point every *odd* order
$m_(P i)$ contributes the sign of its leading coefficient.
If the poles are reduced until that contribution drops
out, the corresponding term of the excess in (11) is
at least one.

Take a real arc off the boundary and put
$chi=sgn(frac(W,product_i r_i))$, constant there. Choose an
oriented real parameter $s$ and write $Omega=h d s$.
At a sample point the contribution is $-chi$ by (1).
Away from the sample the matrix is regular. Its only
possible signature contributions occur at critical
points of $y$, since
$
                  y'=h det J product_i r_i .
$

At such a point $J$ has rank two by independence of
its transverse rows. Its two nonzero eigenvalues have
opposite signs since the trace vanishes. In constant
orthonormal coordinates take the corresponding principal
block $H$, so $det H<0$ nearby. Eliminating this block
leaves the scalar differential
$
    frac(W h, y) frac(det J, det H) d s
      = frac(W, product_i r_i) frac(y',y det H) d s .
$
The block itself has order zero. Consequently an odd
order zero of $y'$ contributes $-chi$ times the sign of
the leading coefficient of $y y'$. An even order zero
contributes zero.

Equivalently, including the simple zeros of $y$, each
contribution is $-chi$ times half the jump of $sgn(y y')$.
Indeed at a simple zero of $y$ this product has a simple
zero with positive derivative.

#pagebreak()
= Counting turns

The real locus of the smooth projective model is a
finite union of circles. Cut these at the boundary.
The number of resulting open intervals is at most
$(n+1)2^n$ by the site and vertex counts. All other
boundary points are nonreal, including ordinary infinity
since $X$ there spans a null line.

On each interval the jumps telescope, with total
contribution bounded by one in absolute value. On a
circle with no cuts their sum vanishes. In particular
with $W=product_i r_i$ the number of real sample points
is bounded by
$
     (n+1)2^n + "the number of real turns of" y ,
$
where turns are points of the open curve with $y'$ zero
of odd order. More precisely, it is the turns at which
$y^2$ has a local maximum that offset the sample terms.
This is the usual Rolle bound between consecutive
zeros. Real turns have yet to be controlled in order
to get a saving from this identity.

The complex number of potential terms is large. The
sum of orders of $det J$ on the open curve is
$
                       15 N+O(2^n n^2),
$
by the boundary table on page nine. This includes
multiplicities. The identity does not imply that a
positive proportion of these critical points are real.
In particular neither the size of this divisor nor
the lower bound (2) is a lower bound on the real
count.

#pagebreak()
= The local rank at a triple

For comparison we compute two exact ranks on the ring
$R$ in (3). Allow each entry in $t^(-6) R$. On the nine
branches put
$
                      theta=frac(d t,9s_2^2 s_3^2).
$
For $f in R[t^(-1)]$, the sum of the residues of
$f theta$ extracts the coefficient of $t^(-1)s_2^2 s_3^2$
in the basis $s_2^a s_3^b$ for $0<=a,b<=2$ over the
Laurent series field. This follows by summing the two
cube characters. Pairing against every element of $R$
therefore gives zero precisely for $f in R$. Indeed one
can multiply by the complementary powers of $s_2,s_3$
and any nonnegative power of $t$.

In these coordinates $Omega$ equals $t^12 theta$ times
a unit in $R$. To see the unit statement, the spatial
volume divided by the product of all radicals becomes
a unit times $d r_1 wedge d r_2 wedge d r_3$. For the
two transverse equations one can use
$
       q_i/r_i^3+c_i-(b_i/b_1)(q_1/t^3+c_1),
       quad i=2,3 ,
$
by an invertible change of rows. Multiplication of row
$i$ by $t^3 r_i^3$ gives a unit times $s_i^3-t^3$.
The product of the multipliers is $t^12$ times a unit
on the curve. Taking the two transverse residues proves
the claim, since the regular equations in (3) give
$theta$ and the coordinate change has unit Jacobian.

#pagebreak()
= Two choices of weight

Over $R$, the matrix $t^6 J$ is congruent to a diagonal
matrix with entries $r_i$ times units for $i=1,2,3$.
Indeed the three columns $X_i$ form an invertible matrix
and
$
 J=sum_j q_j (id / r_j^3-3 X_j X_j^top / r_j^5).
$
Thus after a change of basis the leading diagonal entries
are $-3q_i t^6/r_i^5$, each $r_i$ times a unit, and the
remaining matrix has entries in $t^3 R$. Since each $r_i$
divides $t^3$ in $R$ with quotient in the maximal ideal,
ordinary symmetric elimination works over this ring,
retaining the same error ideal.

For $W=1$, the form on $t^(-6) R^3$ therefore becomes
three scalar residue forms on $R$ with differentials
$
                       t^(-3) r_i theta
$
times units. Here $1/y$ has order three and is $t^3$
times a unit in $R$. The coefficient shown is a unit
times $1/r_i^2$ before $theta$. The scalar rank is
$dim_CC (R slash (r_i^2))=18$ by page sixteen. Indeed $R$ is
free of rank nine over the series ring in each of
$t,s_2,s_3$, and $r_i$ is associated to the corresponding
coordinate.

For $W=frac(1,product_j r_j)$, the denominator for each
channel becomes $r_i^2 r_1 r_2 r_3$ up to a unit.
The scalar rank is now $45$. The lengths add because
the factors are nonzero divisors. These are ranks at a
single point of $C_*$, including its nine branches.
The latter weight gives a constant sign at the
real sample. The first gives a parity.

#pagebreak()
= A family of pair functions

We finish with an interpolation example, to show how
the hypotheses of (2) can arise. Label one site $0$.
Call the others weak, in anticipation of the proof.
For $a<b$ both weak, put
$
        T_(a b)=X_a times X_b,
        quad S subset.eq {0,...,n-1} without {a,b},
        quad r_S=product_(i in S) r_i .
$
Use one generic real linear coordinate $z$ in position.
It separates the two positions for each weak triple and
all these positions from one another. Also at each,
the derivative of $z$ in any one of the three squared
radius coordinates is nonzero. These requirements
exclude only finitely many proper linear subspaces.

For $1<=k,l<=3$ use the vector functions
$
       T_(a b) r_a^(-k) r_b^(-l) r_S z^j ,
       quad 0<=j<L_S,                                         quad (12) \
       L_S=2 sum_(i!=0,a,b) (2-bold(1)_(i in S)) ,
$
where the sum is over the weak labels other than $a,b$.
Their vector evaluations on the common simple sample
are linearly independent for generic strengths.

Indeed the mean of $L_S$ for fixed pair is $3(n-3)$,
so the number of columns in (12) is
$
 9 binom(n-1,2) 2^(n-2) 3(n-3)
      =3 dot 54 dot 2^(n-3) binom(n-1,3) .
$
This is exactly three times the number of sample
points specializing to weak triples in #degthm.
It is $3D-O(2^n n^2)$. We prove independence using
only those points.

#pagebreak()
= A limit of the evaluation matrix

Put $q_0=1$ and all weak $q_i=epsilon^6$. At a weak
triple $I$, fix one limiting position and all exterior
signs. Use its three radial coordinates $r_i$.
The equations for the sample take the form
$
              epsilon^6/r_i^3=lambda_i (r,epsilon),
                         quad i in I .
$
Here the $lambda_i$ are analytic units. They are the
coordinates of the negative exterior force in the basis
of the three $X_i$. At the limit each coordinate is
nonzero by affine independence of the four sites and
the fact that the limiting position lies in no real
plane through $p_0$ and two sites of the triple. Indeed
its imaginary part is normal to the triple plane, and
its real part is the circumcenter off every edge line
by the nonright condition.

Thus the scaled coordinates $v_i=r_i/epsilon^2$ tend
to independent triples of cube choices at the $27$
nearby sample points. Each choice is simple by the
implicit function theorem.

Multiply each row of the evaluation matrix here by
$
                   epsilon^(-6) product_(i in I) r_i^3 .
$
Every column omits at least one label $i in I$ from
its pair. Replace the resulting factor $r_i^3$ by
$epsilon^6/lambda_i$ to cancel the negative power of
$epsilon$. This gives analytic entries. If the pair
omits at least two labels of $I$, the other factor can
be replaced too, giving an entry divisible by $epsilon^6$.

#pagebreak()
= Extracting the jets

In each of the three vector components, interpolate
the new rows by the monomials $v^alpha$ with all
$0<=alpha_i<=2$. The interpolation matrix has bounded
inverse near zero by the product Vandermonde limit.
Divide the coefficient at $alpha$ by
$epsilon^(2 sum_i alpha_i)$.

For any analytic entry this gives in the limit precisely
the coefficients of its reduction at $epsilon=0$ in
$
              B=CC[r_i : i in I] slash (r_i^3 : i in I).
$
Indeed give each $r_i$ weight two and $epsilon$ weight
one. Truncate through weight twelve and replace powers
$r_i^3$ as on page nineteen, expanding the analytic units
through the required weight. This never decreases weight,
and replacements at equal weight strictly lower radial
degree. Terms of higher weight give $O(epsilon^13)$ on
the rows and vanish after all the divisions. Every
replacement contributes a positive power of $epsilon$,
so it leaves no term in the limiting reduction.

Only pairs inside $I$ remain. For $I={a,b,i}$ their
columns at the pair $a,b$ are the classes in $B^3$ of
$
     T_(a b) lambda_i^(-1) r_a^(3-k) r_b^(3-l) r_S z^j ,
$
with the units evaluated at $epsilon=0$. The three
vectors $T_(a b)$ of the three pairs form a basis over
$B$ since the three $X_i$ do at the limit. Thus any
relation in this limiting matrix splits by pairs.
At each pair cancel the common unit $lambda_i^(-1)$
for the given exterior signing.

#pagebreak()
= Independence

For a fixed pair write a proposed relation using
polynomials $P_(k l S)$ of degrees below $L_S$.
After the cancellations, the exterior signs separate
the subsets $S without {i}$ by independence of the
sign characters. The exterior radicals on a chosen
branch are units depending only on the three squared
radii. Remove those common units. The remaining two
possibilities for membership of $i$ in $S$ separate
by parity in $r_i$ since $z$ depends on squared radii.
Consequently for each $S$ and each third weak label $i$
we have, at both positions,
$
 sum_(k,l) r_a^(3-k) r_b^(3-l) P_(k l S) (z)
     =0 mod (r_a^3, r_b^3, r_i^(3-bold(1)_(i in S))) .
$

Induct in increasing total degree $(3-k)+(3-l)$.
Once the lower degree polynomials have vanished
identically, the coefficient of $r_a^(3-k) r_b^(3-l)$
comes from that pair of exponents alone, with $z$
restricted to $r_a=r_b=0$. This forces a zero of
$P_(k l S)$ at the position's $z$ value, of order at
least two when $i in.not S$ by the nonzero derivative
in $r_i^2$. Over all $i$ and both positions there are
$L_S$ conditions counting multiplicity at distinct
values. Hence this polynomial is zero as well.

The limiting square matrix is invertible. Therefore
so is the matrix on these rows for small nonzero
$epsilon$. The simple points persist under perturbation,
and existence of such a nonzero minor is constructible
in the strengths by projection from ordered samples.
Since it holds on a complex open neighborhood it holds
on a nonempty Zariski open set. This proves the claim
on (12).

#pagebreak()
= Cost of the example

Span a scalar series by all components of (12).
Its dimension is at least $D-O(2^n n^2)$ by the vector
rank. Ratios recover each $r_i$ by changing just one
exterior bit in a pair omitting $i$, taking $j=0$.
The squared radii then recover $x$ by affine spanning.
Thus the map is birational.

On the open curve the functions are regular with no
common zero, since the weak sites are not collinear.
At the smooth boundary points take the maximum pole
order to define the bundle, allowing negative values.
At a triple the entries belong to $t^(-6) R$ since all
three radial cubes are $t^3$ times units. Some entry
generates that module. Take two weak labels in the
triple, both powers three, $S$ empty and $j=0$.
Their cross product has a nonzero component there.
This verifies the base point and local conditions for
(2), including at triples containing the anchor.

In fact the powers of $z$ make this example expensive
at ordinary infinity. Take $z$ generic also for those
finitely many branches, so its order there is $-2$.
Some component of $T_(a b)$ has order $-2$ since the
nonzero null direction cannot be parallel to the real
difference of sites. With $S$ empty, $k=l=1$ and
$j=4(n-3)-1$, the pole order there is $8n+O(1)$.
By (5) this already sums to $24N+o(N)$ at ordinary
infinity.

Write $L$ for this line bundle on $C_*$. At each point
let $U$ be the local module generated by the *vectors*
in (12), allowing regular function coefficients. This
is a submodule of $L^(⊕3)$. We next bound its
colength, so the argument applies even if one uses
only this smaller local space for the residue pairing.

#pagebreak()
= The vector module at finite points

At every finite point one can choose three weak labels
$a,b,c$ whose $X_a,X_b,X_c$ are a basis there, since
the differences of weak sites span space for $n>=5$.
Consequently their three pair directions form a basis
over the local ring. Each direction belongs to $U$.
Indeed take $k=l=1$, $j=0$ and $S$ empty, and multiply
by the two corresponding radicals. Thus $U$ contains
all regular columns and agrees with $L^(⊕3)$ on the
open curve.

At sites and pair contacts the maximum pole order
is between zero and six. Hence the colength is at
most $18$ at each. At a triple involving the anchor
the containment of regular columns suffices as well.
The colength is at most
$
                3 dim_CC (R slash (t^6))=162 .
$
Here $R$ has rank nine over the series ring in $t$.
There are only $O(2^n n^2)$ points of these three types
taken together.

At every triple of weak labels take its three internal
pairs, with $k=l=3$, $j=0$ and $S$ empty. The directions
give a basis and each multiplier is $t^(-6)$ times
a unit. Thus
$
                       U=t^(-6) R^3
$
at every such point, with no loss in colength.

It follows that the total colength at finite points
is $O(2^n n^2)$. The contribution of finite points to
$deg L$ is $6N+O(2^n n^2)$, using the nine branches of
each triple on the normalization.

#pagebreak()
= The vector module at infinity

Let the position have pole order $m$, two at ordinary
infinity and one over the vertex. Write $v$ for the
leading vector and choose $z$ generic there also, with
pole order $m$. For a column in (12) its pole order is
at most
$
         m-k-l+abs(S)+m j <= 4(n-3)m-1 .
$
Indeed $T_(a b)$ is affine linear and every weak label
in $S$ lowers the maximum $j$ by two. The anchor is free.

Take a weak triple for which
$
                 det(v,p_b-p_a,p_c-p_a)!=0 .
$
Such a choice exists by affine spanning. On each of
its three pairs use $k=l=1$, $S={0}$,
$j=4(n-3)-1$. The pole bound is attained on every
one of these columns since $v$ is not parallel to
any of the three differences. The determinant of the
three directions is up to sign
$det(X_a,X_b,X_c)^2$, of pole order $2m$. Thus, in the
local basis of $L^(⊕3)$, the determinant of the
three columns vanishes to order $3m-2m=m$. This bounds
the colength by $m$ by elementary divisors.

By (5) we obtain $deg L=30N+O(2^n n^2)$ and the total
colength is $O(2^n n^2)$. Restriction to $U$ therefore
loses only $o(N)$ in rank. Applying (10) with $Delta=2N$
gives for the full local vector modules outside $Z$
$
           R_U >= (180-27-12)N-o(N)=47D-o(D).
$
This large rank counts local coefficients independently.
The rank on actual global columns can be much smaller.
Control of those restricted pairings, or of the real
turns in the large divisor calculation, remains open.
