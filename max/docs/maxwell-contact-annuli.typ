#set document(title: "Opposite changes of two distances on Coulomb annuli")
#set page(paper: "us-letter", margin: (x: 0.84in, y: 0.72in), numbering: "1")
#set text(size: 13.35pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let ca = link("maxwell-complex-coarea.typ")[complex coarea estimate]
#let wp = link("maxwell-weighted-jets.typ")[weighted jet estimate]
#let ii = math.upright("i")
#let grad = math.nabla

= Two distances on Coulomb annuli

On a complex curve of solutions we can have two very small
distances whose logarithms change by large amounts in opposite
directions. Their sum stays nearly constant, even while the
two distances exchange order. We give examples for the random
lines of the #ca. The sites and initial charges are real.

Fix any integer $M>=200$. For every sufficiently large $n$ use
$
                        delta=n^(-n).
$
Take $n$ sites $p_j$ in the real unit ball in dimension three.
Let $X$ be four times the spatial position and put
$b_j=4p_j$. Consider
$
 R_j^2=(X-b_j) dot (X-b_j)!=0, \
 grad_X sum_j frac(q_j (1+lambda c_j),R_j)=0 .               quad (1)
$
The dot product is bilinear. Choose $c_j$ independently uniform
in the complex disk of radius $1/2$. Use the same $c_j$ for
all $lambda$. The gradient in (1) uses the local holomorphic
radicals.

*Theorem.* There exist rational sites with $b_1=-e_1$,
$b_2=e_1$ and real signed charges with
$
 q_1=q_2=delta^100, quad
               c_* n^(-2)<=abs(q_j)<=C_* quad (j>=3),
$
with some exterior strength of modulus at least $1/2$.
Every four distinct columns among
$
                  (1,p_j,norm(p_j)^2), quad (0,0,1)
$
have least singular value at least $n^(-40)$. With probability
at least $rho_*>0$ there is a solution of (1) depending
holomorphically on $r=R_1$ as specified on page two.
The constants and the threshold for $n$ can depend on $M$.

#pagebreak()
= The annuli and the connecting sector

Use the closed region
$
              delta^(3/5)<=abs(r)<=delta^(2/5) ,
$
keeping all $r$ satisfying at least one of
$
   abs(r)<=sqrt(delta)/4, quad abs(r)>=4 sqrt(delta), quad
                 abs(arg r)<=pi/16 .                         quad (2)
$
Use the principal argument in the sector condition.
The solution, including $lambda=lambda(r)$, is holomorphic
on a neighborhood of this connected set. Write $s=R_2$,
$X_*=(0,ii,0)$. We have there
$
 norm(X-X_*) &<= C delta^(4/5), \
 s &= delta/r+delta^2+O(delta^(M-16)), \
 delta^(M+2)&<=abs(lambda)<=delta^M, quad
              c<=abs(r lambda'/lambda)<=C.                  quad (3)
$
Here and below the positive constants $c,C$ can depend on
$M$. All exterior radicals $R_j$, $j>=3$, have arguments
within $pi/8$ of zero, with moduli between fixed positive
constants. At every point the spatial derivative of the
three equations in (1) is invertible at fixed $lambda$.

In particular these are simple solutions even at perturbation
sizes smaller than an arbitrarily high fixed power of the
weak strength. Both annuli have logarithmic width
$(log(1/delta))/10-log 4$. As $r$ traverses a full circle
counterclockwise, $lambda$ has winding number six on the inner
annulus and two on the outer one. The sector joins the two.

The two labels use only a small displacement from the
relation $r s=delta$. The term $delta^2$ in $s$ is important.
It will let us recover $r$ from the two *squared* distances
on the target graph before correcting the equations.

#pagebreak()
= Logarithmic depths

For any exterior reference $o$ put
$
        G_i=R_i^2/R_o^2, quad t_i=-log abs(G_i).
$
This is the normalization in the #wp with a change of
reference label. Put $D=log(1/delta)=n log n$. From (3),
$
 t_1&= -2log abs(r)+log abs(R_o (X_* )^2)+O(delta^(4/5)), \
 t_2&= 2D+2log abs(r)+log abs(R_o (X_* )^2)+O(delta^(4/5)).
                                                               quad (4)
$
Indeed $frac(r s,delta)=1+O(delta^(7/5))$. The exterior squares
change by $O(delta^(4/5))$ from values bounded away from
zero. Thus between the two ends of the positive interval in
(2) one depth decreases by $2D/5+o(1)$ and the other increases
by $2D/5+o(1)$. At all intervening points their sum changes
by $o(1)$. Each other depth is $O(1)$.

The parameter $M$ can be taken arbitrarily large before
choosing $n$. The maximum depth of a strength after dividing
the charges by their maximum modulus is always $100D+O(1)$.
The strength depth, the geometric exponent and the fractions
in (2) do not grow with $M$.

We first construct an analytic potential with a curve of
critical points. Its regular part can be matched to high
order by fixed real sites outside the contact. An additional
term and the random direction will give the small nonzero
$lambda$.

#pagebreak()
= A plane curve in the contact coordinates

Write $X=(x,y,z)$ and set
$
   U=(x+1)^2+y^2+z^2, quad V=(x-1)^2+y^2+z^2 .
$
Use $(U,V,z)$ as coordinates near $X_*$. The inverse is
$
 x=(U-V)/4, quad y=ii sqrt(1+x^2+z^2-(U+V)/2),
$
with the square root near one. The model curve has $z=0$
and
$
      U=r^2, quad s_0=delta/r+delta^2, quad V_0=s_0^2 .
$
For later estimates allow the full larger annulus
$
           delta^(3/5)/2<abs(r)<2delta^(2/5).               quad (5)
$
Throughout it $abs(U),abs(V_0)$ are at most $C delta^(4/5)$
and at least $c delta^(6/5)$.

Set
$
   B=U V-delta^2-delta^4 U, quad P=B^2-4delta^6 U.
$
On the curve $B=2delta^3 r$, so $P=0$. In the two plane
variables take
$
 I&=frac(2delta^2(V+delta^4)-U(V-delta^4)^2,delta^4), \
 J&=frac(2U(delta^2+delta^4 U)-U^2 V,(delta^2-delta^4 U)^2).
$
Then
$
      U I=1-P/delta^4, quad V J=1-frac(P,(delta^2-delta^4 U)^2).
$
The functions $I,J$ are holomorphic and $O(delta^(-4))$
on a fixed bidisk about zero. Thus along $P=0$ we have
representatives of both inverses with a controlled extension
through the origin.

#pagebreak()
= Matching the value and first derivatives

Define
$
  R=frac(B,2delta^3), quad S=delta R I+delta^2, quad
                T_1=R I, quad T_2=S J .
$
On the model curve $R=r$, $S=s_0$ and $T_1,T_2$ equal the
corresponding inverse radicals. The $T_i$ are both
$O(delta^(-10))$ on the fixed bidisk.

For a variable $u$ and an approximate inverse square root
$T$ put
$
                   N(u,T)=(3T-u T^3)/2.
$
Where $T$ equals the chosen inverse square root of $u$,
this has the same value and differential as that inverse
square root. Indeed there the coefficient of $d T$ is zero
and the coefficient of $d u$ is $-T^3/2$. Use the function
$
 A(U,V)=-delta^100 (N(U,T_1)+N(V,T_2)).
$
It is holomorphic of size $O(delta^70)$ on the fixed bidisk.
After adding the two singular potentials of charges
$delta^100$, it has value and first derivatives zero on the
model curve, using the indicated local branches.

The regular plane data we will need are
$
                     A+delta P^2+delta^M U^2 .               quad (6)
$
The middle term preserves the vanishing and supplies a large
enough second derivative transverse to the curve. The last
term will be kept separate until we vary the strengths.
All the coefficients in the formulas for (6) are real.
Only the evaluation point is complex.

#pagebreak()
= An even harmonic extension

For a holomorphic germ $B_0(U,V)$ on the fixed bidisk use
its plane function $f(x,y)=B_0(U,V)$ at $z=0$. Define
$
 E[B_0](x,y,z)= sum_(l>=0) frac((-1)^l z^(2l),(2l)!)
                          (partial_x^2+partial_y^2)^l f(x,y).
$
On a fixed smaller neighborhood of $X_*$ this is harmonic,
even in $z$, and bounded by a constant times the original
supremum. Indeed on a smaller plane bidisk the derivatives
of order $2l$ are bounded by that supremum times
$(2l)! C^(2l+1)$ by Cauchy's estimates. The binomial sum
costs $2^l$, giving convergence for small $abs(z)$. The
differential equation follows term by term. Further fixed
shrinkings allow derivative estimates of any fixed order.

Put
$
  L_0=delta^100 (U^(-1/2)+V^(-1/2))+E[A+delta P^2].
$
This is harmonic near each point of the model curve with
the selected branches. In the coordinates $(U,V,z)$ the
extension is still even in $z$, by the inverse formula
on page four. Hence all first derivatives of $L_0$ vanish
on the curve. The $z$ direction has no mixed entries in
the Hessian there.

Write $h=(L_0)_(V V)$ and $k=(L_0)_(z z)$ in these
coordinates on the curve. The second of these is also the
physical $z$ derivative of order two at fixed $x,y$.
Indeed the two coordinate vectors coincide there and the
gradient is zero. The first satisfies
$
                  h=2delta P_V^2+O(delta^70).
$
The contribution of $V^(-1/2)$ with its coefficient is
$O(delta^97)$ by (5).

#pagebreak()
= The other second derivative

On the curve the two derivatives of $P$ are
$
  P_U=4delta^5/r+4delta^6, quad P_V=4delta^3 r^3 .
$
In particular
$
 U P_U/P_V=O(delta^(4/5)), quad V P_V/P_U=O(delta^(4/5)).
$
Indeed $P_U/P_V=delta^2 r^(-4)(1+delta r)$.
With the plane gradient in $x,y$ the bilinear square is
$
 grad P dot grad P
     &=4U P_U^2+4V P_V^2+4(U+V-4) P_U P_V \
     &=(-16+O(delta^(4/5))) P_U P_V .
$
This uses $grad U dot grad V=2(U+V-4)$ in the plane.
By harmonicity, taking the negative plane Laplacian gives
$
              k=-2delta grad P dot grad P +O(delta^70).
$
The derivatives of the singular potentials with their
coefficients cost $O(delta^97)$ again, since the first two
derivatives of $U,V$ in $x,y$ are bounded. The regular $A$
term uses Cauchy's estimate.

In particular
$
   abs(h) &asymp delta^7 abs(r)^6, quad
   abs(k) asymp delta^9 abs(r)^2, \
              & min(abs(h),abs(k))>=delta^11 .               quad (7)
$
The comparison constants are uniform on (5).
The two transverse second derivatives therefore suffice
for a quantitative inverse even where the tangent has
large slope in the $(U,V)$ plane.

The harmonicity used here is local. To pass to an actual
finite sum of Coulomb potentials we will match only a
fixed Taylor polynomial.

#pagebreak()
= Real charges at exterior sites

Take a small open real box $O$ about $(2,0,0)$. For $b in O$
let $f_b (X)$ be the inverse radical for site $b$ with the
square root near $sqrt(3)$ at $X_*$. Choose the box so that
on one fixed complex neighborhood of $X_*$ all these radicals
are bounded and bounded away from zero, with arguments of
absolute value less than $pi/8$.

Fix $m=10 M$. Use the space of complex harmonic Taylor
polynomials at $X_*$ through degree $m$, viewed as a *real*
vector space of dimension $d$. The jets of $f_b$ for
$b in O$ span this space over the reals.

Indeed a real functional is the real part of a complex linear
one. The latter can be written
$
             f mapsto sum_(l=0)^m H_l (partial) f(X_*)
$
with $H_l$ homogeneous harmonic of degree $l$. For each
degree the pairing by differentiation is nondegenerate
on the harmonic subspace. Pairing a nonzero polynomial
with its coefficient conjugate gives a positive number.

With $Y=X_*-b$, $Q=Y dot Y$, evaluation on $f_b$ gives
$
   frac(N(b),Q^(m+1/2)), quad
   N(b)=sum_(l=0)^m (-1)^l (2l-1)!! H_l (Y) Q^(m-l) .         quad (8)
$
Use $(-1)!! = 1$. The double factorial comes from the term
of the derivative tensor with all $l$ factors of $Y$.
All terms with a paired index vanish on contraction since
$H_l$ is harmonic. This also follows by differentiating the
radial power successively. The surviving coefficient picks
up a factor $-(2j+1)$ after $j$ such derivatives.

#pagebreak()
= Independence and the site margins

If (8) has zero real part throughout $O$, square the equality
with its negative conjugate on that box. Denoting polynomial
coefficient conjugation by a bar gives the identity
$
       N^2 overline(Q)^(2m+1)=overline(N)^2 Q^(2m+1).
$
The polynomial $Q$ in the three site variables is irreducible
over $CC$ since its quadratic part has rank three. Its
conjugate is a distinct irreducible because $X_*$ is nonreal.
Orders at $Q$ have opposite parity for the two sides unless
$N=0$. In the variables $Y$ the terms of $N$ have distinct
degrees $2m-l$. Thus all $H_l=0$. This proves the span claim.

Choose $d+1$ fixed rational exterior sites in $O$ with
every $d$ jets a real basis. Each required determinant is
nonzero on a dense open subset by the span and real analyticity.
Require also independence of each four columns in the theorem
for this finite list together with the two specified sites and
the column at infinity. These are dense open conditions as
well. The three specified columns are independent and the
column from a variable site spans the whole five-space as
the site varies over $O$. Impose the conditions simultaneously
before choosing rational points.

Add $n-d-3$ further sites from a rational grid in the same
box, with common denominator $O(n^4)$ for all the $p_j$.
Indeed for any triple already present, including the option
of infinity, at least one four-row minor with a new column
is a nonzero polynomial of degree at most two in the new site.
On a product of three lists each of length $l$ at most $2l^2$
points are zeros, by the univariate root bound and induction
on the variables. A grid of side count $l=n^4$ in a fixed
rational subbox suffices for all the triples at each insertion.

#pagebreak()
= Giving the sites their charges

Each nonzero minor just required is at least $c n^(-32)$
in modulus, by clearing up to eight powers of the common
denominator. The column norms are bounded, so the least
singular value of the four columns is at least $n^(-40)$
for large $n$. We took $O$ small enough to keep all sites
in the stated ball after division by four.

On the first $d+1$ exterior sites choose a nonzero real
kernel vector for the jets, normalized to have maximum
modulus one. All its entries are nonzero by independence
of every $d$ jets. Use it as the initial list of exterior
charges and take charge $n^(-2)$ at every added site.
The sum of the added jets is $O(1/n)$.

Adjust the first $d$ exterior entries to match exactly the
$m$-jet of
$
                    E[A+delta P^2+delta^M U^2].
$
The adjustment is $O(delta+1/n)$ by the fixed real basis
and the bounds for the extension. This proves the strength
bounds in the theorem. Together with the two prescribed
charges, the initial potential is
$
                L_0+delta^M E[U^2]+R_0 ,
$
where $R_0$ is regular, uniformly bounded on a fixed
neighborhood of $X_*$ and has zero Taylor coefficients
through order $m$. On $norm(X-X_*)<=C delta^(4/5)$,
its derivatives through order three are $O(delta^(5M))$.
Indeed the Taylor remainder for each such derivative
starts at degree at least $m-2$. Cauchy's estimates give
the bound for any fixed $C$. It holds also in the contact
coordinates by the analytic inverse on page four.

All choices of sites and charges precede the random choice
in (1). No strength depends on the selected direction.

#pagebreak()
= An event for the direction

Let $C_0=sum_(j>=3) q_j c_j f_(b_j)$ be the exterior
variation, and write
$
      C_1=C_0+delta^100 (c_1 U^(-1/2)+c_2 V^(-1/2)).
$
Use $a=partial_U C_0$ and $b=partial_V C_0$ at $(U,V,z)=0$.
For some fixed $gamma>0$ the event
$
             abs(a-gamma)+abs(b+gamma)<=gamma/100           quad (9)
$
has probability bounded below independently of $n$.

In fact the first $d$ exterior jets give arbitrary derivatives
of order one, in particular those of $gamma(U-V)$, since
$U-V=4x$. The charges there are bounded away from zero.
By taking $gamma$ small, we can use multipliers of modulus
at most $1/4$ to give these values, setting the last of the
$d+1$ multipliers to zero. Fixed small disks about all
$d+1$ choices then suffice since the added sites contribute
only $O(1/n)$ to these derivatives for every choice of the
remaining multipliers. The disk centers may depend on $n$,
but the radii and their positive product probability have
lower bounds depending only on $M$.

From now on impose (9). In (5) write
$
       W=delta^2/r^4, quad V'_0=frac(d V_0,d U)=-W(1+delta r).
$
Use the open subset of (5) satisfying at least one of
$
     abs(r)<sqrt(delta)/2, quad abs(r)>2 sqrt(delta), quad
                    abs(arg r)<pi/12 .                        quad (10)
$
Here the angle condition describes a sector about the
positive real axis.

#pagebreak()
= The transverse equations

Uniformly on (10), for $j=1,3$,
$
                   abs(a-j b W) asymp 1+abs(W).
$
Indeed outside the central range one has $abs(W)>16$ or
$abs(W)<1/16$, and in the sector $abs(arg W)<pi/3$.
As $C_0$ has bounded derivatives on a fixed neighborhood,
on the model curve
$
     D_0 &:= (partial_U+V'_0 partial_V) C_1 \
        &= a-b W+O(delta^(4/5)(1+abs(W))) .                  quad (11)
$
The singular terms with their coefficients contribute at
most $C delta^98(1+abs(W))$ by (5).

Fix $r$ and set $U=r^2$, $V=V_0+v$. For $Y=(v,z,lambda)$
let $F(Y)$ be the three derivatives
$
         partial_V, quad partial_z, quad partial_U+V'_0 partial_V
$
of $L_0+delta^M E[U^2]+R_0+lambda C_1$ in contact
coordinates. The last derivative uses the displayed
coefficient at $r$. The chosen second radical continues
from $s_0$ by the square root near one of $1+v/V_0$.
All these definitions are holomorphic for $norm(Y)<=delta^3$
with room to spare.

The linearization in $Y$ with the two small regular terms
$delta^M E[U^2]$ and $R_0$ omitted is
$
        T=mat(h,0,partial_V C_1; 0,k,partial_z C_1; 0,0,D_0)
                                    quad "at" Y=0.
$
The third row has its two zeros because the Hessian
annihilates the tangent to the critical curve of $L_0$.
The upper right entries are bounded. Thus
$norm(T^(-1))<=delta^(-12)$ by (7) and (11).

#pagebreak()
= Solving on the full region

We have the uniform estimates
$
  F(0) &= (0,0,2delta^M r^2)^top + O(delta^(4M)), \
  norm(D F(0)-T)&<=delta^(M-1), quad
     sup_(norm(Y)<=delta^3) norm(D^2 F(Y))<=delta^(-2).
$
Indeed $E[U^2]$ equals $U^2$ on $z=0$ in the contact
coordinates and is even in $z$. The regular terms use
page ten and the fixed extension bounds. All derivatives
of the weighted inverse radicals through order three are
bounded on this ball by (5), since $abs(V)>=c delta^(6/5)$
there. The row coefficient $V'_0$ costs at most
$C delta^(-2/5)$.

On $norm(Y)<=delta^(M-15)$ the map $Y mapsto Y-T^(-1) F(Y)$
has derivative norm at most $delta^(M-30)$ for large $n$.
Its value at zero has norm at most $delta^(M-13)$.
Thus it is a contraction of this ball into itself and has
a unique fixed point there. The derivative $D F$ at that
point is invertible. Iteration starting at zero gives one
holomorphic solution on (10), also around the full circles
of both annuli. The second radical satisfies
$
               s=s_0+O(delta^(M-16))
$
by the bound for $v$ and the lower bound on $abs(s_0)$.

The difference of the solution from the first iterate is
at most $delta^(2M-45)$. The triangular matrix therefore
gives
$
             lambda=-frac(2delta^M r^2,D_0)+O(delta^(2M-46)).
$
The other bounds on $X$ and the exterior branches in the
theorem follow from the inverse coordinate formula and
the choice of $O$.

#pagebreak()
= Nonzero speed and simple spatial zeros

Set
$
                lambda_0=-frac(2delta^M r^2,a-b W).
$
On the larger domain (10),
$
   abs(lambda_0) asymp frac(delta^M abs(r)^2,1+abs(W)),
         quad lambda/lambda_0=1+O(delta^(4/5)).
$
Indeed the size in the first estimate lies between
$c delta^(M+8/5)$ and $C delta^(M+4/5)$, so (11) and the
error on page thirteen give the second. These estimates
give the size bounds in (3).

Every point in (2) has a disk of radius $c abs(r)$ in
(10), with absolute $c>0$, using also the larger radial
range (5). Cauchy's estimate on these disks now gives
$
   frac(r lambda',lambda)
      = frac(r lambda'_0,lambda_0)+O(delta^(4/5))
      = 2 frac(a-3 b W,a-b W)+O(delta^(4/5)).
$
The upper and lower bounds for this expression follow
from page twelve.

Finally the spatial variables in this chart are
$(r,v,z)$ with invertible change of coordinates. The
matrix in $(v,z,lambda)$ for the three equations is
invertible at the solution by page thirteen. Thus their
joint kernel in $(r,v,z,lambda)$ has dimension one
and is generated by the tangent of the solution graph.
Its component in $lambda$ is nonzero. Consequently the
derivative in the three spatial variables alone is
invertible. The coordinate changes and the invertible
choice of rows preserve this assertion for (1) at a zero.

To check the winding assertion use the nonvanishing homotopy
from $lambda$ to $lambda_0$ by the relative error estimate.
On circles of the inner annulus $abs(W)>=256$, so in the
denominator $-b W$ dominates and has winding number minus four.
On the outer one $abs(W)<=1/256$, so the constant $a$ dominates.
The numerator has winding number two in both cases.

This finishes the proof of the theorem.

#pagebreak()
= What the annuli test

The exchange in (4) occurs within the set where *both*
squared distances are exponentially small and all the
other radicals lie in their prescribed angular windows.
The exterior signs therefore stay fixed throughout the
example. Perturbing along a random strength line need
not remove this behavior. Even relative to the two
very small initial strengths, the applicable parameter
range may be extremely close to zero.

For instance one cannot deduce a fixed fractional gain
in the sum of the two depths from an increase of $D/3$
in one of them along a simple solution arc with these
exterior signs. The positive interval gives that increase
with change $o(1)$ in the sum. Nor can the sum serve as
a strictly increasing measure of progress with a uniform
gain per full exchange of their order.

The construction also shows the limit of an argument
based on the relation $r s=delta$ alone. On the exact
relation simultaneous negation preserves the curve and
its two squared coordinates. In our model, $P=0$ still
comes from a graph very close to that relation on the
annuli. The formula $R=B/(2delta^3)$ recovers $r$ itself
on the model curve. Even on the solution of (1) it gives
$R=r+O(delta^(M-18))$ by the bound on $v$. A small
displacement has changed which signs can be distinguished
by functions of $U,V$.

The points are nonreal and their connections to other
parts of the solution curves are unspecified. In particular
we do not prove that the annuli can be reached from a
physical start with substantial harmonic measure. We
obtain no lower bound for the number of real equilibria,
and the estimates do not exclude a different choice of
perturbation or a count using more global information.
