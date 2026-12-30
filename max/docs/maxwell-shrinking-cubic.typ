#set document(title: "A uniform cubic bound as the twisted cubic flattens")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let ext = link("maxwell-cubic-exterior.typ")[the exterior argument]
#let mer = link("maxwell-meridian-pencil.typ")[the meridian formula]
#let growth = link("maxwell-line-growth.typ")[the line count]
#let np = link("https://isa-afp.org/entries/Formal_Puiseux_Series.html")[Newton–Puiseux theorem]
#let len = math.op("len")
#let ord = math.op("ord")
#let cc = math.bb("C")
#let ii = math.upright("i")

= A cubic count as a spatial array flattens

Let $p(t)=(t,t^2,t^3)$, $n>=1$, and take distinct real numbers
$
                -1<=w_1<dots<w_n<=1 .
$
For $abs(tau)<=K$ and $delta>0$, place nonzero real strengths
$q_i$ at $p(tau+delta w_i)$. Let $d$ be the number of sign changes
in the ordered list of strengths.

*Theorem.* For sufficiently small $delta$ the total number of
distinct real equilibria off the sites is at most
$
               13 thin 000 n (d+1)^2 <= 13 thin 000 n^3 .
$
The threshold can be chosen in terms of $n,K$ and a positive
lower bound on the gaps $w_(i+1)-w_i$. In particular the
threshold is uniform over *all strengths*, even when they vary
with $delta$ and have unbounded ratios. No equilibrium is
required to be regular.

The field whose zeros we count is
$
      sum_i q_i frac(x-p(tau+delta w_i),norm(x-p(tau+delta w_i))^3).
$
For $n>=4$ each configuration has full affine span. The limiting
line picture can have entire equilibrium circles. A bound on
meridian points therefore does not by itself give this theorem.

The dependence of the threshold on the normalized parameters
matters. We give no useful estimate on how small an arc suffices,
and the assertion does not supply a bound for the long integer grid.
The constant in the count is chosen for simplicity.

#pagebreak()
= Strategy

Argue along a sequence with $delta ->0$. We may fix $d$, normalize
$sum_i abs(q_i)=1$ and pass to limits of the center, the strengths
and the parameters $w_i$. The limiting parameters are distinct.
Call the $m>=1$ labels with nonzero limiting strength active.

There are three places where a uniform estimate is needed.

+ *Beyond the arc scale.* A complex boundary in inverted
  coordinates confines the real exterior and reduces it to a
  Taylor polynomial of degree controlled by $d$.
+ *At an ordinary point on the arc scale.* We use four complex
  coordinates for a quadratic distance profile, a cubic correction
  and its companion. The last two coordinates shrink to zero on
  the physical sheet. Keeping them as variables retains the
  equation controlling rotation about the limiting line.
+ *At a site losing its charge.* A single unbounded scalar can
  enter the equations. Eliminating it produces a second local
  system at a double distance root. We count its intersections
  even if this site is also an equilibrium of the active array.

The key estimate in the last two steps is for moments of a
varying cubic. Along a formal branch, differentiating the first
few moments generates higher ones, losing at most the order of the
cubic coefficient per step. It suffices to reach degree $d$ in
order to contradict the signs.

All bounds in the proof are local upper bounds for *distinct*
nearby roots. At a singular limit we use the length of the
limiting equations. The proof does not assume that length is
preserved by an overdetermined perturbation.

#pagebreak()
= Controlling escape

Translate the center to zero. With $v(t)=(t,t^2,t^3)$ put
$
 P(t)=p(tau+t)-p(tau)=L v(t), quad G=L^top L .
$
The triangular $L$ and its inverse are uniformly bounded.
The limiting active list has at most $d$ sign changes, since
deleting entries cannot increase the variation. Thus its
moments through degree $d$ cannot all vanish. Test the weights
against a polynomial with a root in each gap where the sign
changes and no other roots. Consequently along this sequence
$
     mu_j=sum_i q_i w_i^j, quad max_(j<=d) abs(mu_j)>=c>0 .
$

There is a finite $C$ along the sequence for which the number
of equilibria with $norm(x)>= C delta$ is at most $(2d+1)^3$.
Here is the precise specialization of #ext. Its boundary lemma
uses $n$ large and $delta>=n^(-A)$ to handle weak labels and
coefficient errors. Neither is needed here. Use every label
as core, with the actual strengths fixed during the interpolation.

Indeed in $Y=x/(x dot x)$, $R=Y dot Y$ use
$
 h(t)=1-2Y dot P(t)+R P(t) dot P(t), quad
 D(Y)=max_(1<=j<=6) abs([t^j]h)^(1/j) .
$
Form the four sums of $q_i t^l h(t)^(-3/2)$ at $t=delta w_i$
for $l=0,1,2,3$, and interpolate to their Taylor truncations
through degree $d$ in $t$. The complex powers are taken near
one. Denote these interpolated sums by $N_l$, writing
$N'=(N_1,N_2,N_3)$. The equations at $Y!=0$ are
$
              N' " parallel to " L^(-1)Y, quad N_0=Y dot L N'.
$

#pagebreak()
= The exterior degree

For clarity, the no-weak-label boundary argument gives radii
$D_* in [1/(C' delta),1/(100 delta)]$ with $C'$ fixed along
the sequence, after passage to a subsequence. If such a
constant failed, take $C' -> infinity$ sufficiently slowly.
Choose $D_*=sigma/delta$ with $sigma ->0$ sufficiently slowly
that $D_* -> infinity$, $sigma>=1/C'$, and
$
      mu_j sigma^(j-k) ->0 quad (j<k),
$
where $k<=d$ is the first moment with nonzero limit. The
coefficient argument on pages five to seven of #ext applies
with $abs(mu_j)<=1$, dividing by $mu_k sigma^k$. There is no
error in the full sums. At a putative boundary solution the
limit of $h(z/D_*)$ has degree $e$ between one and three.
For nonzero limiting normalized $Y$ the last linear test on
pages ten and eleven there, with no annihilating factors, forces
$e$ consecutive coefficients through $k$ of the inverse power
to vanish. For zero limiting normalized $Y$, use the case of
no deep labels on page twelve. Both are contradictions.

The region $D(Y)<=D_*$ is compact for each array. Include the
parallel direction at $Y=0$ as on pages four and thirteen of
#ext. The projection to the $Y$ coordinates of the compact analytic
zero set inside is finite by the maximum principle, so the zeros at $Y!=0$ are isolated. A small constant
perturbation of $N_0$ for each fixed array removes $Y=0$
throughout the interpolation, since the original total strength
is constant along it. The zero-free boundary persists and
local complex degree bounds the original count by that at the
polynomial end. Three rows of degree at most $2d+1$ suffice
there as on page fourteen of #ext. Bézout gives the stated
bound. Finally $D(Y)<=C_K max(1,1/norm(x))$ on the physical
sheet, so this includes the claimed exterior for suitable $C$.

#pagebreak()
= A chart retaining the angular equation

It remains to count zeros with $norm(x)<=C delta$. Write
$xi=L^top x$ and let $G_(i j)$ denote the entries of $G$,
with coordinates numbered from one. Set
$
 A=G_(11)-2xi_2, quad
 u=frac(-2xi_1,delta A), quad v=frac(x dot x,delta^2 A),
$
$
 k=delta^2/A, quad l=frac(G_(11) k-delta^2,delta), quad
 b=frac(-2 delta xi_3,A) .
$
Here $v$ is a scalar, replacing the vector notation on page three.
On the real ball $A$ stays positive, $u,v$ are bounded and
$l,b=O(delta^2)$. The four variables determine $x$ injectively.
Use them as complex coordinates and write
$
 k=frac(delta^2+delta l,G_(11)), quad
 Y=(-delta^2 u,l,-b), quad xi=frac(delta,2 k)Y .
$
We have changed coordinates from the exterior calculation.
With $H=G^(-1)$ the first equation is
$
        Y^top H Y=4 delta^2 k v . quad (1)
$
The distance polynomial in the scaled parameter is exactly
$
 h(w) &= frac((x-P(delta w)) dot (x-P(delta w)),delta^2 A) \
      &= v+u w+w^2+z w^3 +
         k ((2G_(13)+G_(22)) w^4+2 delta G_(23) w^5
                                  +delta^2 G_(33) w^6), \
 z &= b + frac(2 G_(12),G_(11))(delta+l).
$
Every term in the expanded formula is analytic through $delta=0$.
The limiting shape with $l=b=0$ is a quadratic, possibly with
a double real root.

#pagebreak()
= Equations without small denominators

At physical solutions put
$
   M_j=sum_i q_i w_i^j h(w_i)^(-3/2), quad
   N=(M_1, delta M_2, delta^2 M_3).
$
In a local analytic chart take the positive branches at real
positive arguments. The field equation says
$
      x M_0=delta L N, quad 2 k G N=M_0 Y .
$
In particular $A M_0=G_(11) M_0-2delta (G N)_2$.
We use the following consequences, viewed as polynomials in
the four moments. Define $U=G_(11) M_0-2 delta (G N)_2$ and
$t=(H Y)_3$. Three linear rows are
$
 B_delta &= (G N)_1 + u U /2 , \
 J_delta &= t M_2 - delta (H Y)_2 M_3 , \
 K_delta &= t M_0 - 2 k delta^2 M_3 .
$
They vanish by the first, the last two, and the last coordinate
respectively of the displayed vector identities after multiplying
by the appropriate matrix. More explicitly,
$M_0 H Y=2 k N$ and $H Y$ and $N$ are parallel. Also the
quadratic row
$
      W_delta = v U M_0-N^top G N
$
vanishes by taking the bilinear square of $x M_0=delta L N$.

All these equations are used only as necessary conditions.
They have analytic coefficients through the limit. We shall
substitute a four-vector for the moments even in neighborhoods
where one of the original radicals becomes singular.

#pagebreak()
= The limit and its two planes

At $delta=0$ equation (1) reduces to
$
      (0,l,-b)^top H (0,l,-b)=0 . quad (2)
$
It splits into two distinct conjugate complex planes in the chart,
given by $b=beta l$ for two nonreal slopes $beta$. Indeed the
quadratic in $l,b$ is positive definite over the reals.
On either plane both
$
       z=b+2(G_(12)/G_(11)) l, quad t=(H (0,l,-b))_3
$
are nonzero constant multiples of $l$, since each is a nonzero
real linear form. Use $z$ as the third coordinate on that plane
besides $u,v$.

The limiting rows on each plane, after harmless constant factors
and addition of multiples of earlier rows, are
$
 B=M_1+u M_0/2, quad
 z M_0, quad z M_2, quad Delta M_0^2,
 quad Delta=4v-u^2. quad (3)
$
In fact $W_0/G_(11)=v M_0^2-M_1^2$ and $B_0/G_(11)=B$.
The limiting moments use the active labels and
$
                       h(w)=v+u w+w^2+z w^3 .
$
These are analytic near each limiting physical point away
from active labels. Active poles cannot be limits of the
scaled solutions. Indeed in coordinates $x/delta$ all sites
tend to distinct points on a line, and the term at an active
site diverges there while all the others stay bounded.

The coordinates $l,b$ of every bounded scaled physical limit
are zero. We count nearby solutions by local equations at these
points. The two planes must both be included, even at their
intersection.

#pagebreak()
= Counting nearby zeros by limiting equations

We recall the local algebra used below. Work with formal complex
power series at a point. The length of an ideal is the dimension
over $cc$ of the quotient, taken to be zero for the unit ideal.

*Perturbation principle.* Suppose a finite list of holomorphic
functions converges on a fixed complex neighborhood, uniformly on
compact subsets. If the limiting functions generate an ideal of
finite length $N$, then all sufficiently late lists have at most
$N$ distinct common zeros in a fixed smaller neighborhood.

Here is a proof that also works for an overdetermined list.
Take $k$ such that every monomial of degree $k$ is in the
limiting ideal. Such $k$ exists since the maximal ideal of a
finite local algebra is nilpotent. Use the power series norm
given by the sum of absolute coefficients weighted by $r^j$
in total degree $j$, with $r$ small. Express each degree $k$
monomial as a polynomial combination of the limiting functions
up to errors of order $k+1$ by truncating formal representations.
The error norms are less than $r^k/4$ for small $r$ and less than
$r^k/2$ for all late lists, by Cauchy estimates.

Apply these relations to one degree $k$ factor of each monomial
of degree at least $k$. Iterating gives a reduction of every
series of finite norm to a polynomial of degree below $k$,
modulo the corresponding functions. The remainders to reduce
decrease by at least a factor two in norm. The coefficients in
the combinations converge by the same geometric bound with a
fixed factor for the finitely many polynomial multipliers.
Thus the reduction is a continuous linear map depending
continuously on the list. It fixes low polynomials.
We must still see that enough independent relations among
the low monomials persist. This is a finite-dimensional rank
argument.

#pagebreak()
= A finite set of relations

We justify this assertion without assuming convergence of
any formal multiplier. Let $P$ be a low polynomial
in the limiting formal ideal. Truncate the formal multipliers
through degree $k-1$ to get an analytic ideal element
$P+O(norm(x)^k)$. At the limit the reduction construction on
page eight never lowers the order of a term of degree at least
$k$, since every substituted error has order at least $k+1$.
Its reduction therefore returns exactly $P$. Take these analytic
combinations for a basis of the low relations. Their reductions
remain independent for late lists, using the same polynomial
multipliers on each new list.

Thus evaluations of polynomials on any finite set of common zeros
in the smaller polydisk have rank at most $N$. Distinct points
give independent evaluations by polynomial interpolation. This
proves the principle.

== Two useful length rules

- If one of the equations factors, the length is at most the
  sum obtained by adjoining each factor separately in place of
  the product. Indeed in any quotient ring $R$ the kernel of
  $R/(f g) -> R/(f)$ is a quotient of $R/(g)$. We apply this to
  (2), using the actual restrictions of the other equations to
  each plane.
- For a pair of series in two variables with relatively prime
  lowest homogeneous terms of degrees $p,q>0$, the length is
  $p q$. The initial ideal is generated by those two terms.
  In a representation with cancellation in the lowest degree,
  the leading multipliers form a multiple of the elementary
  syzygy by coprimality. Subtracting the corresponding syzygy
  of the series raises that degree until there is no cancellation.
  The homogeneous quotient has Hilbert series
  $(1-t^p)(1-t^q)/(1-t)^2$ by the same syzygy, giving the claim.

#pagebreak()
= A slice and a formal parameter

In three local variables $u,v,z$, suppose two equations $F,G$
give length $N$ on $z=0$. Here $u,v$ may be centered at nonzero
base values. We use the following rule. If on every formal branch
of $F=G=0$ over the parameter $z$, a third equation $P$ has order
at most $D$ in $z$, then
$
                       len(F,G,P)<=D N . quad (4)
$
Order in $z$ allows fractions. For example on $z=s^e$ it is the
ordinary order in $s$ divided by $e$.

To verify the rule, use the quotient $R$ by $F,G$ of the formal
power series ring. It is free of rank $N$ over $cc⟦z⟧$.
Indeed, $z$ is a nonzero divisor there. To see this, reduce a
relation $z A=B F+C G$ modulo $z$. The two sliced series are
coprime since their quotient has finite length. Use unique
factorization in the two-variable power series ring and subtract
a multiple of the elementary syzygy to make both multipliers
divisible by $z$. Now cancel $z$. Lifting a basis of the slice
one power of $z$ at a time gives generators by formal completeness,
and the same nonzero divisor argument gives independence.

Over the field of Laurent series in $z$, take the determinant of
multiplication by $P$ in this algebra. By the #np it splits into
a product of $N$ values on branches, including repetitions.
Indeed over the Puiseux field all the commuting multiplication
matrices are simultaneously upper triangular. Their diagonal
characters send the centered coordinates to series of positive
order or zero, since the matrices are integral and the coordinates
nilpotent modulo $z$. Evaluation therefore agrees with formal
substitution. The determinant is nonzero and its order is at most
$D N$. This order equals the length of the cokernel by diagonal
reduction over the discrete valuation ring, proving (4).

#pagebreak()
= A moving root of a polynomial

The following computation is the order estimate needed in (4).
Fix finitely many distinct real nodes $w_i$, and use the notation
$
      L(f)=sum_i lambda_i f(w_i), quad M_j=L(w^j)
$
with weights varying along a formal branch $z=s^e$, $e>=1$.
The initial weights are real and nonzero with $h$ sign changes.
Suppose
$
   lambda'_i = -frac(3,2) lambda_i frac(P'(w_i),P(w_i)),
$
where a prime means differentiation in $s$. Here $P(w)$ has
degree $a+1$ with $a=1$ or $2$, its leading coefficient is
$z=s^e$, and at $s=0$ its degree is $a$ with nonzero values at
all nodes. All coefficients are power series in $s$.

*Order lemma.*
$
       min_(0<=j<=a) ord_s M_j <= max(0,h-a) e . quad (5)
$
When $h<=a$ this follows by testing against a polynomial of
degree $h$ with roots between nodes at the sign changes.
In general $P$ factors formally as
$
            P(w)=(1-r w) Q(w), quad deg Q=a, quad ord_s r=e .
$
Indeed the reciprocal polynomial has a simple root zero at
$s=0$, giving $r$ by the implicit function theorem.
This argument permits arbitrary repeated roots in $Q$.

Suppose (5) fails with $h>a$. Write $L_0=(h-a)e+1$.
For $j=1,...,h-a$ put
$
          f_(j)(w)=frac(w^(a+j),(1-r w)^j), quad N_j=L(f_j).
$
We prove $ord_s N_j>=L_0-j e$. At $s=0$ this would annihilate
the moments through order $h$, a contradiction.

#pagebreak()
= Differentiating the moments

For $j<=a$ we have
$
   M'_j = frac(3,2) ( r' L(frac(w^(j+1),1-r w))
                           -L(w^j Q'/Q) ).
$
Combine these identities using the coefficients of $Q$.
Since $deg Q'<=a$ and the first $a+1$ moments have order at
least $L_0$, we get
$
      ord_s (r' L(frac(w Q,1-r w))) >= L_0-1 .
$
Modulo polynomials of degree at most $a$, the rational function
inside is a unit multiple of $f_1$. This follows by expanding
$w^i/(1-r w)$ repeatedly as $w^i+r w^(i+1)/(1-r w)$.
The unit has constant term the initial leading coefficient
of $Q$. Since $ord_s r'=e-1$, this proves the first step.

Suppose the assertion holds through $j$. Then
$
        N'_j=(j+3/2) r' N_(j+1) - frac(3,2) L(f_j Q'/Q).
$
Reduce $f_j$ modulo $Q$, writing it as
$
        f_j=A+frac(Q B,(1-r w)^j), quad deg A<a, quad deg B<=j .
$
The reduction is over the power series ring because $1-r w$
is a unit modulo $Q$. The term $L(A Q'/Q)$ has order at least
$L_0-1$ by the differentiated moments, using the first step to
bound the terms involving $r'$. The other term has order at least
$L_0-j e$. Indeed all fractions of denominator $(1-r w)^j$ and
numerator degree at most $a+j$ are spanned over the power series
ring by $1,w,...,w^a, f_1,...,f_j$. At $s=0$ their numerators
give the monomial basis. The derivative equation now yields
$ord_s N_(j+1)>=L_0-(j+1)e$. This proves (5).

#pagebreak()
= The meridian slice

Take a limiting real position in arc coordinates $x/delta$
away from the active sites. Project onto the tangent and its
orthogonal plane, and divide the axial coordinate and transverse
distance by $sqrt(G_(11))$. Denote the resulting numbers by
$T,R$, with $R>=0$. The limiting $u,v$ are $-2T,T^2+R^2$.
For the active collinear array at the $w_i$, the two field
components are
$
       -B, quad R M_0, quad
       M_j=sum_i frac(q_i w_i^j,((T-w_i)^2+R^2)^(3/2)).
$
Thus the real solutions of $B=Delta M_0^2=0$ at $z=0$ are
precisely its meridian equilibria. Let $k$ denote the field order
at such a point, the least degree of a nonzero Taylor term.

We use #growth, equivalently #mer at derivative order one.
Counting the upper meridian once, the orders satisfy
$
     sum_"axis" k + 2 sum_(R>0) k <= m-1 . quad (6)
$
The axial field has the same order on restriction to the axis.
Every axial order is at most $d+1$. Indeed put
$t_i=1/(T-w_i)$. A zero of order $k$ annihilates the moments
through degree $k-1$ on these nodes with weights
$q_i "sgn"(t_i) t_i^2$, by the expansion of the inverse square.
The ordering cyclically exchanges the blocks on the two sides
of $T$ and the sign is reversed on one block. There are at most
$d+1$ changes. Use the sign polynomial once more.
Between adjacent active sites of equal sign there is at least
one axial zero by the opposite infinities. Thus $2 sum_(R>0) k<=d$
by (6).

#pagebreak()
= Multiplicities of the slice

At each such base point put
$
    N = len_(u,v)(B,Delta M_0^2) quad "at " z=0 .
$
We claim
$
       N=k^2 quad (R=0), quad N=2k^2 quad (R>0). quad (7)
$
First the two meridian field entries have local length $k^2$
in $(T,R)$. They are the gradient of an axisymmetric harmonic
potential, so the degree $k+1$ leading nonconstant potential
term is harmonic. Off the axis it is planar harmonic by the
meridian equation, hence the sum of nonzero conjugate multiples
of $(Z+ii Y)^(k+1)$ and $(Z-ii Y)^(k+1)$ in centered coordinates
$Z,Y$. Its two derivatives are coprime over the complex numbers.

On the axis write this homogeneous potential as $P(Z,Y)$ with
$Y$ radial. It obeys $P_(Z Z)+P_(Y Y)+P_Y/Y=0$ and is even
in $Y$. The coefficient of $Z^(k+1)$ is nonzero by the coefficient
recursion. There can be no common nonzero zero of its derivatives.
Indeed by Euler such a zero must lie on $P=0$, and $Y!=0$ by
the axial coefficient. Write $P=Y^j f(Z/Y)$ with $j=k+1$.
Then
$
          (1+t^2) f''-(2j-1)t f'+j^2 f=0 .
$
A repeated zero off $t=plus.minus ii$ is impossible by uniqueness.
At either exceptional point a zero of integer order $l>=1$ would
require $2(l-1)=2j-1$, also impossible. This proves the length
claim by the homogeneous rule on page nine.

Squaring the radial field component doubles the length, by
coprimality with the other component and the factor rule with
equality for a nonzero divisor. The map to $(u,v)$ is a local
coordinate change when $R>0$. At $R=0$ substitution of $R^2$
gives a free extension of rank two by even and odd splitting.
Since $Delta=4 R^2$, this proves (7).

#pagebreak()
= Ordinary limiting equations

Work first on one plane of (2). Denote the ideal generated by
(3) by $I$. If the base point is not a meridian equilibrium, $I$
is the unit ideal and we put $N=0$. Otherwise
$
                 len I <= max(1,d-1) N . quad (8)
$
Indeed take the two equations $B,Delta M_0^2$. The slice $z=0$
has length $N$. Along any formal branch of these two equations,
$M_1=-u M_0/2$. Apply (5) to the cubic
$v+u w+w^2+z w^3$, with weights $q_i h(w_i)^(-3/2)$ and
$a=2$. The initial weights have at most $d$ changes. Hence
$
      min(ord_z M_0,ord_z M_2)<=max(0,d-2) .
$
Choose a constant $c$ such that on every branch
$M_2+c M_0$ has the lesser order. Only finitely many constants
are forbidden. Now use $z(M_2+c M_0)$ as the third equation
in (4), proving (8).

For use in both ordinary and exceptional charts, work in the
four-variable local ring *modulo* (2). Use the same name $I$
for the ideal
$
               (B, Delta M_0^2, t M_0, t M_2)
$
there. Here $t=(H (0,l,-b))_3$ as on page seven.
Its length is at most $2 max(1,d-1)N$ by the two plane
restrictions. At a base point away from every label, the actual
rows are analytic throughout a fixed neighborhood. All their
moments converge there to the active ones. Consequently this
length bounds the number of nearby roots by page eight.

The same argument does not apply directly at an inactive label.
Although its strength tends to zero, its inverse cube may diverge.

#pagebreak()
= Eliminating one inactive label

Let $a$ be the normalized parameter of a label with limiting
strength zero. We count roots approaching that label in the
scaled variables. The limiting point is
$u=-2a,v=a^2,b=l=0$. Along the sequence let $a'$ denote its
actual parameter and $q$ its strength. Form the four moments
$M$ omitting this label. These moments converge holomorphically
in a fixed neighborhood because all other limiting parameters
are distinct from $a$. Put
$
  e=(1,a',(a')^2,(a')^3), quad h_*=h(a').
$
The moments at an actual physical root are
$M+lambda e$ where $lambda^2 h_*^3=q^2$.

Clearing each linear row $F$ on page six therefore gives
$
            h_*^3 F(M)^2-q^2 F(e)^2=0 .
$
For the quadratic row $W=W_delta$ use its symmetric bilinear
form $W(V,U)$ to obtain
$
       (h_*^3 W(M)+q^2 W(e))^2-4 q^2 h_*^3 W(M,e)^2=0 .
$
They limit to $h(a)^3$ times the squared linear rows and
$h(a)^6$ times the squared quadratic row. Here $h$ now denotes
the limiting cubic, and $M$ the moments of only the active labels.

In particular in the quotient by (2) the ideal of limiting
equations contains
$
                            h(a)^6 I^5 .
$
Indeed use the three actual limiting linear rows and the
quadratic before the row operations on page seven. They are
four generators of $I$, and every product of five contains a
square. This part of the argument controls the ordinary system
off the vanishing factor. We still need relations there.

#pagebreak()
= The contact equations

In addition, for any two linear rows $F,G$ we have
$
       F(e)G(M)-G(e)F(M)=0 .
$
For the quadratic we have $W(F(e)M-F(M)e)=0$.
Indeed the vector in parentheses equals $F(e)(M+lambda e)$
at each root. These expressions also have analytic limits.

Write
$
          C=M_1-a M_0, quad D=M_2-a^2 M_0 .
$
The limiting linear rows after rescaling are $B,t M_0,t M_2$.
Crossing the second with the first gives $t C$ and crossing
the second with the third gives $t^2 D$. In the quadratic relation
use $F$ tending to $B$. The vector there is killed by $B$ and
its zeroth component is $-C$. Thus the limiting equation gives
$Delta C^2=0$ up to a nonzero factor. In the local ring modulo
(2), introduce the auxiliary ideal
$
           J=(h(a), Delta C^2,t^2 C,t^2 D) .
$
The limiting equations contain every generator here except
possibly the first. Combined with page sixteen they contain
$
                              J^6 I^5 . quad (9)
$
In particular we have not imposed $h(a)=0$ as a necessary
condition on a nearby physical root.

We next bound the length of $J$. It matters that the moving
polynomial has degree three even when the equation $h(a)=0$
is imposed. Removing this single factor will leave exactly
the quadratic version of the order lemma.

#pagebreak()
= Length at a vanishing pole

Let $k$ be the order of the active axial field at $a$, with
$k=0$ if it does not vanish there. We claim
$
                 len J <= 4(d+2)(k+1) . quad (10)
$
Work on one plane of (2) and restrict first to $z=0,h(a)=0$.
Then $v=-a u-a^2$. Write $U=u+2a$. We have $Delta=-U^2$ and
$
 C=sum_i frac(q_i (w_i-a),abs(w_i-a)^3)
                      (1+frac(U,w_i-a))^(-3/2),
$
summing over active labels. This function has order exactly $k$.
Indeed the active field at $a+X$ on the line has the same
expansion up to overall sign, replacing $U$ by $-X$ and the
exponent by $-2$. Both binomial series have nonzero coefficients
at every order. Thus
$
                  len(h(a),Delta C^2,z)=2+2k .
$

On a formal branch of the first two equations,
$h(w)=(w-a)P(w)$, with $P$ quadratic of leading coefficient $z$
and initially monic linear. Use (5) with degree parameter one
and the weights
$
            lambda_i=(w_i-a) q_i h(w_i)^(-3/2) .
$
Their logarithmic derivatives are $-frac(3P'(w_i),2P(w_i))$ and
there are at most $d+1$ initial sign changes. The first two
moments are $C,D-a C$, so the lesser of the orders of $C,D$
in $z$ is at most $d$. As before, $t^2(C+c D)$ has order at
most $d+2$ on every branch for a suitable constant $c$.
Apply (4) and sum over the two planes to obtain (10).

#pagebreak()
= Combining the equations

For an ideal $K$ of finite colength generated by four elements,
$
           len(K^h)<=binom(h+3,4) len K .
$
Indeed $K^j/K^(j+1)$ is generated over the quotient by $K$
by at most $binom(j+3,3)$ products. Similarly
$
 len(J^6 I^5) &<= len(J^6) + binom(9,3) len(I^5) \
              &<=126 len J + 5880 len I .
$
For the first inequality project to the quotient by $J^6$.
The kernel $J^6/(J^6 I^5)$ is generated by at most $binom(9,3)$
elements over the quotient by $I^5$. These estimates include
the case of a unit ideal.

In the four coordinates of page five, all possible limiting
positions of bounded scaled physical zeros form a finite list.
They give meridian equilibria of the active system or positions
of inactive sites, with $l=b=0$ in both cases. This follows by
passing to the limit of the scaled field away from the labels
and using (6). All angular positions on the same upper meridian
circle give just one entry.

Choose a small neighborhood of each entry using the perturbation
principle. At an ordinary entry the bound is $len I$. At a
position of an inactive site, even if also a meridian equilibrium,
use (9) and the above estimate once for the combined entry.
All counted roots in the ball are eventually in these neighborhoods
by compactness. For each fixed positive $delta$ the chart is
injective, so no count of fibers over perturbed chart points is
needed.

#pagebreak()
= Summation and scope

For the ordinary part of the estimate, including any meridian
equilibria at inactive labels, (6) and (7) imply
$
           sum N <= (d+1)(m-1) .
$
For the contact part we have
$
          sum_"inactive" (k+1)<=(m-1)+(n-m)=n-1 .
$
Use (8) on both planes and (10), bounding $d+2$ by $2(d+1)$.
The total count in the inner ball is at most
$
     11760 (d+1)^2(n-1)+1008(d+1)(n-1).
$
The exterior adds at most $(2d+1)^3<=8n(d+1)^2$. This proves
the stated bound along a subsequence of any proposed sequence
of counterexamples with $delta -> 0$. Thus the threshold is
uniform as claimed.

For a bounded number of sign changes the count is linear.
For arbitrary signs it is cubic. Both estimates allow poles
to lose all relative strength in the limit. The construction
handles a repeated quadratic distance root and repeated factors
of the formal two-equation system, even when some equilibria
have zero derivative.

Separation ensures that at most one label is singular in each
interior chart. It also simplifies the exterior argument, where
one can instead normalize the first moments as in #ext.
For two opposite strengths tending to the same normalized
parameter even the entire limiting field can be zero. We leave
the interior analysis of such multiple scales open.

This is a mathematical argument. The new uniform estimate and
the formal order calculations here have not been verified in Lean.
