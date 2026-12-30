#set document(title: "Alternating orientations on full Coulomb fibers")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.3pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let oriented = link("maxwell-oriented-contacts.typ")[oriented count]
#let degree = link("maxwell-trace-obstruction.typ")[complex degree theorem]
#let old = link("maxwell-contacts.typ")[inverted ellipse]
#let sig = math.op("sig")
#let sgn = math.op("sgn")
#let ii = math.upright("i")
#let Q = math.op("Q")

= Alternating orientations on full Coulomb fibers

The last page of the #oriented gives a collinear example
where a polynomial matrix of small size and degree cannot
predict orientation with large correlation. Here we obtain
the obstruction on a quadratic spatial cut with the full
complex count, all lifts simple and the sites in general
position.

Use the bilinear square $Q(y)=y dot y$. For distinct real
sites $P_i$ and nonzero real strengths $q'_i$ use the lifts
$
  r_i^2=Q(y-P_i)!=0, quad sum_i q'_i (y-P_i)/r_i^3=0 .
$
A physical point has $y$ real and all $r_i>0$. Write
$epsilon$ for the sign of the determinant of the derivative
of this field with respect to $y$ along the physical sheet.

*Theorem.* Given $m>=1$ and $n>12m+12$ we can choose such
$n$ sites with no three collinear, no four coplanar and no
right triangle, and strengths giving exactly
$
             2^(n-3) (n-1)(9(n-1)(n-2)+16)
$
complex lifts, all simple. There are two real quadratics
$g_2,g_3$ such that the physical points with
$g_(2)(y)=0$, $g_(3)(y)>0$ number exactly $m$. On this whole
class every Hermitian polynomial matrix $M(y,r)$ of size
$h$ and degree at most $d$ satisfies
$
            abs(sum epsilon sig M) <= h(8d+1).              quad (1)
$
The coefficients may depend on the sample. One may use
$abs(g_2)<delta$ for sufficiently small $delta>0$ instead.

In particular for $m$ proportional to $n$, positive absolute
average correlation $eta$ costs $h(d+1)/eta>=m/8$. This
concerns a class selected by a spatial cut. Other physical
points may occur, and maximality is not asserted.

#pagebreak()
= A pair of conics

Fix $a>b>0$ and $c=sqrt(a^2-b^2)$. Take real parameters
$t_i$ on the ellipse
$
 C(t)=frac(1-t^2,1+t^2), quad S(t)=frac(2t,1+t^2), quad
 p(t)=(a C(t),b S(t),0).
$
Put $p_i=p(t_i)$. We take distinct points with no four
concyclic and no right triangle. Such choices are generic
since the ellipse is contained in no circle or line.
Use the other conic
$
      X_(±)(s)=(c s/a,0,plus.minus b sqrt(s^2/a^2-1)), quad s>a .
$
The crucial distances are linear in $s$. Indeed
$
             norm(X_(±)(s)-p_i)=s-c C(t_i)
$
by expansion. Fix any $m$ distinct numbers
$a<s_1<dots<s_m$ and write
$
 L_(l)(s)=sum_i frac(q_i,(s-c C(t_i))^l), quad
 N_(l)(s)=sum_i frac(q_i S(t_i),(s-c C(t_i))^l).
$
First use strengths $q_i$ at the $p_i$. Impose at each
$s_j$ the equations
$
             L_1=L_2=L_3=N_3=0 .                             quad (2)
$
Thus the potential $sum_i q_i/norm(x-p_i)$ and the field
given by its negative gradient vanish at both $X_(±)(s_j)$.
Indeed with $e_1,e_2,e_3$ the coordinate vectors and
$V=X_(±)(s)-(a/c)s e_1$ we have
$
 X_(±)(s)-p_i=V+frac(a,c)(s-c C(t_i))e_1-b S(t_i)e_2 .
$
In particular the two conics let us retain the potential
condition without sacrificing the freedom to prescribe
the orientations.

#pagebreak()
= Choosing the strengths

For prescribed orientations impose temporarily also
$
        L_4=0, quad L_5=(-1)^j, quad N_4=1, quad N_5=0       quad (3)
$
at $s_j$. In the basis of columns $V,e_1,e_2$, the sum
$
       sum_i q_i frac((X_±-p_i)(X_±-p_i)^top,(s-c C(t_i))^5)
$
is obtained by congruence from a matrix of the form
$
               mat((-1)^j,0,0;0,0,-a b/c;0,-a b/c,star).
$
The basis is nonsingular because $s>a$. By (2) the field
derivative is $-3$ times this sum and has determinant of
sign $(-1)^j$.

The $8m$ rows in (2) and (3) are independent. As functions
of the site parameter they are rational, with common
denominator
$
     product_(j=1)^m ((s_j-c)+(s_j+c)t^2)^5
$
and numerator degrees at most $10m$. A combination
vanishing at the $n$ samples must be identically zero.
The even and odd parts separate terms with and without
$S(t)$. After dividing the odd part by $S(t)$, independence
in both parts follows by partial fractions in $C(t)$.
Thus (2) and (3) are simultaneously soluble over the reals.

Let $Lambda$ be the complex space of strengths satisfying
only (2). We will use generic real points in the nonempty
relatively open subset retaining the orientations and
simplicity at the chosen points. Every strength can be
kept nonzero, since the rows remain independent after
deleting any one site. More generally we may avoid any
finite union of proper complex algebraic subsets of
$Lambda$, as this is the complexification of its real form.

#pagebreak()
= Inversion and the spatial cut

We use an #old with a freely chosen real center $o$.
Take all three of its coordinates nonzero, and put
$
 H(t)=Q(p(t)-o), quad H_i=H(t_i), quad
 P_i=frac(p_i-o,H_i), quad q'_i=frac(q_i,sqrt(H_i)).
$
The new sites lie on a sphere, so no three are collinear.
A plane containing four would pull back to a line or
circle containing four original sites by substitution.
A generic center also avoids right triangles, since for
centers far away the rescaled triangles approach the
original ones up to a reflection and translation. We will
exclude finitely many more algebraic conditions on $o$.

Set $y=(x-o)/Q(x-o)$ for real $x!=o$. The new potential
at $y$ equals $norm(x-o)$ times the old one at $x$ by
the inversion distance formula. Thus at the chosen points
the field still vanishes and the derivative is obtained
by real congruence and multiplication by a positive scalar.
The terms differentiating the scalar or the change of
coordinates twice drop out by (2). This preserves
simplicity and orientation. Use the cut
$
                   g_(k)(y)=y_k+o_k Q(y), quad k=2,3 .
$
For nonzero real $y$ these are $Q(y) x_k$, so exactly
the chosen plus branch meets the cut among our $2m$
prescribed points.

The remaining task is to show that on generic strengths
in $Lambda$ we indeed have full simple fibers and no
additional points in this cut. The usual generic theorem
in the space of all strengths alone would not justify
this restriction. We check finite points and infinity
separately.

#pagebreak()
= A rational test for a rank drop

Use the following observation on the parameter sphere
$t in CC union {infinity}$. Let $A(t),D(t)$ be polynomials
of degree at most two in $C(t),S(t)$, with $A$ nonzero
as a function. Choose $rho_i^2=D(t_i)!=0$. If
$
                sum_i q_i A(t_i)/rho_i^3
$
vanishes on $Lambda$, then there is a rational function
$f$ in the span of the coefficient functions of (2)
such that
$
                A^2/D^3=f^2 .                                quad (4)
$
Indeed $A(t_i)/rho_i^3=f(t_i)$ by the annihilator of
the linear conditions. The numerator and denominator of
$A^2/D^3$ have degrees at most twelve after clearing.
Those of $f^2$ have degrees at most $12m$ by the same
calculation as on page three. Equality at $n>12m+12$
points proves the identity.

In particular $D$ must be a rational square, since
$D=(A/(D f))^2$. Also $f$ vanishes at both poles
$plus.minus ii$ of $C,S$, and its poles lie in the finite set
$
              cal(B)={t:C(t)=s_j/c " for some " j}.
$
Suppose $D$ is a nonzero constant multiple of
$
           Q(x-p(t))=Q(x)+b^2-2a x_1 C-2b x_2 S+c^2 C^2
$
for some complex $x$. Remove the constant multiple.
Any rational square root has only the two simple poles
$plus.minus ii$ and is therefore of the form
$
       d_0=alpha+beta C+gamma S, quad
       beta gamma=0, quad beta^2-gamma^2=c^2 .               quad (5)
$
Indeed $1,C,S$ span that space by partial fractions.
Comparing the coefficients of $C S$ and $C^2$ gives (5).

#pagebreak()
= The finite exceptional set

The function $d_0$ has two zeros counted with multiplicity
on the parameter sphere. At least one must belong to
$cal(B)$ if (4) holds. Otherwise $A$ would have to cancel
all six zeros of $d_0^3$, whereas $A$ has at most four
poles counted with multiplicity and hence at most four
zeros. By (5) there are finitely many choices of
$beta,gamma$. A zero in $cal(B)$ fixes $alpha$ once that
zero is chosen. Comparing the linear and constant terms
of $d_0^2$ and $Q(x-p(t))$ now determines $x_1,x_2,x_3^2$.

Call the resulting finite list of possible $x$ the set
$cal(E)$. It depends only on the conics and the prescribed
parameters. If *both* zeros of $d_0$ lie in $cal(B)$,
then
$
                     x=X_(±)(s_j) " for some " j .              quad (6)
$
Indeed a function of $S$ alone as in (5) would have
opposite values of $C$ at its two zeros, impossible since
$s_j/c>1$. In the remaining case $d_0=plus.minus(s_j-c C)$,
which gives (6) directly. Choose the inversion center on
page four also to satisfy
$
                       Q(x-o)!=0 quad (x in cal(E)).
$
This excludes only finitely many proper algebraic
conditions.

We will use the rank test also for functions $D$ affine
in $C,S$. If nonconstant, such a $D$ has a simple pole
at one or both of $plus.minus ii$, so cannot be a square.
If $D$ is a nonzero constant and $A$ affine in $C,S$,
(4) is impossible as well. In fact $A$ would vanish
at both of those points without poles anywhere else,
forcing the zero function.

#pagebreak()
= Finite lifts

For complex $y$ put $g=Q(y)$ and take
$
 D(t)=g H(t)-2(p(t)-o) dot y+1, quad
 U(t)=H(t)y-(p(t)-o).
$
The lift equations become
$
       rho_i^2=D(t_i)!=0, quad sum_i q_i U(t_i)/rho_i^3=0       quad (7)
$
by $rho_i=sqrt(H_i) r_i$. A dependence of the three force
rows on $Lambda$ would give (4) with $A=v dot U$ for
a nonzero complex vector $v$. This $A$ is not identically
zero, since the $P_i$ affinely span. For $g=0$ the function
$D$ is affine in $C,S$, nonconstant unless $y_1=y_2=0$
and hence $y=0$. In that case $A$ is affine too. Page
six excludes both cases of a dependence.

For $g!=0$ use $x=o+y/g$. We have $D=g Q(x-p(t))$.
Thus the force rows on $Lambda$ have rank three except
possibly at the finitely many positions from $cal(E)$.
For those positions it suffices to have positive rank,
since a single nontrivial condition then excludes the
lift at generic strengths.

If $x$ does not appear in (6), a zero of $d_0$ outside
$cal(B)$ exists by page six. At this zero some entry of
$U$ has order at most one. Indeed if $H=0$ the vector
is nonzero since $o_3!=0$. Otherwise the map
$(p(t)-o)/H(t)$ is immersed there, being inversion of
the immersed parametrization of the ellipse away from
its poles. This also holds at parameter infinity in
the coordinate $1/t$. So the corresponding entry cannot
cancel the pole of $1/d_0^3$ in (4), proving positive
rank in this case.

#pagebreak()
= Genericity on the constrained strengths

At (6) take $v$ so that $v dot U(t_i)!=0$ for all $i$,
possible since the positions differ from all sites.
If the three rows all vanish on $Lambda$, (4) forces
$
        f=plus.minus frac(A,g^(3/2)(s_j-c C)^3)
$
with a single choice of square root of $g$ and a single
overall sign. Comparing at the samples shows that only
the all-positive and all-negative distance choices are
possible in this case. These two lifts are indeed present
and simple by pages three and four and simultaneous
reversal of signs. All other exceptional positions and
signings may therefore be discarded for generic strengths.

Away from the finite exceptions the distance equations
in (7) are a smooth three-dimensional complex cover in
the local coordinates $y$. The incidence with strengths
in $Lambda$ is smooth of dimension $dim Lambda$ by
the three independent linear equations on the strengths.
At a regular value of projection to $Lambda$ every lift
there is simple. Indeed the kernel of the differential
of projection is the kernel of the spatial derivative
along the sheet, since the strengths are held fixed.
The critical values are contained in a proper algebraic
subset by Sard's theorem and constructibility of the
algebraic image. A dense constructible subset would
contain a nonempty Zariski open set.

Furthermore, restricting the base to $g_(2)(y)=0$ gives
an incidence of dimension at most $dim Lambda-1$ by
the same rank calculation, since the nonzero polynomial
cuts the base dimension to at most two. Its projected
image again lies in a proper algebraic subset. Thus for
our generic choices the only points on this surface are
the prescribed ones and their sign reversals. We have
already proved simplicity and the exact description of
the cut. To get the full count we check that no lifts
can be lost in taking limits of nearby strengths.

#pagebreak()
= Infinity

Let the strengths approach a generic point of $Lambda$
from the whole complex strength space. Use (7) and
suppose $R=norm(y)->infinity$ for the ordinary Hermitian
norm. If $abs(g)/R -> infinity$, divide the square roots
by a common square root of $g$ and pass to a subsequence.
The limiting force equation would require
$
                 sum_i plus.minus q_i/sqrt(H_i)=0
$
for some signs, using $U(t_i)=H_i y+O(1)$. This is a
proper condition for each choice. Indeed (4) with
$A=D=H$ would require a rational square, impossible
by (5) since $o_1 o_2!=0$.

Otherwise we may pass to a subsequence with
$
       y/R -> xi, quad Q(xi)=0, quad xi!=0, quad g/R -> w .
$
Write $s_i$ for limiting values of $rho_i/sqrt(R)$, so
$
   s_i^2=D(t_i), quad D(t)=w H(t)-2(p(t)-o) dot xi .
$
At most two of these values vanish. Three would make
$xi$ perpendicular to two independent real site
differences $P_i-P_j$, impossible for a nonzero null
vector.

In fact none vanish. Otherwise the current weights
$lambda_i=q_i H_i/(rho_i/sqrt(R))^3$ have unbounded
maximum modulus. Divide by this maximum and take limits
$mu_i$, supported at the vanishing labels. By (7),
$
        sum_i mu_i=0, quad sum_i mu_i P_i in CC xi .
$
Indeed the current normalized weights satisfy the force
equation with columns $y-P_i$. Their sum times $y$ stays
bounded. These two relations contradict a nonzero list
supported on at most two labels, since a nonzero real
site difference cannot lie in $CC xi$.

#pagebreak()
= Completing the full-fiber argument

We are left with
$
 lambda_i=q_i H_i/s_i^3, quad sum_i lambda_i=0,
                       quad sum_i lambda_i P_i in CC xi .
$
These are three scalar linear conditions on $Lambda$.
They are independent. Any nontrivial dependence would
give (4) with
$
 A(t)=u H(t)+v dot (p(t)-o), quad v dot xi=0 .
$
Affine spanning ensures $A$ is not the zero function.
If $w=0$, $D$ is nonconstant affine in $C,S$, since
$xi$ is null and nonzero. Otherwise
$
               D=w Q(x-p(t)), quad x=o+xi/w.
$
Equation (4) would put $x$ in $cal(E)$, impossible by
the choice of $o$ since $Q(x-o)=0$.

The projective data $[xi:w]$ with $Q(xi)=0$ have dimension
two. In each affine chart the square-root choices are
finite, and common rescaling does not affect the conditions.
Thus the exceptional strengths have algebraic closure
of dimension at most $dim Lambda-1$. This excludes escape
to infinity.

A finite limit cannot lose a distance either. At a site
its own field term has unbounded Hermitian norm and all
others are bounded. Elsewhere at most three distances
can vanish, since four would force the real circumcenter
of four affinely independent sites. The corresponding
vectors $y-P_i$ are independent. A dependence would place
$y$ in their complex affine span, where equal squared
distances force the ordinary real circumcenter. Thus
normalizing by the largest diverging coefficient in
the force equation gives a contradiction.

Finally take nearby full fibers from the #degree. The
limits remain in the simple locus just proved, where
each lift continues uniquely. Compactness and this
local uniqueness preserve the whole number of lifts.

#pagebreak()
= Signature variation on the cut

At the selected plus points parameterize by $u>1$ with
$
       s=a(u+1/u)/2, quad (X_(+)(s))_3=b(u-1/u)/2 .
$
Write $X=X_(+)(s)$ and $T(u)=u^2 Q(X-o)$. This is a real
polynomial of degree at most four, positive on $u>1$.
On the inverted curve
$
       y=frac(u^2 (X-o),T(u)), quad
       r_i=frac(u(s-c C(t_i)),sqrt(H_i) sqrt(T(u))) .
$
Thus the entries of $T^d M$ have the form
$A(u)+B(u)sqrt(T(u))$ of weighted degree at most $4d$,
giving weight two to the square root. The determinant
has this form with degree at most $4h d$.

Use the two shifts $M plus.minus delta id_h$ for
sufficiently small $delta>0$ so both are invertible at
every sample point, also with the sign of the square
root reversed. For each shift multiply the determinant
of the scaled matrix by its expression with that reversal.
This gives a nonzero polynomial of degree at most $8h d$.
Consequently the determinant on our branch has total
vanishing order at most $8h d$ on $u>1$. This argument
also works if $T$ is a square.

The signature sequence for each shift therefore has
total variation at most $16h d$. At a crossing the jump
is at most twice the nullity, which is bounded by the
determinant order by using a constant basis adapted to
the kernel. The original signatures are the average at
the sample points, so the same variation bound holds.
The orientations alternate in increasing $u$ by (3).
Twice the absolute alternating sum is at most the sum
of the two absolute endpoint values plus the variation,
giving (1). The claim for a thin open cut follows from
finiteness of the sample.
