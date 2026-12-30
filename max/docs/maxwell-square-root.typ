#set document(title: "A square-root bound from complex curves in Coulomb charts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let ar = link("maxwell-arithmetic.typ")[the arithmetic argument]
#let cp = link("maxwell-complex-planes.typ")[the complex plane estimates]
#let cc = link("maxwell-contact-curves.typ")[the contact argument]
#let ii = math.upright("i")
#let im = math.op("Im")
#let re = math.op("Re")
#let grad = math.nabla
#let vol = math.op("vol")
#let dist = math.op("dist")
#let av = math.bb("E")

= A square-root bound for arithmetic inputs

Let $p_i$ be $n>=2$ distinct sites in $RR^3$, with nonzero
real strengths $q_i$ of either sign. Write
$
 d_i=norm(x-p_i), quad d=min_i d_i, \
 F(x)=sum_i q_i frac(x-p_i,d_i^3), quad
 S(x)=sum_i frac(abs(q_i), d_i^3).
$
Count isolated zeros of $F$ off the sites, including singular
ones. No general position or nonzero total charge is required.

*Theorem.* Suppose the coordinates and strengths belong to
a number field of degree $D$ and have joint absolute logarithmic
affine height $h$. With $B=D(h+1)$ the number is at most
$
            C n^C (B^3+2^(n/2) B^(3/2)).                 quad (1)
$
Throughout, $C,c$ are positive absolute constants which can
change at each use. In particular the exponential base is
at most $sqrt(2)$ if $B=exp(o(n))$. This includes all integer
arrays with a subexponential number of bits per entry.

The advance over #ar comes from a linear dependence on
the precision in a real component count, replacing the
quadratic one in its equation (11). We pay extra factors in
the logarithmic spread of the input. The earlier bound can
therefore be stronger for large heights. Neither estimate
controls arbitrary real inputs by a base below two.

This is a paper proof. The main estimates concern complex
curves on individual branches near the real domain. The
analytic estimate uses no trace over all distance signs.

#pagebreak()
= The real component theorem

On the open domain off the sites put
$
     f(x)=frac(norm(F(x)),d S(x)).
$
Write $m(tau)$ for the number of connected components
of ${f<tau}$ containing at least one zero of $F$. By translating and scaling
positions and scaling strengths, normalize
$
 norm(p_i)<=1, quad max_i abs(q_i)=1 .
$
These operations preserve $m(tau)$. Let $H>=10+log n$ with
$
  norm(p_i-p_j)>=exp(-H) quad(i!=j), quad
  abs(q_i)>=exp(-H) quad("all " i).
$
We prove for $0<tau<=1$
$
        m(tau)<=C n^C H^2(H+log(1/tau)).                  quad (2)
$

*Deduction of (1).* Use the height convention on page two of
#ar. At the chosen embedding all absolute values are at
most $exp(D h)$, and any nonzero entry has absolute value
at least $exp(-D h)$ by the product formula. For a nonzero
difference use height at most $h+log 2$, by the triangle
inequalities at all places. Thus after normalization we may
take $H<=C(B+log n)$.

Pages five to nine of #ar give for the isolated count $M$
at the original input, for every integer $L>=1$,
$
     M<=m(2^(-L)/n)+C 2^n n^C B/L .                        quad (3)
$
Indeed the component budget in that argument is used to
join selected zeros by paths in the open sublevel. All other
terms there, including the critical value height cost with
multiplicities, are unchanged. Substitute (2) in (3) and take
$L=ceil(frac(2^(n/2) sqrt(B),H))$ to get (1).

#pagebreak()
= How the precision becomes linear

A connected component can be represented by a stationary
point of a slightly perturbed energy, with determinant at least
a power of the threshold up to scale factors. Complexifying
the stationary equations, we put the points on a *curve*
of controlled area. Holomorphic interpolation then costs
only one power of the logarithm of the inverse determinant.

There are two issues with this approach.

+ A generic projection of three equations onto two can make
  a very complicated curve. We first take one projection.
  The resulting complex surface has polynomial volume in
  every ball by univariate Wronskians. The cost of cutting
  it by a second projection is controlled by an integral
  of a logarithm on that surface. A random positive definite
  coefficient matrix in the energy handles this integral
  away from tiny values of the original field.
+ Where the original field is tiny, the tilt in the energy
  can also be tiny. We need a tail estimate independent of
  both. We use #cp, with a new substitute for the marked
  site hypothesis. Bad complex null lines for those estimates
  are confined near an explicit finite list of lines. Its
  cardinality can be exponential since it occurs only in
  a deep tail. A separate argument handles infinity.

The first part of the proof gives the tail estimate, the
second the analytic count. In complex space the dot product
is bilinear, all metric norms are Hermitian, and a null vector
$v$ means $v dot v=0$ with $v!=0$. A surface has complex
dimension two and a curve dimension one. Volumes and areas
are the induced real ones.

We set $N=A(n+2)$ with a sufficiently large absolute
integer $A$ in all power estimates. Enlarging $A$ to
absorb fixed constants is understood.

#pagebreak()
= Exceptional null lines

Here and in the next several pages let $l>=H$. We work at
complex points $x$ with
$
    norm(x)<=exp(l), quad abs(Q_i (x))>=exp(-l), quad
    Q_i (x)=(x-p_i) dot (x-p_i).
$
Choose arbitrary local distance signs in $F$, using $Q_i$
under the square roots.

*Null-line lemma.* There is a list of at most $exp(C n)$
complex affine lines depending only on the array such that
for every $b>=l$, outside distance $exp(-b)$ of that list,
every unit null $v$ satisfies
$
  max_(0<=k<2n) norm([t^k] F(x+t v))>=exp(-N^5 b).         quad (4)
$
Here brackets take a Taylor coefficient. The list may
contain lines on which no equilibrium occurs.

For a noncollinear triple with circumcenter $a$, radius
$R$ and real unit normal $e$, call $a plus.minus ii R e$ its two
*contacts*. This is the finite
geometry of #cc. Begin the list with all lines through
two distinct contacts and all lines through a contact in
a null direction perpendicular to a pair difference.
There are exactly two such complex directions for each
pair by real orthogonal coordinates. The rest of the list
handles an almost collinear or almost concyclic array.

For the proof put
$
        delta=exp(-A n b).
$
Use $O_(*)(a)$ to denote a bound $exp(C l)a$ with a fixed
absolute $C$. Thus fixed products and sums, including a
sum over the labels, are allowed. The constants implicit
in this notation do not depend on $A$. Losses with a
factor $n$ in the exponent will be displayed separately.
We take $A$ sufficiently large after the absolute estimates.

#pagebreak()
= Grouping the slopes

Suppose (4) fails. Put
$
     X_i=x-p_i, quad c_i=frac(2v dot X_i,Q_i (x)),
        quad l_i=frac(q_i,Q_i (x)^(3/2)).
$
The $X_i,c_i,l_i$ are $O_(*)(1)$ and $abs(l_i)>=exp(-C l)$.
Divide the Taylor coefficients in (4) by $binom(-1/2,k)$,
of modulus at least $2^(-k)$, to get
$
       m_k=sum_i l_i ((2k+1)c_i^k X_i-2k c_i^(k-1) v)
$
with zero second term at $k=0$. As on page eight of #cp,
$
 sum_(k>=0) m_k/w^(k+1)
      =sum_i l_i (frac(X_i,w-c_i)+frac(2(c_i X_i-v),(w-c_i)^2)).
$
Group the slopes by connected components at pair distance
at most $sigma=delta^(10000 n)$. Integrate the rational
function around the union of disks of radius $sigma/3$
about one group. This boundary, with inner boundaries
included, has length at most $2 pi n sigma$ and stays at
distance at least $sigma/3$ from every slope.

The function there has norm at most $exp(-N^5 b/2)$.
Indeed clear $product_i (w-c_i)^2$. The numerator is the
polynomial part of its product with the first $2n$ terms
of the expansion. The losses in evaluation and division
cost at most $exp(C n l) (3/sigma)^(2n)$, absorbed by
the choice of $A$. By residues, using also the integral
after multiplication by $w$, on every group $I$ we have
$
    sum_I l_i X_i = O_(*)(sigma), quad sum_I l_i=O_(*)(sigma).
                                                               quad (5)
$
For the second estimate replace all $c_i$ in the residue
$sum_I l_i (3 c_i X_i-2 v)$ by a common slope, at cost
$O_(*)(sigma)$ by the bound $n sigma$ on the diameter.


#pagebreak()
= A finite pole is close to a contact

Every group has at least three labels. A singleton violates
the second part of (5). For a pair the two estimates imply
$l_i (p_j-p_i)=O_(*)(sigma)$, contrary to separation.

When $abs(c_i)>=delta^4$ let
$
                         Y=x-v/c_i .
$
For all $j$ in its group,
$
     Q_j (Y)=Q_j (x)(1-c_j/c_i)=O_(*)(sigma delta^(-4)).
$
Also $norm(Y)=O_(*)(delta^(-4))$. We claim that any three
sites in the group are noncollinear and $Y$ is within
$O_(*)(sigma delta^(-20))$ of one of their contacts.

Translate the first of these sites to zero and write the
others as $r e$ and $s e+w$ with $e$ real unit, $r>0$ and
$w$ real orthogonal to $e$. In the translated coordinates
the differences of quadratics give
$
 Y dot e &= r/2+O_(*)(sigma delta^(-4)), \
 2Y dot w &= s(s-r)+norm(w)^2+O_(*)(sigma delta^(-4)).
$
If $norm(w)<exp(-H)/10$, the moduli of $s,s-r$ exceed
$0.9 exp(-H)$ by separation, so
$norm(w)>=exp(-C l) delta^4$. Otherwise that lower bound
is immediate. Thus the projection of $Y$ in their plane
is within $O_(*)(sigma delta^(-8))$ of the real circumcenter.
The normal coordinate squared is consequently within
$O_(*)(sigma delta^(-12))$ of the negative squared circumradius.
The radius is at least $exp(-H)/2$. Factoring the difference
of squares proves the claim. In particular a nearly collinear
triple costs only powers of the pole scale in this argument.

#pagebreak()
= Multiple directions and the axial case

First suppose $max_i abs(c_i)>delta$ and choose an index
giving this maximum. If $abs(c_j)<delta^4$ for some $j$,
the pair difference of two sites in its group has unit
direction $e$ with $v dot e=O_(*)(delta^4)$. A unit null vector
with this property is within $O_(*)(delta^4)$ of a unit null
vector perpendicular to $e$. In real coordinates along $e$
and its normal plane, the product of the two combinations
$v_2 plus.minus ii v_3$ is $-v_1^2$, and one combination is
bounded below. This proves the assertion, allowing a phase.
The contact for the maximum is within $O_(*)(sigma delta^(-20))$
of $x-v/c_i$. Since $1/abs(c_i)<delta^(-1)$, the listed line
through that contact in the adjusted direction comes within
$O_(*)(delta^3)$ of $x$.

If instead every $abs(c_i)>=delta^4$, suppose two points
$x-v/c_i$ are separated by at least $delta^(100 n)$.
Their contacts are distinct, and the line through the
contacts comes within $O_(*)(sigma delta^(-24-100n))$ of
$x$, by using the same affine interpolation coefficients.
This also suffices for (4).

Now suppose $max_i abs(c_i)<=delta$. Put $e$ along
$p_2-p_1$. Every $v dot (p_i-p_1)$ is $O_(*)(delta)$.
The real and imaginary parts of $v$ are perpendicular,
each of length $1/sqrt(2)$. Thus all sites are within
$O_(*)(delta)$ of the line through $p_1$ in direction $e$.
As above take a unit null $v_0$ perpendicular to $e$ within
$O_(*)(delta)$ of $v$. With $s_i=e dot (p_i-p_1)$ we obtain
$
    x=p_1+alpha e+t v_0+O_(*)(delta), quad
    alpha=e dot (x-p_1), quad t=O_(*)(1),
$
since $v_0 dot (x-p_1)=O_(*)(delta)$ and in the normal plane
the bilinear orthogonal of $v_0$ is its own line.

#pagebreak()
= The axial rational equation

The projected coordinates $s_i$ have separation at least
$exp(-H)/2$. Also $Q_i (x)=(alpha-s_i)^2+O_(*)(delta)$, so
$abs(alpha-s_i)>=exp(-C l)$. Project $F$ onto $e$ and use
its small value in (4). For some choices of signs we get
$
               sum_i frac(plus.minus q_i,(alpha-s_i)^2)
                         =O_(*)(delta).
$
After clearing the product denominator the numerator $P$
is a polynomial of degree at most $2n$, with
$
   abs(P(alpha))<= exp(C n l) delta, quad
   abs(P(s_1))>=exp(-C n l).
$
At least one root must be within $exp(-2b)$ of $alpha$.
Otherwise the ratio of the latter value in modulus to
the former is at most $(1+exp(C l+2b))^(2n)$ by factoring,
which is impossible for $A$ sufficiently large.

For every choice of signs, include in our list the two
null lines through each such axial root, in directions
orthogonal to the real axis of the sites' projections.
More precisely the base point for root $a$ is $p_1+a e$.
This step of building the list is needed only when all
$s_i$ are distinct and then uses only the original data.
It covers the small-slope case.

It remains to consider
$
  min_i abs(c_i)>=delta^4, quad
     "diam" {x-v/c_i : 1<=i<=n} < delta^(100 n) .
$
Use a contact $Y_0$ from the pole calculation for $i=1$.
We have
$
   x=Y_0+t v +O_(*)(sigma delta^(-20)), quad
                 exp(-C l)<=abs(t)<=delta^(-4).
$
Thus every $Q_i (Y_0)$ is $O_(*)(delta^(100n-4))$.

#pagebreak()
= An almost common circle

Write $Y_0=a+ii R e_3$ in a real orthonormal frame, where
$exp(-H)/2<= R<=exp(C l)delta^(-4)$. Take the circle
with center $a$, radius $R$ and normal $e_3$. Each $p_i$
is within $O_(*)(delta^(100n-4))$ of its nearest point
$p_i'$ on this circle. Indeed the imaginary part of
$Q_i (Y_0)$ controls height above the plane after division
by $2R$, and its real part then controls the difference
of squared radii. Divide by at least $R$.
The $p_i'$ are unique and separated by $exp(-H)/2$.

In this frame write $p_i'=a+R(cos phi_i,sin phi_i,0)$.
Use
$
   w(u)=((1-u^2)/2, ii (1+u^2)/2, u).
$
Up to a scalar of modulus between absolute positive constants
$v=w(u)$ with $abs(u)<=1$, allowing also reversal of the second
frame vector. In fact choose the larger of the moduli of
$v_1 plus.minus ii v_2$, say that of $v_1-ii v_2$. Divide
by this component and use $v dot v=0$.
Absorb the scalar into $t$ to write
$x=Y_0+t' w(u)+O_(*)(sigma delta^(-20))$.
Now
$
  Q_i (x) &= 2 t' w(u) dot (Y_0-p_i') + O_(*)(delta^(100n-8)) \
      &= -t' R exp(ii phi_i)
           (1-ii exp(-ii phi_i)u)^2 + O_(*)(delta^(100n-8)).
$
The first term in the last line is bounded below in
modulus by $exp(-C l)$, since the original $Q_i$ is.
In particular the distance factors can be replaced in (5)
with the resulting linear forms, up to small errors and
sign choices.

#pagebreak()
= The circular rational equation

Sum the second relation of (5) over the groups. Using the
preceding substitution and multiplying by a choice of
$(-t' R)^(3/2)$ gives, for some signs,
$
         sum_i frac(plus.minus q_i exp(-3 ii phi_i / 2),
                    (1-ii exp(-ii phi_i)u)^3)
            =O_(*)(delta^(100n-20)).
$
The powers of the common factor cost at most
$O_(*)(delta^(-12))$. The points $u_i=-ii exp(ii phi_i)$
have separation at least $exp(-C l)delta^4$ by the
separation of the $p_i'$ and the bound on $R$.
The numerator $P$ after clearing denominators has degree
at most $3n$. It satisfies
$
   abs(P(u))&<=exp(C n l) delta^(100n-20), \
   abs(P(u_1))&>=exp(-C n l) delta^(12n) .
$
Thus some root $u'$ lies within $delta^10$ of $u$.
Otherwise factorization gives a ratio at most
$(1+2 delta^(-10))^(3n)$, contradicting these estimates.
This is why the different-pole separation used earlier
has a factor $n$ in its exponent.

For every triple contact choose the frame there and include
both choices for its second vector. When all nearest points
are unique and distinct, include the lines
$Y_0+CC w(u')$ for all signs and all numerator roots.
The construction uses only the data. One of these lines
is within $O_(*)(delta^6)$ of $x$ by the bound on $t'$.
This finishes (4) with a list of size at most $exp(C n)$.

The count of lines is allowed to be exponential. In using
(4) we arrange that even their entire union of small tubes
costs little in the required volume estimate.


#pagebreak()
= A four-dimensional tail for tiny fields

In the next estimates $nu$ is a positive measure such that
$
               nu(B(z,r))<=A_0 r^4                         quad (6)
$
for every ball, with a fixed $A_0>=1$. It will be volume
on a complex surface that may itself depend on the field.
We restrict throughout to the indicated sets where local
branches can be continued. At finite points one may even
test smallness on *any* choice of signs.

*Finite tail.* Take $l>=H$ and $T>=N^300 l$. On
$norm(x)<=exp(l)$, $min_i abs(Q_i (x))>=exp(-l)$ we have
$
          nu {norm(F)<=exp(-T)}<= A_0 exp(-T/N^261).          quad (7)
$
Use $b=T/N^260$. The part within distance $exp(-b)$ of
the exceptional list has measure at most
$
                 C A_0 exp(C n+2l-2b).
$
Indeed the part of a complex line inside the enlarged
ball is covered by $C exp(2l+2b)$ balls of radius
$exp(-b)$ by ordinary packing in two real dimensions.
Double the radii for its tube.

For the rest use the analytic packing argument of #cp.
We spell out the inputs and scales on the next page. It
is only at this stage, after taking $T$ large, that one
can afford the covering losses. In particular a single
tiny chart for that local argument need not contain the
whole sublevel.

#pagebreak()
= Using the two-plane estimate

Put $L=N^6 b$. At a remaining point we have a ball
of radius $R=exp(-C_0 L)$ on which all radicals are
nonzero and the field is holomorphic with norm bounded
by $exp(C L)$. We may take a sufficiently large absolute
$C_0$ and also use twice this radius. All points there
satisfy the finite size assumptions with $2l$, and are
outside the exceptional tubes of radius $exp(-2b)$.
Hence (4) holds there with $2b$.

Here is the precise use of pages nine to twenty-five of
#cp. Take the six outputs there to be $(F,0)$, using three
zero coordinates, and the site number to be $n$. Its
equation (7) is supplied by (4) with the present $L$.
In that proof after (7), the analytic inputs are the
holomorphic bounds, harmonicity of the components, and
the separated-root identity on page fifteen there.
The latter is simpler here. In that step the derivative
$D F$ is within $O(eta_33)$ of
$(partial_t F) a^top$, with $a$ the graph normal, and
$norm(partial_t F)>=eta_30$, in the notation there.
As $D F$ itself is symmetric of trace zero, apply the
skew part to $a$ and use the trace to obtain
$
    norm(partial_t F) abs(a dot a)<=C eta_33 norm(a).
$
The graph derivative bound gives the required small
normal square directly, so the change of coordinates
and exceptional quadric on pages fifteen and sixteen
there are unnecessary. All these identities hold on
arbitrary distance sheets. Thus its complex packing
conclusion (3) applies with $M=N$.

#pagebreak()
= Summing the small charts

Cover the remaining points by at most
$exp(C L)$ balls of radius $R/4$ centered at such
points, by packing in $CC^3$. Use the preceding argument
on each concentric larger ball and each of at most $2^n$
sheets. Take
$
                         r=exp(-T/N^220).
$
We have $r<R/8$ and
$
       exp(-T)<=(r exp(-C_1 L))^(N^200)
$
for the constant in (2) of #cp. Therefore any disjoint
family of radius-$r$ balls centered at points of this
sublevel in the smaller ball has size at most
$N^900 R^2/r^2$. Double the radii of a maximal family
and apply (6). The combined measure is at most
$
             C A_0 2^n exp(C L) N^900 r^2 .
$
Since $T/N^220=N^34 L$, adding the exceptional tubes
gives (7).

One could already work in finitely many ordinary spatial
charts if given a suitable upper bound for the radii of
the physical roots. Such an upper bound is not needed.
We next pass to an inverted chart and treat the complex
null cone, where the inverse transformation has a pole.

#pagebreak()
= Inversion and its exceptional cone

Put $u=z dot z$ and
$
   G_i=1-2p_i dot z+norm(p_i)^2 u, quad
   P(z)=sum_i frac(q_i (z-u p_i),G_i^(3/2)).
$
On $norm(z)<=10^(-6)$ continue from the positive branch
at zero. For $u!=0$ we have
$
              x=z/u, quad Q_i (x)=G_i/u, quad
                        F(x)=sqrt(u) P(z)
$
on suitable distance signs. In particular this is the
physical formula for real $z!=0$ with the positive
square root. For measures as in (6), on
$norm(z)<=10^(-8)$ we claim
$
    nu {norm(P)<=exp(-T)}<= A_0 exp(-T/N^350)
                 quad (T>=N^340 H).                        quad (8)
$

Put $b=T/N^330$. Where $abs(u)>=exp(-b)$ use (7) with
$l=2b$. The conditions at finite points hold, including
$norm(F)<=exp(-T)$. The transported measure satisfies
(6) with constant $A_0 exp(C b)$, since the inverse
$x mapsto x/(x dot x)$ is $exp(C b)$-Lipschitz on these
images. Indeed $norm(x)<=exp(b)$ and
$abs(x dot x)=1/abs(u)>=1$. For a ball meeting the image
use twice its radius at such a point. This proves the
desired bound for this part with room to spare.

When $abs(u)<exp(-b)$ we may also discard
$norm(z)<exp(-b/4)$ at cost $A_0 exp(-b)$. For each
remaining point there is a null $z'$ within
$C exp(-3b/4)$. Adjust a largest coordinate to make
the square zero, taking the nearby square root.

#pagebreak()
= One equation on the cone

Write
$
             U(z')=sum_i frac(q_i,(1-2p_i dot z')^(3/2)).
$
Since $P(z')=z' U(z')$, the residual bound and the
bounded derivatives of $P$ of size $O(n)$ show that
$
                         abs(U(z'))<=exp(-b/3).
$
Parametrize such $z'$ by
$
          z'=10^(-6) s w(v), quad abs(s),abs(v)<=1,
$
where $w$ is the quadratic vector on page nine. Use both
orientations as there. Write $U_*$ for the pulled-back
function on either chart. It extends to the polydisk of
radii $16$ with norm at most $C n$ by the formula.

In the polydisk of radii one there is a point $a$ with
$
                   abs(U_(*)(a))>=exp(-C n H).
$
Indeed choose $abs(v)<=1$ with all $w(v) dot p_i$
separated by $exp(-C H)$. For a real unit pair direction
$e$, the polynomial $w(v) dot e$ has degree at most two
and norm bounded below by a constant on the unit disk,
by its coefficients. Outside disks of radius $n^(-3)/10$
about its roots it has modulus at least $c n^(-6)$
there by factoring and comparing to a maximum point.
Avoid all the disks by area, then use site separation.

With this $v$, the coefficients in $s$ through degree
$n-1$ are moments of the distinct numbers
$2 dot 10^(-6) w(v) dot p_i$ with weights $q_i$,
times binomial factors of modulus at least one.
Lagrange interpolation at these numbers recovers any
weight from the moments at cost $exp(C n H)$, bounding
the coefficient sum of the interpolating polynomial by
its product formula. Use a weight of modulus one and
Cauchy's estimate.

#pagebreak()
= Small values on the cone

The four-volume of the set
$
       abs(U_*)<=exp(-b/4), quad abs(s),abs(v)<=2
$
is at most $exp(-b/N^6)$. In fact on every complex unit
direction through $a$, the function on the line disk of
radius ten has at most $C n^4$ zeros with multiplicity.
Use the univariate estimate on pages eleven and twelve
of #ar. Each term has rational square of bounded degree
and the function does not vanish at $a$.

Factor the zeros in a disk of radius between eight and
nine with zero-free boundary by the ordinary disk
Blaschke factors. The quotient has modulus bounded by
$C n$ there, is zero-free, and at the center has modulus
at least $exp(-C n H)$. By Harnack applied to the
logarithm of the upper bound divided by its modulus,
the quotient on the radius-five disk has modulus at least
$exp(-C' n H)$. Each Blaschke factor there is bounded
below by a constant times distance to its zero.
Consequently this sublevel on each such line in the
radius-five disk lies within $exp(-b/N^5)$ of the zeros.
This gives the volume bound by polar integration about
$a$, averaging over complex unit directions and phases.
The radial volume element in four real dimensions has
only an extra bounded radius squared compared to plane
area, and our target polydisk lies within radius five.

Take disjoint balls of radius $r=exp(-b/2)$ centered at
the parameters on the preceding page. The enlarged
sublevel just estimated contains these balls by the
derivative bound on $U_*$. Hence at most
$C r^(-4) exp(-b/N^6)$ balls are needed with doubled
radii to cover those parameters. The parametrization
is Lipschitz, and $z$ lies within $C r$ of the corresponding
$z'$. Applying (6) proves the remaining part of (8).


#pagebreak()
= Real charts for the component problem

Fix $0<tau<=1$. Choose one zero from each of any finite
list of distinct components counted by $m(tau)$. We
assign the zeros to $O(n H)$ real charts with coordinates
$y in RR^3$, in each of which the assigned points have
$norm(y)<=1$. We may discard one component at infinity.

At every real zero $d>=exp(-2H)$. Otherwise the nearest
site contributes magnitude greater than $exp(3H)$
while all other sites together contribute at most
$4 n exp(2H)$ by separation. For $norm(x)<=10^11$
use dyadic intervals $t<=d<=2t$ starting at this lower
bound. For a fixed nearest label, the selected points
in such an interval lie in a ball of radius $2t$.
Use a maximal $10^(-4)t$-separated subset as centers,
an absolute number by packing. For each center $c$ take
$
         x=c+10^(-4)t y, quad P(y)=F(x).
$
On the complex ball $B_(20)$ of radius twenty in $y$,
all quadratics stay within a tenth of their central
values in relative modulus. Take the physical branches.
We have $norm(P)<=exp(C H)$ there and on the real
coordinate cube $[-4,4]^3$ we have
$
                  f(x)<=exp(C H) norm(P(y)).
$
Indeed $d$ is comparable to $t$ and $S$ is bounded
below by a constant there from a site of unit strength.

In these ordinary charts (7) applies on $B_(16)$
with $l=C H$. The measure bound (6) in $y$ costs
a factor at most $exp(C H)$ in the $x$ coordinates
by linear scaling.

#pagebreak()
= The real chart at infinity

For the other assigned points use
$
    z=x/(x dot x)=10^(-10)y,
$
and write $P(y)$ for the function of $z$ on page fourteen.
It is holomorphic and bounded by $exp(C H)$ on $B_(20)$.
On the punctured real coordinate cube $[-4,4]^3$,
$
  d S asymp norm(z)^2 sum_i abs(q_i), quad
  f(x)<=C norm(P(y))/norm(y).
$
Constants absorb the fixed scaling. Write $Q=sum_i abs(q_i)$
and $r_0=c tau/n$ with a sufficiently small absolute $c$.
If any point of the punctured real ball
$0<norm(y)<=r_0$ has $f<c_1 tau$, we claim that the whole
punctured ball has $f<tau$. Indeed
$
  P(y)&=10^(-10) y sum_i q_i + O(n norm(y)^2), \
  f(x)&asymp frac(norm(P(y)), Q norm(y)).
$
At the specified point we therefore get
$
           frac(abs(sum_i q_i),Q)<=C(c_1 tau+n r_0)
$
since $Q>=1$. Apply the expansion again throughout the
punctured ball to obtain the claim for sufficiently small
absolute $c_1,c$.

The punctured ball is connected. In the case just
described discard its component of the sublevel if on
our list. In particular, this removes every selected
zero with $0<norm(y)<=r_0$.

To avoid a possible spurious minimum at the origin in
the remaining components, we use an inner boundary at
a smaller radius, as detailed next.

#pagebreak()
= Choosing one minimum in each component

In the inverted chart restrict the real cube also by
$norm(y)>=r_0/2$. All retained witnesses are in its
relative interior. On this inner boundary, in the
closure of every retained component, $f>=c_1 tau$
by the preceding page. Thus for every chart we can fix
$
                    lambda=exp(-C_2 H) tau^2
$
with a sufficiently large absolute $C_2$ so that on the
real domain $norm(P)<=5lambda$ implies $f<c_1 tau$,
taking also $c_1<1$.

Consider three real affine functions $b_j (y)$ with
constant terms within $1/100$ of one and slopes within
$1/100$ of zero in each coordinate. On the cube their
values are between $1/2$ and two. For real $a$ with
$norm(a)<=lambda^2/10$ let
$
    E=sum_(j=1)^3 b_j P_j^2 + lambda^2 y dot y +a dot y,
          quad G=grad E .
$
Minimize $E$ separately on the relative closure in the
domain of the preimage of each assigned component.
The value at its witness is at most $1.1 lambda^2$,
so every minimum has $norm(y)<2$ and $norm(P)<3lambda$.
It cannot be on the inner boundary. It is in $f<tau$
and hence belongs to the assigned component since
components are relatively closed in the open sublevel.
Thus the minima are interior, distinct and have $G=0$.

All the choices of affine functions and tilts to be made
below preserve these conclusions. On the complex ball
$B_(18)$ the equations $G$ and their first derivatives have
norm at most $exp(C H)$ by the holomorphic bounds and
Cauchy's estimate.

#pagebreak()
= Simple zeros with a common tilt

Choose the twelve coefficients of the $b_j$ independently
and uniformly in their indicated intervals, and $a$
independently uniformly in its ball. With probability
at least $3/4$,
$
             abs(det D G)>=c lambda^6                      quad (9)
$
at all selected minima for a sufficiently small absolute
$c$. Indeed with the $b_j$ fixed, apply the area formula
on the real ball of radius two to the map prescribing
the tilt $a=-grad E_0$, where $E_0$ omits the tilt.
The image where the absolute determinant is below the
threshold has volume at most $C c lambda^6$, whereas
the tilt ball has volume an absolute constant times
$lambda^6$.

We can assume that *all complex zeros* of $G$ in $B_(16)$
are simple, with probability one. With fixed affine
coefficients, the tilt map is algebraic on the smooth
complex threefold gotten by adjoining the nonzero square
roots of the quadratics and excluding their zeros. The
derivatives are algebraic too, using the derivative of a
square root on each local chart. Its complex critical
values form a constructible set of measure zero, by
Chevalley's theorem and Sard's theorem. A constructible
subset of complex affine space of measure zero lies
in a proper algebraic subset, since a dense one would
contain a nonempty Zariski open set. The real part of
that exceptional subset has real measure zero.
This argument works on either kind of chart.

The simple zeros need not have any uniform separation.
The point of (9) is that the selected real ones admit
simultaneous interpolation.

#pagebreak()
= A surface and one small-ball estimate

Independently choose a uniform complex unit row $e$ on
three coordinates. In $B_(16)$ let
$
                           V={e G=0}.
$
This is a smooth complex surface almost surely. Indeed
at $G=0$ use simplicity. Else the equation is submersive
in the row, so apply Sard to projection onto the row
parameters. One may first use unrestricted complex rows
and then normalize.

The four-volume on $V$ satisfies (6) with $A_0=C n^8$.
In fact project onto pairs of complex coordinates.
The three real volume Jacobians sum to one, by the sum
of squares of the complex minors. On each coordinate
line the equation is a sum of $O(n^2)$ holomorphic
functions with rational squares of bounded degree,
by expanding one derivative of the energy and the field
products. This holds also in the inverted chart.
The univariate estimate of #ar gives $C n^8$ zeros in
the line disk at every regular projection value.
Apply the area formula. A ball of radius $r$ projects
into disks of four-volume $O(r^4)$.

For fixed complex $y in B_(14)$ and $norm(P(y))>0$,
$
   "Prob"(norm(G(y))<epsilon)
             <= C frac(epsilon^3,norm(P(y))^6).            quad (10)
$
To see this, take $j$ with largest $abs(P_j)$ and vary
the four coefficients of $b_j$. The four columns of
the affine map to $G(y)$ are
$
   v=grad(P_j^2), quad v_i=P_j^2 e_i+y_i v
                 quad(1<=i<=3)
$
with $e_i$ the coordinate vectors. Some three columns have
complex determinant of modulus at least $c abs(P_j)^6$,
by taking the determinant of the $v_i-y_i v$.

#pagebreak()
= A surface logarithm independent of the tilt

These three columns also span real three-volume at
least that determinant modulus, by Gram–Schmidt since
a real span gives no smaller distances than a complex
span. Conditioning on all other parameters and comparing
ordinary volumes proves (10), even for complex $y$ and
real coefficients.

We claim
$
     av integral_(V inter B_(13)) log^+ frac(1,norm(G)) dif V
                    <= N^C H .                            quad (11)
$
For $T>=N^400 H$ the expected four-volume in this ball
where $norm(G)<=exp(-T)$ is at most $exp(-T/N^360)$.
First take the part with $norm(P)<=exp(-T/12)$.
This follows deterministically with room to spare from
(7) or (8) and (6), absorbing the coordinate changes
of measure on pages seventeen and eighteen. Crucially
(6) is the only assumption on the measure in the tail
estimates. The surface may depend on all the parameters.

For the other part cover by a fixed grid of cells of
diameter $r=exp(-T-C_3 H)$, with $C_3$ sufficiently large.
If a cell meets this part its center has
$
       norm(G)<=2exp(-T), quad norm(P)>=exp(-T/12)/2
$
by the first derivative bounds. Its probability of use
is at most $C exp(-5T/2)$ by (10). There are at most
$C r^(-6)$ cells, and each costs at most $C n^8 r^4$
in surface volume. The total expectation is at most
$C n^8 r^(-2) exp(-5T/2)<=exp(-T/3)$.
This proves the tail claim. Integrating in $T$ gives
(11), using the total volume bound for smaller $T$.


#pagebreak()
= A curve of controlled area

Choose another independent uniform complex unit row $b$,
and set $Y=V inter {b G=0}$. This is a smooth complex
curve almost surely. The same argument as for $V$ works
on $V$ itself, using independence of the rows at the
zeros of $G$. Moreover
$
                   av "area"(Y inter B_(10))<= N^C H .
$
Indeed on $V$ we have in distributions, including the
volume factors,
$
                Delta_V log abs(b G)=2 pi [Y].
$
Away from $Y$ the function is pluriharmonic. Near $Y$
the equation is a local complex coordinate, so the
identity follows by integrating by parts outside shrinking
normal tubes. More explicitly the log is the logarithm
of normal distance plus a smooth function on the unit
normal circle bundle up to radius zero, with bounded
radial derivative there. The radial derivative of the
logarithm contributes $2pi$ times area and the term with
the test function differentiated tends to zero.

Test against a smooth nonnegative cutoff equal to one
on $B_(10)$ and compactly supported in $B_(13)$.
Its intrinsic Laplacian is bounded by an absolute constant
since ambient coordinates are harmonic on $V$ and the
ambient derivatives are bounded. For a fixed nonzero
column $G$, the expectation over the row satisfies
$
               av_b abs(log abs(b G))<=C+abs(log norm(G)).
$
This follows by unitary invariance, since the first
coordinate of the row has bounded planar density. Zeros
of $G$ have zero surface volume. Thus (11), the upper
bound on $G$, and the surface volume bound prove the
claim. All surface and curve integrals in this argument
are measurable, for example by local implicit charts in
the smooth families and a countable partition.

#pagebreak()
= Interpolation on the curve

Fix a choice satisfying (9) and
$
                 "area"(Y inter B_(10))<=N^C H,
$
increasing $C$ if necessary. This is possible by Markov's
inequality. Restrict $Y$ to this ball. It is relatively
closed, and contains the distinct selected minima $z_i$.
For each define on $B_(10)$
$
  M_i (z)=integral_0^1 D G(z_i+t(z-z_i)) dif t, quad
         f_i (z)=frac(det M_i (z), det D G(z_i)).
$
The matrices are holomorphic and bounded by $exp(C H)$.
Thus for some $J<=C(H+log(1/tau))$ we have
$
                f_i (z_j)=delta_(i j), quad
                         abs(f_i)<=exp(J).
$
Indeed $M_i (z_j)$ kills $z_j-z_i$ by the segment formula,
and (9) bounds the denominator. This is the interpolation
in #ar on a curve in place of a surface.

Here is the resulting linear bound. If a smooth complex
curve of area at most $U>=1$ as above contains $m$ such
points in $B_2$ admitting these functions, then
$
                     m<=C U(1+J+log U).                    quad (12)
$
To verify it use the Gram matrix $A(s)$ of the functions
for the squared norm
$
          norm(f)_s^2=integral_Y abs(f)^2 exp(-s norm(z)^2)
                       dif "area", quad s>=1 .
$
For $a in Y inter B_6$ we have
$
         abs(f(a))^2 exp(-s norm(a)^2)<=C s norm(f)_s^2.
$
Apply the submean inequality on the curve in the ambient
ball about $a$ of radius $s^(-1/2)$ to the squared modulus
of $f(z) exp(-s z dot overline(a)+s norm(a)^2/2)$.

#pagebreak()
= The determinant estimate

The submean inequality here follows exactly as on page
thirteen of #ar. With $r=norm(z-a)$, the intrinsic
Laplacian of $r^2$ is four and $norm(grad_Y r)<=1$.
For a nonnegative subharmonic function $u$, integration
by parts against $R^2-r^2$ gives
$
 4 integral_(r<R) u <= 2 R integral_(r=R) u norm(grad_Y r)
$
at regular radii. Coarea gives monotonicity of
$R^(-2) integral_(r<R) u$, with limit $pi u(a)$ at zero.

For an orthonormal basis $h_j$ at $s$, the squared
evaluation norm therefore gives
$
    sum_j abs(h_j (z))^2 exp(-s norm(z)^2)<= C s
                         quad (z in Y inter B_6).
$
Differentiate $log det A(s)$ and take the trace in this
basis. The negative derivative is the integral of the
same sum times $norm(z)^2$ on $Y$, hence at least
$36(m-C U s)$. If $m>=2 C U S$ then integrating from
one to $S$ and using Hadamard at one gives
$
       log det A(S)<=m(log U+2 J-18(S-1)).
$
But the evaluation matrix $(h_j (z_i))$ at $S$ is the
change of basis matrix by the interpolation identity.
Its determinant has squared modulus $frac(1,det A(S))$.
The evaluation bound and Hadamard give
$
       log det A(S)>=-m(log(C S)+4 S).
$
Taking $S$ a sufficiently large multiple of $1+J+log U$
gives (12).

We obtain at most $N^C H (H+log(1/tau))$ points per
occupied chart. There are $O(n H)$ charts and at most
one discarded component. The finite selection was
arbitrary. This proves (2), hence (1).

#pagebreak()
= Which costs remain

For real inputs the useful conclusion of (2) is the
linear precision cost for small-field components. For
example, let $L>=1$. The number of roots satisfying
$
        sigma_"min" (D F(x))>=exp(-L) S(x)
$
is at most $C n^C H^2(H+L)$. Indeed the exclusion and
barrier argument on the last page of the
#link("maxwell-conditioning.typ")[conditioning note]
places them in distinct small-field components at a
threshold with $log(1/tau)<=C(L+1)$. This analytic
conclusion uses neither heights nor regularity elsewhere.

For rational arrays, the height $h$ in (1) is at most
$(4n+1)b log 2$ if numerators and denominators have at
most $b$ bits each. With a common integer grid and
integer strengths of modulus bounded by $2^b$ one can
use $h<=b log 2$ directly on integer inputs. Formula (1)
therefore allows arbitrary polynomial bit bounds.
When $B$ is exponential, its dependence in (1) matters.
In particular the earlier $2^(2n/3) B^(2/3)$ bound up to
polynomial factors from #ar can be better.

There are separate losses. The real geometry enters
both through the number of charts and through the
logarithm in (11). The arithmetic merger estimate (3)
still pays the exponential cost of lifting all distance
signs. The argument permits arbitrarily small nonzero
values of $tau$, but it does not show that a threshold
with polynomial logarithm separates all the components
needed to count isolated roots. Nor is any polynomial
height condition assumed in the unrestricted polynomial
Maxwell problem.
