#set document(title: "A plurisuperharmonic count of transverse roots")
#set page(paper: "us-letter", margin: (x: 0.8in, y: 0.72in), numbering: "1")
#set text(size: 13.45pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let tp = link("maxwell-transverse-pair.typ")[uniform pair lemma]
#let ii = math.upright("i")

= A count of roots at a chosen scale

Consider a pair $g_1,g_2$ of holomorphic functions
in two complex variables $y=(y_1,y_2)$, possibly
depending holomorphically on further parameters.
Suppose each center under consideration has a
rectangle on which the pair has a finite zero set
and a quantitative boundary gap as on the next page.

Write $v$ for the zeros of the pair in this
rectangle, listed with multiplicity. Use the
maximum norm. At precision $P>0$ we seek the sum
$
     m_P (y)=sum_v min(1,frac(log(1/norm(y-v)),P)),          quad (1)
$
taking a term one for $v=y$. In particular the
zeros within $e^(-P)$ have full weight. The list
can change with the choice of rectangle. Individual
zeros need not be holomorphic in the parameters,
and the choice of rectangle need not be continuous.

We approximate (1) by a *single continuous
plurisuperharmonic function*. This means that its
restriction to every holomorphic disk is
superharmonic. The approximation uses only the
pair in prescribed coordinates, and works at all
centers and parameter values satisfying the local
hypotheses. It has exponentially small variation
when the center moves a few times deeper in the
same transverse fiber.

The construction uses determinants of truncated
multiplication in *one* variable along tilted lines.
The order needed is polynomial in the local valence
and reciprocal accuracy. It is independent of the
logarithmic scale $P$ once $P$ is large enough.
This is a paper lemma for use with the #tp.

#pagebreak()
= Local data

Let $A>=1$ and let $K>=2$ be an integer. At each
tested center $y$ suppose there is a rectangle
in the displacement variables,
$
        abs(w)<=s, quad abs(u)<=r, quad
                          e^(-A)<=s,r<=1/4 .
$
The functions $g_i (y_1+w,y_2+u)$ are holomorphic
on a neighborhood, bounded by $e^A$ on it, with
first derivatives in $w,u$ also bounded there
by $e^A$. On the boundary of this rectangle
assume
$
             max(abs(g_1),abs(g_2))>=e^(-A),
$
and on $abs(w)=s$, $abs(u)<=r$ assume
$abs(g_1)>=e^(-A)$. Take both the number of zeros
of $g_1$ in $w$ for each $abs(u)<=r$, and the number
of common zeros in the rectangle, to be at most
$K$ including multiplicities.

These are the bounds supplied by the #tp after
enlarging $A,K$, including the small affine
perturbations used in the #link("maxwell-projection-disks.typ")[projection disks].
For the original pair use Cauchy estimates on
the larger branch charts. The affine perturbations
have the derivative bounds directly. When parameters
vary, each rectangle
is required only at its own parameter value.

*Theorem.* Given $0<epsilon<=1/10$ put
$H=10 K/epsilon$. For $P>=H^C A$, with an
absolute $C$, there is a function $M_P$ defined
on an open neighborhood of the tested centers
in the joint space. It is continuous, positive and
plurisuperharmonic there, and
$
                    abs(M_P (y)-m_P (y))<=epsilon .          quad (2)
$
This holds for *each* permitted rectangle. The
same formula works on different sheets of a
graph in the prescribed coordinates.

#pagebreak()
= The formula

There is a further estimate. With the parameters
fixed, on the same local branches at a tested
center,
$
      abs(M_P (y')-M_P (y))<=e^(-2P)
                    quad "if" norm(y'-y)<=e^(-5P).            quad (3)
$
The nearby point need not have its own test.

Take
$
     N=ceil(B^2 H^12), quad S=frac(P,B H^6), quad delta=e^(-10 A).
$
Fix a sufficiently large absolute $B$ as on page
ten, then take $C$ sufficiently large. Use the restrictions
$
         h_i (w)=g_i (y_1+w,y_2+z-eta w),
                     quad abs(z)<=e^(-P), quad abs(eta)<=delta.   quad (4)
$
For each restriction take the matrix with $N$
rows whose columns are the coefficients through
order $N-1$ of
$
                w^j h_i (w), quad i=1,2, quad 0<=j<N .
$
Let $F_P (y)$ be the maximum absolute $N$-rowed
square determinant over these matrices, also
including the constant $e^(-2 K P)$ in the maximum.
Define
$
                        M_P = epsilon/2-frac(log F_P,P) .             quad (5)
$
All functions in the maximum before taking
moduli are holomorphic in the center and all
parameters. The ranges for $eta,z$ are compact,
independent of the center, and (4) only needs
the functions near $w=0$ to define the entries.
Thus $F_P$ is continuous and positive on an open
neighborhood as asserted. On a disk the submean
inequality for $log F_P$ follows by choosing a
maximizer at the center and using the logarithm
of its modulus. This proves the stated
plurisuperharmonicity. Positivity at the tested
centers will allow restricting to an open
neighborhood where it holds.

#pagebreak()
= What the determinants measure

Write
$
              T=product_v max(e^(-P),norm(y-v)).
$
We prove
$
               e^(-epsilon P/4) T<=F_P<=e^(epsilon P/4) T .      quad (6)
$
This gives (2) and $M_P>=epsilon/4$ at tested
centers. Note $e^(-K P)<=T<=1$.

We first give some facts about division on a
circle. In this argument $C_0$ denotes changing
absolute constants, independent of all parameters.
Let $q(w)$ be monic of degree $d<=K$ with its
roots in $abs(w)<s$. For $a$ holomorphic on
the closed disk, let $R(a)$ denote its polynomial
remainder modulo $q$, of degree less than $d$,
including matching jets at multiple roots. It is
given by
$
    R(a)(w)=frac(1,2pi ii) integral_(abs(x)=s)
      frac(a(x),q(x)) frac(q(x)-q(w),x-w) dif x .             quad (7)
$
Indeed this is a polynomial and Cauchy's formula
shows the difference is divisible by $q$
holomorphically. For $d=0$ use remainder zero
and determinant one for a zero-dimensional map.
In the monomial basis of these remainders the
determinant of multiplication by $h$ is
$
                       product_(q(beta)=0) h(beta)
$
with multiplicities. By the Chinese remainder
theorem use the jets at each root. Each block
is triangular with constant diagonal $h(beta)$.
Equivalently one can use the usual factorization
of the polynomial quotient algebra into its
local algebras.

In particular no separation of the roots from
each other is needed. We will use two circles
of very different sizes in (7).

#pagebreak()
= Restriction on the full rectangle

Fix $eta$ in (4). To allow $z$ to vary while
keeping the tilted lines inside the original
rectangle, use the smaller radii
$
               s'=s-e^(-4A), quad r'=r-e^(-4A).
$
On their two boundary faces, after substituting
$u=z-eta w$, the corresponding lower bounds on
page two still hold with a factor $1/2$.
Indeed the arguments stay inside the rectangle
and are within $3 e^(-4A)$ of the original faces
in sum norm. The derivative bound and $A>=1$
give the assertion. These comparisons hold
throughout the linear homotopy in the tilt
and the radii.

On the $w$ circle the new $h_1$ thus has
a lower bound $e^(-A)/2$ for $abs(z)<=r'$.
The number $d<=K$ of its zeros inside is constant.
Write $beta$ for these zeros with multiplicity
and put
$
                   H_0 (z)=product_beta h_2 (beta).
$
The dependence of both $h_i$ on $z$ is understood.
This is a holomorphic function of $z$. Indeed
the sums of positive powers of the values of
$h_2$ are contour integrals with factor $h'_1/h_1$
in the $w$ variable, and Newton's identities
give the product. On $abs(z)=r'$ it is bounded
below in modulus by $(e^(-A)/2)^d$.

Its zeros are the numbers
$
                 z_v=v_2-y_2+eta (v_1-y_1)
$
with their stated multiplicities. Here and below
we count coinciding numbers by adding orders.

#pagebreak()
= Multiplicities and a choice of line

No joint root is lost from the original rectangle
in shrinking and tilting. Indeed throughout the
removed collar of thickness $2e^(-4A)$ the
original joint boundary gap and derivative bound
preclude a zero. To check the multiplicities
in the product first make an arbitrarily small
generic constant perturbation of both functions.
The intersection points are simple and we can
require $partial_w h_1!=0$ there when this derivative
is not identically zero. Indeed the image of its
zero set has measure zero on compact subsets, by
the smooth real dimensions or by Lipschitz continuity
and the measure-zero property of a proper analytic
set. If the derivative vanishes identically then
$d=0$ by the circle bound. In the simple case
each passing branch contributes order one to the
product by the implicit function theorem and the
invertible Jacobian. Other first roots have product
nonzero locally, by the same contour argument on
smaller circles. Passing to the limit proves the
multiplicity assertion by conservation of local
degree in two variables and the argument principle
in one. The argument applies to any smaller pair
of disks with the same nonvanishing on their faces.

Divide $H_0$ by the product of $z-z_v$ over the
common roots. The remaining holomorphic unit is
bounded below by $exp(-C_0 K A)$ on $abs(z)<=r'$
by the boundary bound and minimum modulus.
For some $abs(eta)<=delta$,
$
                 abs(z_v)>=frac(delta,10K) norm(v-y)
                                                        quad (8)
$
simultaneously. If $abs(v_1-y_1)$ is less than
half the maximum norm this is automatic. Otherwise
exclude a disk of radius at most $delta/(5K)$
per nonzero difference. Now on $abs(z)=e^(-P)$
avoid arcs within distance $e^(-P)/(10K)$ of
any $z_v$. Then $abs(z-z_v)$ is at least
$max(e^(-P),abs(z_v))/(20K)$ and
$
                  abs(H_0 (z))>= e^(-C_0 K^2 A) T .          quad (9)
$

#pagebreak()
= Lower bound from division

Use the choice of line in (9). Let $q$ have
the $d$ first roots of page five and use (7)
on $abs(w)=s'$. For any $a$ of the form
$w^j$ or $w^j h_2$ with $0<=j<N$ write
$
                  a=R(a)+h_1 U_a .
$
The coefficients of $R(a)$ and the first $N$
coefficients of $U_a$ are bounded by
$exp(C_0 N A)$ after enlarging the absolute
exponent in the theorem if needed. Here are
details of the bound.

On the circle every root of $q$ is at distance
at least $e^(-C_0 A)$ by the first derivative
and circle bounds for $h_1$. Thus the reciprocal
of $q$ costs at most $e^(C_0 K A)$ there.
The polynomial difference quotient in (7) costs
at most $e^(C_0 K)$ in coefficient norm.
Consequently the remainder coefficients cost
$e^(C_0 K A)$. The quotient by $h_1$ extends
holomorphically inside by the matching jets.
Apply the circle bound again, then Cauchy with
$s'>=e^(-2A)$.

Form $N$ columns in the first $N$ coefficients,
in the following order,
$
  R(w^j h_2) quad (0<=j<d), \
  w^j-R(w^j) quad (d<=j<N).
$
Each is a linear combination of the columns
on page three with coefficients bounded as
just proved. The columns form a block triangular
matrix. The last diagonal block is identity
and the first is multiplication by $h_2$
modulo $q$. Hence its determinant is $H_0 (z)$.
Expanding in the original columns gives
$
                abs(H_0 (z))<=exp(C_0 N^2 A) F_P .
$
This and (9) prove the lower bound in (6).

#pagebreak()
= The inner circle for the upper bound

Now take any line in (4). Put $rho=e^(-S)$.
Choose $sigma in [rho,2rho]$ at distance at least
$rho/(10(K+1))$ from the moduli of the $d$
first roots on page five. On $abs(w)=sigma$,
$
                         abs(h_1)>=e^(-3 K S).
$
Indeed factor out the monic product over the
first roots. The unit is bounded below by
$e^(-A)/2$ by the outer circle estimate, since
all distances there are at most one. Apply the
avoidance bound and take $S$ large compared
with $A+log(K+1)$.

Use just the $d'<=d$ first roots inside the
inner circle, with multiplicities. As $z$ moves
to $z'$ with $abs(z'-z)<=e^(-10 K S)$, the same
circle stays free of first roots by the derivative
bound, and their product of second values
$
       H_1 (z')=product_(abs(beta)<sigma) h_2 (beta)
$
using the new line is holomorphic and bounded
by $e^(K A)$. Every common zero with
$
                          norm(v-y)<=e^(-12 K S)
$
contributes its multiplicity to the zeros of
$H_1$ at $z_v$. Indeed its first coordinate
displacement lies inside the inner circle and
$abs(z_v-z)<e^(-10 K S)/2$ since $P>=20 K S$.
Use the local multiplicity argument of page six,
shrinking the parameter disk a little if needed
to avoid zeros on its boundary.

The disk Schwarz estimate at $z$ thus gives
$
   abs(H_1 (z))<=e^(K A)
          product_(v " as above") (e^(10 K S) abs(z_v-z))
                         <=exp(C_0 K^2 S) T .                 quad (10)
$
For the second inequality each missing factor
of $T$ costs at most $e^(12 K S)$. For the first,
divide by the disk Blaschke factors at the listed
zeros, or use the maximum principle after scaling
to the unit disk and dividing by these factors.

#pagebreak()
= Reduction of every determinant

Let $q'$ here denote the monic polynomial of the
$d'$ inner roots, not a derivative. For any
determinant on page three keep the rows of
degrees $d',...,N-1$. Replace the earlier rows by
the coefficients of the remainder modulo $q'$
of the *truncated* column. This leaves the
determinant unchanged since the change acts
as identity on degrees below $d'$ and adds only
combinations of the retained rows.

For a full column $a=w^j h_i$ its remainder
is zero for $i=1$. For $i=2$ it is multiplication
by $h_2$ on the remainder of $w^j$.
Passing from the full column to its truncation
introduces errors at most $e^(-N S/2)$ in each
of these first $d'$ rows. To see this, the tail
on $abs(w)=3rho$ is bounded by
$
                        exp(C_0 N A) (3rho)^N
$
by the outer disk bound and geometric summation.
Use (7) now with radius $3rho$. Each inner root
has distance at least $rho$ from this circle,
so the cost for division is at most
$e^(K S+C_0 K)$. This proves the error bound.

All rows used in this comparison have entries
bounded by $exp(C_0 N A)$, including the remainders
of $w^j$ and the multiplication matrix for $h_2$.
For the latter assertions, division by the monic
polynomial on polynomials of degrees below $N$
costs at most $e^(C_0 K N)$ by repeated reduction
and the coefficient bound $2^K$. A sharper
bound follows on the circle $abs(w)=s'$ by (7)
since the distance there to every inner root is
at least $e^(-C_0 A)$. This gives $exp(C_0 K A)$,
also for the full remainders, as required.

#pagebreak()
= The error budget

Ignoring the tail errors, the first $d'$ rows
factor on the left by the multiplication matrix
of $h_2$ modulo $q'$. Its determinant is precisely
$H_1 (z)$. After factoring, the remaining entries
in these rows are zero or remainder coefficients
of $w^j$. Thus each original determinant has
modulus bounded by
$
        exp(C_0 N^2 A) (abs(H_1 (z))+e^(-N S/2)).
$
This follows by multilinearity, including all
terms with at least one error. It remains true
when the multiplication matrix is singular.
No lower estimate on a root separation or on
the derivative at an individual root was used.

Fix the absolute constant $B$ of page three
large enough for (10), then choose $C$ large.
We have
$
     C_0 K^2 S<=epsilon P/8, quad N S/2>=4 K P, \
           C_0 N^2 A+log 2<=epsilon P/8
$
for the constants needed in (9), (10) and the
determinant estimates. Indeed $H=10K/epsilon$
and the last inequality follows by increasing
$C$ in $P>=H^C A$. In particular the estimates
allow the total loss in (6) to be at most
$epsilon P/4$ on each side. The extra constant
in the definition of $F_P$ is below $T$.
This proves (6) and (2).

The two uses of the rectangle differ. The lower
bound uses all the first roots so that division
costs are independent of $P$. For the upper bound
only the very close first roots enter. The tail
estimate gains the factor $N$ on their logarithmic
scale, while the losses from omitting roots in
(10) cost only a fixed multiple of $K^2$.

#pagebreak()
= Continuity at high precision

Use the *same absolute rectangle in position
space* for the comparison to the center $y$.
For $norm(y'-y)<=2e^(-P)$ the upper estimate
still holds, with $T$ replaced by
$
                   product_v max(e^(-P),norm(y'-v))
                                             <=3^K T .
$
In detail the smaller circles on page five can
be taken relative to the new center because the
shrinkage $e^(-4 A)$ absorbs both the tilt and
this translation. The derivative argument for
the boundary still costs at most $3 e^(-4A)$
in total displacement. During the deformation all
common zeros stay inside and the first count is
unchanged. Pages eight to ten therefore apply
with exactly the same list of zeros and the
distances measured from $y'$.

For each fixed choice in (4) and each determinant
we have a holomorphic function of $y'$ on this
polydisk. Its modulus is at most
$
                  exp(epsilon P) 3^K T
                             <=exp(3 epsilon P) F_P (y)
$
by the upper and lower bounds. Cauchy on the
smaller polydisk of radius $e^(-P)$ gives, for
$norm(y'-y)<=e^(-5P)$, a difference bound
$
                C_0 e^((-4+3 epsilon)P) F_P (y).
$
The uniform bound passes to the maxima in (5),
including the extra constant. The right side is
less than $e^(-3P) F_P (y)$, increasing the
threshold on $P$ if needed. Taking logarithms
gives (3).

All estimates use only the chosen pair and
uniform bounds on the rectangles. In particular
no labeling of the transverse roots is involved
when centers pass from one rectangle to another.
