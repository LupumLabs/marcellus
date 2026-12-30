#set document(title: "Denominators of Wronskian ratios on Coulomb curves")
#set page(paper: "us-letter", margin: (x: 0.84in, y: 0.72in), numbering: "1")
#set text(size: 13.35pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let ca = link("maxwell-carriers.typ")[curve argument]
#let deg = math.op("deg")
#let ord = math.op("ord")
#let diag = math.op("diag")

= Denominators of Coulomb Wronskians

Write two rows of the spatial Coulomb equations as a
curve and the last row as a sum of functions on it.
One can use univariate Wronskians to make the last
Rolle comparison. What does this cost in radical signs?

On an algebraic curve given separately, one can take
the radicals out of the Wronskian columns, as in the
#ca. Here the curve itself uses the radicals. One
possible source of many signs is a large common power
from the velocity of a tangent vector field. We remove
this power entirely by comparing two Wronskians of equal
size. The ratios include the substitution of one column
that occurs in the Rolle comparison.

For $n$ sites, use Wronskians of size $n-1$. Solve the
two rows at the point of evaluation by any choice of two
pivot strengths. One can even solve all three rows
with three pivots. In the remaining amplitudes, decompose
a denominator of the ratio by parity, allowing rational
coefficients in the squares.

*Result.* For generic sites, if the numerator is polynomial
and each denominator term has degree at most $D$, the number
$d$ of its nonzero parity classes satisfies
$
                    (n+1) d D >= 2^(n-5).
$
Here $D>=1$. We give the degree convention and stronger
statement below. All the choices of columns and pivots
can be tested at one positive simple equilibrium with
its local family of strengths.

The result concerns this particular representation on an
incidence family. It gives no lower bound for the number
of equilibria or for the size of an arithmetic circuit.

#pagebreak()
= Two rows through the origin

Take $n>=6$ real sites $p_i!=0$ in dimension three.
Write $X=(x_1,x_2,t)$ and
$p_i=(p_(i 1),p_(i 2),z_i)$ in an orthonormal frame. Use
$
 Q_i (X)=(X-p_i) dot (X-p_i), quad
 B_i (X)= (frac(Q_i (0),Q_i (X)))^(3/2), \
 F(X)=sum_(i=1)^n y_i (X-p_i) B_i (X), quad
                 y_i=frac(q_i,norm(p_i)^3).
$
The dot product is bilinear. The germs at zero use
$B_i (0)=1$. All their Taylor coefficients are rational
in the site coordinates.

For $s=2$ or $3$ solve $F_j (0)=0$ for $1<=j<=s$
by choosing any $s$ columns of the linear system with
nonzero determinant. These are the pivots. Write $y$
also for the list of $m=n-s$ remaining amplitudes.
All pivot amplitudes become linear forms in this list.

Where the transverse two by two derivative is invertible,
use the implicit graph
$
    X(t)=(x_1 (t),x_2 (t),t), quad X(0)=0, \
                  F_1 (X(t))=F_2 (X(t))=0 .
$
On it the last row is a sum with coefficients $y_i$ of
the functions
$
                   f_i (t)=(t-z_i) B_i (X(t)).
$
The amplitudes stay fixed when taking these derivatives
on the curve. In particular for $s=3$ the extra equation
holds at zero and is not imposed along the curve.

#pagebreak()
= The comparison and its degree

For an ordered $k$-element list $I$ of distinct labels let
$
     W_I=det [ f_i^((l)) (0) ]_(0<=l<k, i in I),
                  quad R=W_I/W_J ,                           quad (1)
$
where $J$ has the same size and a different underlying
set. These are rational functions of the free amplitudes
and sites, by implicit differentiation. Replacing $frac(d,d t)$
by any analytic tangent field nonzero at the point
multiplies both determinants by the same factor. Indeed
if the field is $v(t) frac(d,d t)$, the row transformation is
triangular with diagonal $v(0)^l$. The speed can depend
on all the strengths.

Represent $R=P/Q$ with $Q!=0$, writing
$
      Q=sum_(gamma in S) y^gamma frac(A_gamma (y^2),B_gamma (y^2)),
                    quad S subset.eq {0,1}^m .               quad (2)
$
Here $y^2$ denotes the list of squares. Use one nonzero
rational coefficient per parity, with complex coefficients
allowed. Put $d=abs(S)$ and require
$
   deg_y (y^gamma A_gamma (y^2))<=D, quad
                     deg_y B_gamma (y^2)<=D, quad D>=1 .
$
These are total degrees after substituting the squares.
They are bounds on individual fractions. We do not require
a common denominator.

Allow the same decomposition of $P$, with no bound on the
number of parities or on numerator degrees, and with
denominator degrees at most $D'>=0$ in $y$. Thus any
polynomial $P$ is allowed at $D'=0$. All coefficients
can depend on the fixed array of sites. The identity is
required on a nonempty open set of free amplitudes, or
equivalently as a rational identity.

#pagebreak()
= The obstruction

*Theorem.* For generic sites, for either value of $s$,
every pivot choice and every two lists as in (1) with
$3<=k<=n-1$, one has
$
 d>=2^(k-1) quad "or" quad
     max(D', (1+floor(log_2 d)) d D)>=2^(m-2).                quad (3)
$
The determinants in (1) and the transverse determinant
are nonzero rational functions there. Generic means
outside a proper real algebraic subset of the site
coordinates. The result holds simultaneously for any
fixed finite collection of orthonormal frames.
In fact assign each term of (2) its own degree bound
$D_gamma>=1$, and put $Delta=sum_gamma D_gamma$ and
$l=floor(log_2 d)$. If $D'<2^(m-2)$ and $l<k-1$, then
$
                (1+l) Delta >= (k-1-l) 2^(m-2).             quad (3 "a")
$
For polynomial $Q$ the factor $1+l$ on the left can
be replaced by one, also in (3).

Moreover, sites in the real unit ball with all these
properties can have a common positive choice of charges
with $F(0)=0$, with invertible spatial derivative and
with all the indicated determinants nonzero. Thus one
can test (3) with arbitrarily small strength variations
about that choice, solving for the pivots. For $s=3$
all these variations keep the origin a simple equilibrium.

== Strategy

For a special placement we vary one free amplitude from
zero. The implicit curve starts as a straight line. The
variation of (1) has a pole of order $k-1$ on a hyperplane
of the remaining amplitude space. Distinct sign changes
give exponentially many hyperplanes.

We cannot simply count the signs of a reciprocal.
A reciprocal of one linear form can have full parity
support and still have a very short denominator. Instead
we use the *order* of the pole. A determinant of
squarefree Euler derivatives forces a common degree
cost on all sign changes of the denominator.

#pagebreak()
= Interpolation on a subset of the cube

First we give the algebraic argument in $b>=1$ variables
$u=(u_1,...,u_b)$. For any $d_0>=1$ distinct points of
$lr({0,1})^b$, evaluation of squarefree monomials of degrees
through $floor(log_2 d_0)$ has rank $d_0$ over the field
of two elements.

Indeed the singleton case uses constants. Otherwise
split at a varying coordinate and forget it on each side.
Interpolate first on the larger side by induction. Correct
on the smaller side by its interpolant of the residual
times its indicator, the splitting coordinate or one minus
that coordinate. The smaller side has size at most $d_0/2$,
so the extra degree is available. All monomials remain
squarefree.

Consider $d_0$ nonzero rational terms of distinct parities
$
        g_gamma=u^gamma frac(a_gamma (u^2),b_gamma (u^2)).
$
They are independent over constants. In fact the orbit of
their sum under coordinate sign changes spans precisely
the space they generate. Averaging with the character
$sigma^gamma$ extracts that term, since distinct sign
characters are orthogonal.

Put $E_i=u_i partial_(u_i)$ and $E_T=product_(i in T) E_i$,
including the identity for the empty set. We claim that
$
           [ E_T g_gamma ]_(abs(T)<=floor(log_2 d_0),gamma)
$
has full column rank over the rational function field.
There is no assumption on the degrees in this rank claim.

#pagebreak()
= The Euler determinant

Use positive integer weights $w_i$ separating the monomials
within each numerator and denominator of the terms. These
exist by avoiding finitely many proper hyperplanes. Along
$u_i=t^(w_i)$ as $t$ tends to zero, let $mu_gamma$ be the
exponent vector of the lowest weight numerator monomial
minus that for the denominator, including $u^gamma$ in
the numerator. Thus $mu_gamma$ has parity $gamma$.

After dividing each column by $g_gamma$, the matrix in the
claim tends to
$
                    [ product_(i in T) (mu_gamma)_i ] .
$
Indeed factor the leading monomials in the two polynomials.
All remaining nonconstant Laurent monomials have positive
weight. Their Euler derivatives keep that property. Expanding
the derivative of the quotient leaves just the stated
product from the leading monomial after taking the limit.

By the preceding interpolation this integer matrix has a
$d_0$-rowed minor nonzero modulo two. This proves the rank
claim over characteristic zero.

Suppose each $g_gamma$ has numerator and denominator degrees
at most $D_gamma$ as in (2). In the corresponding nonzero minor
of the Euler derivatives, before column division, clear
the denominator of each column to the power $l+1$ where
$l=floor(log_2 d_0)$. The resulting nonzero polynomial has
degree at most
$
                     (l+1) sum_gamma D_gamma .                quad (4)
$
Indeed after $j$ Euler differentiations one can use
denominator power $j+1$ and numerator degree at most
$(j+1) D_gamma$, by the quotient rule. Clearing to a higher
power within that column preserves the final degree bound.

#pagebreak()
= Vanishing on a linear form

Let $L$ be a homogeneous linear form with every coefficient
nonzero. Coordinate sign changes give $2^(b-1)$ distinct
hyperplanes since two sign lists agree up to global
negation if their forms are proportional.

Suppose
$
                g=sum_gamma g_gamma
$
has order at least $a$ at $L=0$. Order means the
exponent in the numerator minus that in the denominator.
Then with $l=floor(log_2 d_0)$ as above,
$
              (1+l) sum_gamma D_gamma >= (a-l) 2^(b-1).     quad (5)
$
Only $a>l$ needs proof. Individual terms may have poles
on the hyperplane.

For each sign list $sigma$ the combination $g(sigma u)$
vanishes to order at least $a$ on its hyperplane. In
the minor before clearing, replace one column by this
combination of columns. The coefficients $sigma^gamma$
are constant signs, so this changes the determinant at
most by a sign. Every entry in the replaced column has
order at least $a-l$, since each Euler derivative lowers
order by at most one.

Now multiply the determinant by all the clearing factors
from page six. Those of the unchanged columns make their
entries regular. The factor of the replaced column cannot
lower order. Thus the same nonzero cleared polynomial
has all $2^(b-1)$ distinct linear factors with multiplicity
at least $a-l$, proving (5).

For polynomial terms the factor $1+l$ on the left can
be omitted since no clearing is needed and the Euler
operators preserve the degree bound in each column.

#pagebreak()
= An amplitude derivative

Here is the application of (5) that we need. Single out
one free amplitude $w$, writing the others as $u$ with
$b=m-1$. Suppose a rational function $R(u,w)$ satisfies
$
  R(u,0)=c!=0, quad
       ord_L (partial_w R(u,0))=-(k-1)                      quad (6)
$
for a constant $c$ and a form $L$ as on page seven.
Specialization at $w=0$ is in the field of rational
functions of $u$. Then (3) holds for every representation
on page three.

Indeed assume $d<2^(k-1)$ and $D'<2^(b-1)$. Expand
$P,Q$ in Laurent series in $w$ over this field. Their
lowest exponents agree by (6). Each parity term has
exponents of one parity in $w$. Thus the terms attaining
the lowest exponent have distinct parities in $u$, so
there is no leading cancellation in either sum.

Divide both sums by that power of $w$ and denote the
constant and linear coefficients by $P_0,P_1,Q_0,Q_1$.
Then
$
                   Q_0 partial_w R(u,0)=P_1-c Q_1 .
$
In each sum the constant and linear coefficients come
from disjoint lists of terms, using only their leading
coefficients in $w$. In fact a term starting at the
constant has no linear coefficient.

Write $Delta_0,Delta_1$ for the sums of the individual
degree bounds in these two lists for $Q$. A leading
denominator coefficient of degree $r$ in $u$ has order
at most $r/2^(b-1)$ at $L$, since it is a polynomial in
the squares, so all sign hyperplanes have equal order.
Thus $P_1$ is regular at $L$ and $Q_1$ has pole order at
most $Delta_1/2^(b-1)$, counting zero as regular.

Consequently $Q_0$ has order at least
$k-1-Delta_1/2^(b-1)$. It has at most $d$ terms with
their original degree bounds. By (5),
$
  (1+floor(log_2 d)) Delta_0 >=
                   (k-1-floor(log_2 d)) 2^(b-1)-Delta_1 .
$
Since $Delta_0+Delta_1<=Delta$, this gives (3a), hence
(3). For polynomial $Q$ use the polynomial case of (5).

#pagebreak()
= A placement to test one ratio

Fix the frame, pivot labels, $I,J$ and $k$. Name the
pivots $a,b$ and, if $s=3$, also $c$. Pick a free
$h in I union J$. This is possible since the union has
at least four elements. Set $y_h=w$ and use $u$ for
the list of the other free amplitudes, indexed by $E$.

Choose distinct nonzero heights $z_i$, to be made more
specific below. Put all sites on the $t$ axis except
$
        p_a=(nu,0,z_a), quad p_b=(0,nu,z_b), quad
                    p_h=(eta,0,z_h).
$
We take $eta,nu>0$ small. The required pivot minor is
nonzero, of modulus $nu^2$ or $nu^2 abs(z_c)$. Solving
the rows at zero gives
$
   y_a=-eta w/nu, quad y_b=0, \
       y_c=-frac(sum_(i in E) z_i u_i
                  + (z_h-z_a eta/nu) w,z_c)
                      quad "if" s=3 .
$
Zero strengths are permitted in this algebraic test.
The individual columns $f_i$ in (1) do not include
their strength multipliers.

Write $B_i (t)$ here for evaluation on the axis. For
an axial site $B_i (t)=(1-t/z_i)^(-3)$. At $w=0$
the axis is the implicit curve. Its transverse derivative
matrix is $L(t)$ times the identity, with
$
 L(t) = sum_(i in E) u_i B_i (t)
          - sum_(i in E) frac(z_i u_i,z_c) B_c (t),             quad (7)
$
omitting the second sum for $s=2$. In particular
$L=L(0)$ has all coefficients nonzero. The axis
description holds over generic $u$, where $L!=0$.

#pagebreak()
= How the implicit curve moves

The forms $L$ and $L'(0)$ are not proportional. The
ratios of the coefficients of $L'(0)$ to those of $L$
are $3/z_i$ for $s=2$, and $3(1/z_i+1/z_c)$ for $s=3$.
There are at least two indices in $E$.

Differentiating the transverse equations in $w$ on the
axis gives
$
 partial_w x_1 (t) = frac(A(t),L(t)), quad
 partial_w x_2 (t)=0, quad A(t)=eta(B_h (t)-B_a (t)) .
$
Indeed with position held fixed the variation of the
first row is $-eta B_h (t)+eta B_a (t)$ and that of the
second is zero. These equations are evaluated at $w=0$.
We have $A(0)=0$, and
$
       A'(0)=3eta (frac(z_h,z_h^2+eta^2)
                            -frac(z_a,z_a^2+nu^2))!=0
$
for small positive $eta,nu$ by distinctness of heights.

For $l>=1$ the $l$-th derivative at $t=0$ of the first
displacement has pole order exactly $l$ at $L=0$.
The term of that order is
$
             frac(l! A'(0) (-L'(0))^(l-1),L^l).             quad (8)
$
This follows by expanding the reciprocal of $L(t)$ as
a power series with constant denominator $L$. To get
the largest denominator in the coefficient of $t^l$ one
takes the linear term of $A$ and $l-1$ linear terms of
$L(t)-L$. Nonproportionality prevents cancellation at
the hyperplane.

#pagebreak()
= The coefficient of the highest pole

Write $g_i (X)=(t-z_i) B_i (X)$, so $f_i$ is its
restriction. At $w=0$ denote the matrix for $W_I$ by
$M_I$, with rows numbered $0,...,k-1$. Its entries are
constant in $u$. For small $eta,nu$ it is invertible,
as is $M_J$. Indeed in the axial limit each column
has entries
$
                   -z_i (l+1)! (1/z_i)^l .
$
This is a Vandermonde matrix with nonzero row and
column factors. The limit uses only evaluations on
the axis, so the degeneration of the pivot minor at
$nu=0$ causes no problem.

Differentiating the entry in row $l$ in $w$ amounts
to taking $l$ derivatives in $t$ of
$
                (partial_(x_1) g_i)(0,0,t) A(t)/L(t).
$
For $l=0$ this vanishes at zero. For $l>=1$ the part
of pole order $l$ is (8) times
$
       e_i=(partial_(x_1) g_i)(0)=-3z_i p_(i 1)/norm(p_i)^2 .
$
Therefore in the difference
$
                 frac(partial_w W_I,W_I)-
                           frac(partial_w W_J,W_J)
                       quad "at" w=0
$
the part of order $k-1$ is (8) with $l=k-1$ multiplied by
$
        sum_(i in I) (M_I^(-1))_(i,k-1) e_i
               -sum_(i in J) (M_J^(-1))_(i,k-1) e_i .       quad (9)
$
This uses expansion of a determinant in its last row.
All other differentiated rows give lower orders.

#pagebreak()
= Keeping the pole in the ratio

We show that (9) is nonzero for suitable heights and
small displacements. First let $nu$ tend to zero and
then let $eta$ tend to zero after dividing (9) by
$eta$. Only $h$ contributes and $e_h/eta$ tends to
$-3/z_h$. In the limiting inverse matrix the entry
for $h$ in the last column is
$
          frac(-1,z_h k!) product_(i in I without {h})
                    frac(1,1/z_h-1/z_i)                       quad (10)
$
when $h in I$, and we use zero for a missing entry.
Indeed the last coefficient of the Lagrange basis
polynomial at $1/z_h$ gives the product in (10).
The row and column factors are those on page eleven.

If $h$ occurs in just one list the limiting difference
is nonzero. When it occurs in both lists, the two
products are distinct rational functions of the
heights. A height in just one list occurs in a single
factor on that side. Take generic distinct nonzero
real heights, and then take $eta$ small followed by
$nu$ small. This gives the asserted nonvanishing.

Now $R(u,0)$ is a nonzero constant and its derivative
in $w$ is that constant times the difference on page
eleven. Thus (6) holds. In particular the pole survives
taking the ratio, where any arbitrary common choice
of speed on the implicit curve has already cancelled.

We have proved the obstruction at a special site
placement for the chosen frame, pivots and lists.
The placement need not be the same for any two
of those tests.

#pagebreak()
= Bounded algebraic tests for failure

We explain why the specialization suffices even though
the rational coefficients in (2) may be chosen anew at
every site configuration. Fix frame, pivots and lists.
Allow complex site coordinates for this argument. Write
the ratio (1) as $U/V$ with $U,V$ polynomial in the sites
and free amplitudes. We may take both nonzero as
polynomials in the amplitudes at the special placement.
Indeed the recursions for the graph derivatives divide
only by the transverse determinant and use the rational
coefficients from page two. The site squares at zero,
pivot determinant, transverse determinant and $W_J$
are all nonzero there as rational functions of $u,w$.

There are only finitely many lists of positive integer
degree bounds $D_gamma$, parities and nonnegative integer
$D'$ violating (3a) under its hypotheses, including the
polynomial case. Indeed $Delta<k 2^(m-2)$. Fix such data. A representation
$V P=U Q$ of the given sizes also has a finite bound
on numerator degrees in the terms of $P$. To see this,
$P=(U/V) Q$ has a single fraction representation of
bounded degrees by clearing the $d$ denominators. Here
and on the next page all these bounds can depend on $n$.
Averaging this representation over the $2^m$ signs with
any one character gives the corresponding term of $P$
as a fraction of bounded degrees. Cross multiplication
with the proposed denominator of degree at most $D'$
bounds the proposed numerator degree too.

Consequently existence is a finite system of polynomial
tests with existential complex coefficients. Clear the
denominators in the identity and equate coefficients in
the free amplitudes. Require each denominator to be a
nonzero polynomial and the numerator on each listed
parity of $Q$ to be nonzero. All possible parities of
$P$ may be listed, allowing zero numerators. For the stronger
bound on polynomial $Q$ require its denominators constant.

#pagebreak()
= Passing to the placement

These existential conditions give a constructible set
of sites, a finite union of sets described by polynomial
equalities and nonvanishings. For completeness, eliminate
one unknown at a time on each such piece. In the last
unknown take the gcd of the required zero polynomials.
The Euclidean algorithm uses a finite splitting on the
degrees and nonzero leading coefficients. Let $h$ be the
product of the required nonzero polynomials. If all zero
conditions vanish identically, it suffices that $h$ not
vanish identically. Otherwise some common root avoids
$h=0$ precisely when the gcd fails to divide $h^a$ for
$a$ larger than its degree. These are again polynomial
tests after clearing the indicated denominators.

A dense constructible set in the Zariski topology on
the full complex site space contains a nonempty Zariski
open subset, hence is dense for the usual topology.
If these conditions were dense, take a sequence of
solutions tending in the site coordinates to the special
placement. In each fraction normalize the denominator
to have maximum coefficient modulus one. Scale $P,Q$
by one common scalar so the largest modulus among all
numerator coefficients is also one.

Pass to a subsequence with all coefficients converging.
The denominators remain nonzero polynomials. The identity
$V P=U Q$ persists on clearing them. At least one term
survives, and distinct parity terms cannot cancel
identically. Since $U,V$ both survive, both $P$ and $Q$
are nonzero. The resulting denominator may have fewer
than $d$ terms with no larger $Delta$, which still
violates (3a). This contradicts
page twelve.

Thus failure is contained in a proper algebraic subset.
Take the finite union over the tests, including the
exclusions for identically zero determinants. Restriction
to real sites gives the asserted genericity, since a
nonzero complex polynomial cannot vanish on a real
open set.

#pagebreak()
= A common positive lift

There is a real open set of site and amplitude choices
relative to $F(0)=0$ giving positive simple equilibria
with the required transverse invertibility in every
prescribed frame. Start with three opposite pairs along
orthogonal axes at a common radius strictly inside the
unit ball. Give the pairs amplitudes $1,1,2$ respectively,
the same at each end. The derivative at zero is
$
                         diag(2,2,-4)
$
in those axes, by differentiating the field. A generic
rotation makes every required transverse determinant
nonzero. Each individual condition is the nonvanishing
of the quadratic form of the adjugate on the frame's
last axis, and the form is not identically zero on
the unit sphere.

Add further distinct sites with sufficiently small
positive amplitudes. One can adjust three amplitudes
to maintain $F(0)=0$, using any independent triple of
the first six columns. Positivity and invertibility
persist. The same adjustment works under small motions
of the sites, giving an open set in site space. Choose
sites there avoiding the finite algebraic exceptions.
One can also require independence of every four distinct
columns among $(1,p_i,norm(p_i)^2)$ and $(0,0,1)$ by
the same open choice. We impose no quantitative margin.

For the fixed sites, on the linear space $F(0)=0$ the
finitely many required Wronskians are nonzero rational
functions by the $s=3$ result. Avoid all their zeros
with an arbitrarily small move in this space, keeping
the other open conditions. Recover the physical charges
$q_i=y_i norm(p_i)^3$. The chosen lift now works for
$s=2$ as well, since the transverse graph at the same
amplitudes is unchanged. This proves the theorem.

#pagebreak()
= Square reduction and column factors

On this family the free squares are $y_i^2=frac(q_i^2,Q_i (0)^3)$.
A monomial in the free amplitudes reduces to one parity
times a monomial in their squares. Thus (3) applies after
such reductions and after combining terms of identical
parity. The resulting degrees must be included. In
particular even separately chosen rational denominators
of polynomial degree do not allow a short list for (2)
at $k=n-1$. For polynomial $Q$ the stronger version of (3) applies.

If actual terms $y_i f_i$ are used as columns, the ratio
is multiplied by the corresponding ratio of products
of $y_i$. For example the exponential obstruction
persists for polynomial numerator and denominator with
polynomial degrees. Multiply through by the two column
products to recover a representation of (1). Each
product involves at most three solved linear forms,
the other factors being individual free variables.
Thus a polynomial with $d$ parity classes acquires at
most $n^3 d$ classes, with degree increase at most $n$.

There is also a bound for a polynomial representation
*before* substituting the pivots. Suppose the original
denominator has degree $D$ and $d_1$ parity classes in all
$n$ amplitudes. Suppose its total degree in the pivot
variables alone is at most $a<=m$. Require a nonzero
denominator after substitution. The new degree is at
most $D$ and the number of parities at most
$
                         d_1 sum_(j=0)^a binom(m,j).
$
Indeed, for each old parity, the free part is fixed
modulo two, and expanding the pivot powers alters at
most $a$ bits. For $a=o(n)$ the sum is $exp(o(n))$,
using $(e m/a)^a$ for $a>=1$ by the binomial theorem
at $a/m$. Thus at $k=n-1$ and polynomial $D$ the
original support must already have size $2^(n-o(n))$
if the pivot degree is sublinear.

#pagebreak()
= Comparing with the sum

For the last comparison with a sum of all the terms take
a list $I$ of length $n-2$, missing labels $j,l$. Denote
by $W_(I,g)$ the Wronskian with last column the function
$g$ and preceding columns from $I$. Use the restriction
of $F_3$ to the curve. By linearity and repeated columns,
$
    R_* = frac(W_(I,F_3),W_(I,f_j))
        =y_j+y_l frac(W_(I,f_l),W_(I,f_j)).
$
Thus from a representation $R_*=P/Q$ we obtain a
representation of the last ratio on the right as
$
                         frac(P-y_j Q,y_l Q).
$
Each of $y_j,y_l$ is either a variable or a linear
form in the free amplitudes. The new denominator
has at most $n d$ parities and individual degrees
at most $n D+1$. Indeed for each resulting parity
there are at most $n$ fractions to combine, one
for each possible multiplying variable. The new
numerator has individual denominator degrees at
most $D'+n D$. Apply (3) with $k=n-1$. In particular
with polynomial degrees in the sense of page three,
the number of parity classes in the denominator of
$R_*$ is at least $2^n/n^C$ for some fixed $C$.

== Limits

There are two limitations. First the pivot amplitudes in
this argument change with the free ones. Sign changes
in the interpolation argument are algebraic substitutions
in the free variables. No assertion is made about a whole
orbit of solutions with the same fixed charge magnitudes.
Dependence on solved strengths must be counted after
substitution. Second the theorem prices expansion by
parity. It does not exclude computations using factored
forms, comparisons on different families or a count that
avoids these large Wronskians.
