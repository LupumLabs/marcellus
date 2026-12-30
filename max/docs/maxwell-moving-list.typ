#set document(title: "A sharp list length for moving Coulomb arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let ma = link("maxwell-moving-arrays.typ")[moving-array estimates]
#let sl = link("maxwell-strength-lines.typ")[charge directions]
#let ord = link("maxwell-order.typ")[order calculation]
#let AA = math.cal("A")
#let TV = math.op("Var")
#let EE = math.bb("E")

= A sharp list length for moving arrays

Fix integers $n>=2$ and $D>=1$. Give each label a polynomial site
path $p_i (s) in RR^3$ and polynomial strength $q_i (s)$,
all of degree at most $D$. Write $Z_b (s)$ for the number
of isolated real zeros, off the sites, of
$
          F_b (x,s)=sum_i b_i q_i (s)
                         frac(x-p_i (s),norm(x-p_i (s))^3).
$
Write $S_b$ for the number of pairs $(x,s)$ with $x$ such
a zero and $det D_x F_b=0$. Allow all real times, collisions
and signed or vanishing strengths.

*Theorem 1.* There is a list of at most $C n D$ vectors
in $[1,2]^n$ with dyadic entries of at most
$C(n+log(D+1))$ bits. Use the same list for every input.
For each input at least three quarters of the list satisfy
$
                sup_s Z_b (s)+TV(Z_b)+S_b<=(n D)^C ,          quad (1)
$
where $TV$ is total variation. On those same choices every
isolated spatial zero has field order at most two. Order
two is possible only when the active sites are collinear.
The order is the degree of the first nonzero spatial
Taylor term of the field.

For the order condition alone a list of length at most
$floor(n/4) (D+1)$ can fail at *every* entry. For positive
strengths on noncollinear arrays, requiring all isolated
zeros to have order one also needs at least $c n D$ choices
when $n>=9$. We give no such lower bound for (1) alone.

This paper proof combines the #ma with an exact sign test
on the physical sheet. The same list works at every
perturbation size in the sense made precise below.

#pagebreak()
= One list at all thresholds

Use the same paths of sites and the strengths
$
           a_i (s)+b_i h_i (s), quad deg a_i,deg h_i<=D .
$
Keep excluding all site locations. For $R>=1$ write
$
 T_R={s: abs(a_i (s))<=R abs(h_i (s)) " for every " i}, quad
 T_infinity=union_(R>=1) T_R .
$
On $T_infinity$ call a label active if $h_i (s)!=0$.
All discarded strengths vanish. Restrict $S_b$ to the
times in $T_R$, calling the result $S_b (R)$. Set
$
   N_R (s)=bold(1)_(T_R)(s) Z_b (s), \
   J_b (R)=sup_s N_R (s)+TV(N_R)+S_b (R).
$

*Theorem 2.* For every such input at least three quarters
of the same list satisfy the order condition of Theorem 1
on $T_infinity$ with this definition of active, and
$
         J_b (R)<=(n D)^C (1+log R)^8
                 quad "simultaneously for all " R>=1 .        quad (2)
$
The constants $C$ are absolute and may increase. Theorem 1
takes $a_i=0$, $h_i=q_i$ and $R=1$.

In particular, at any $0<epsilon<=1$ use
$a_i=(1-epsilon)q_i$, $h_i=epsilon q_i$. For at least three
quarters of the list the factors $1+epsilon (b_i-1)$ give
(1) with an extra factor $(1+log(1/epsilon))^8$ and the same
order condition. The successful subset can depend on
$epsilon$. If the paths of sites and initial strengths
are constant, we can instead use $epsilon$ as the path
parameter to control the whole line at once.

#pagebreak()
= Orders along a path

We first prove the order condition with probability one
for $b$ uniform on $[1,2]^n$. It suffices to treat $T_R$
for each positive integer $R$. Use the interval and singleton
charts from pages twelve and thirteen of the #ma.
Whenever the chart has $k>=2$ spatial coordinates the
full spacetime derivative of the $k$ field equations
has rank $k$ at every solution, almost surely. At a singleton
use just the spatial derivative. If $D_x F_b=0$, all
$k$ spatial columns vanish, leaving at most one time column.
This is impossible. Thus any isolated zero of order at least
two has collinear active sites, and lies on their line.

For the line write $x=p_o+W y$, $p_i=p_o+W y_i$ for active
sites. The scalar equation $W^T F_b=0$ has coefficients
of $b_i$ equal to
$
                  m_i=frac(h_i (y-y_i),norm(W) abs(y-y_i)^3).
$
Appending its first two derivatives in $y$ gives columns
$
              m_i (1,-2/(y-y_i),6/(y-y_i)^2)^T .
$
At three or more distinct active locations the rank is
three by Vandermonde, exceeding the number of variables
$(y,s)$. Almost surely there is no such solution. Indeed
solve for any three parameters with nonzero minor, fix
the others, and use Sard's theorem for the image of the
one or two variables. At most finitely many choices of
charts and minors occur. At two locations the first two
rows already force both combined strengths to vanish.
At one location there is no isolated zero either.

A zero of order at least three would satisfy all three
equations, proving the assertion. Neither high spatial
derivatives of trajectories nor uniform bounds on the
radii of Taylor expansions were needed.

#pagebreak()
= Recovering just the positive sheet

Let $w$ stand for the list of all polynomial coefficients
of the paths. Its length is at most $5n(D+1)$. We use
bounds
$
                   K=2^(C n) (D+1)^C .                      quad (3)
$
Fixed powers and products of these bounds are allowed
by changing $C$. In particular we will keep the exponent
of $D+1$ independent of $n$.

In the variables $(w,b,s,x)$ let $Q_i=norm(x-p_i)^2$ and
assume all $Q_i>0$. After multiplication by positive
products of powers of $Q_i$, the field, its first two
spatial derivatives and the determinant of its spatial
derivative have polynomial entries in these variables and
$r_i=sqrt(Q_i)$ of degrees at most $(n D)^C$. For example
replace $r_i^(-3)$ by $r_i/Q_i^2$.

To test the sign of such a polynomial $G$ use the real
algebra
$
      AA=RR[r_1,...,r_n] slash (r_i^2-Q_i:1<=i<=n)
$
with basis $r_U=product_(i in U) r_i$ for subsets $U$.
Regard the $Q_i$ as evaluated at the given input.
For each $U$ take the signature $sigma_U$ of the real
symmetric form on $AA$
$
                (f,g) mapsto "Tr"(G r_U f g),
$
where the trace is of multiplication in this algebra.
Evaluation on all choices of signs identifies $AA$ with
a product of $2^n$ real fields by univariate interpolation
in each variable. In those coordinates the form is
diagonal with entries $G r_U$. Consequently
$
     2^(-n) sum_U sigma_U
                ="sign" G(sqrt(Q_1),...,sqrt(Q_n)).          quad (4)
$
Indeed the sum of the characters $product_(i in U) eta_i$
over $U$ is zero at each sign word $eta$ except the
all-positive one.

#pagebreak()
= Polynomial tests for exact counts

Each entry of each form in the displayed basis is polynomial
in $(w,b,s,x)$ of degree at most $(n D)^C$. Reduce products
by $r_i^2=Q_i$ and take $2^n$ times the constant coefficient
for trace. Characteristic polynomial coefficients then
have degrees at most (3). Their signs determine the
signature. Indeed remove any power of the variable, and
use Descartes' rule with both signs of the variable. For
a real-rooted polynomial the two bounds are exact. Their
sum is at most the degree since a gap of odd length in
the nonzero coefficients contributes one to the sum,
and an even gap contributes at most two. All roots here
are real by symmetry.

Thus all required tests use at most (3) polynomials of
degrees at most (3), even with all forms included.
Only signs matter. We need no bound on the length of
a Boolean formula in those signs.

Use these tests to describe the off-site zeros. To mark
those isolated in a time slice, impose the existence
of $rho>0$ such that for every $y in RR^3$ with
$0<norm(y-x)<rho$ the off-site zero predicate fails
at $(s,y)$. Also mark singular isolated zeros and failures
of the order condition. An isolated zero violates the
condition if its first two spatial derivatives vanish,
or if its first derivative vanishes and three active
sites are noncollinear. Use $h_i!=0$ for activity.
All these are polynomial sign tests with the stated
fixed number of extra variables. Include membership in
$T_R$ and $T_infinity$. The latter requires just
$h_i=0 ==> a_i=0$ for all labels.

#pagebreak()
= Projection with the time variable last

Apply the projection construction on pages four and
five of #sl, eliminating the isolation variables first,
then the three spatial coordinates, finally time.
Keep $(w,b,R)$ as free variables. Include all the
tests together. At each of the bounded number of steps
the number of polynomials and their degrees increase by
at most a fixed power, so (3) still applies.

We detail why no quantifier per counted point is needed.
Over a connected realization of the projected signs, the
real roots at the next step give ordered continuous
sections. They and the open strips between them, with
the unbounded strips included, project onto the whole
base and have fixed signs. Degrees, distinct root counts
and coincidences are fixed by the projection tests.
Lifting successively gives at most (3) pieces above each
base point. This construction takes place only in the
fixed number of eliminated variables. Evaluating the
quantifiers in the isolation test gives fixed markings
on the pieces in $(s,x)$.

At fixed parameters and time, a marked spatial piece
for isolated points uses only sections. A strip in any
spatial coordinate would give uncountably many such
points, impossible for a discrete subset of $RR^3$.
Thus the count is the number of marked spatial pieces,
constant over each time piece. In particular all of the
following are fixed over the connected base.
+ The ordered list of counts on intervals and singletons,
  both before and after restriction to $T_R$.
+ The total number of singular isolated points on $T_R$
  and on $T_infinity$, allowing infinity. A nonempty
  singular marking on any retained open time interval
  gives infinity.
+ Whether the order condition fails on $T_infinity$.

#pagebreak()
= Consequences for the exceptional event

Compute total variation by summing the absolute jumps
in the ordered list, retaining the values on singleton
pieces. Every increasing finite sample is bounded by
this sum and one point per piece attains it. Hence
$J_b (R)$ is constant on each connected realization of
the projected signs. Whenever finite it is at most (3),
by the number of pieces. The same bound holds for the
singular count on $T_infinity$ when finite.

For a uniform direction in $[1,2]^n$, the singular count
on $T_infinity$ is finite almost surely. Indeed if there are
infinitely many singular isolated points, some nonempty
open time interval has at least one at each time.
This follows by projection, since each slice count is
finite. Choose a smaller closed interval of positive
length avoiding all zeros of the nonidentically zero
$h_i$. On it the quotients $a_i/h_i$ for those labels
are bounded. The interval lies in some $T_R$ for
positive integer $R$, contrary almost surely to the
#ma and the countable union bound.

For each fixed $w$ we have proved that failure of the
order condition or infinitude of the last count lies in
a null event $E_w$. Use a common integer $K$ as in (3)
bounding all finite $J_b (R)$, the polynomial list sizes
and their degrees. For an integer $l>=1$, define a bad
event $B_w$ as the union of $E_w$ and the tests
$
        J_b (2^m) > (n D)^A (1+l+m)^8
                     quad (m=0,1,...,K),                    quad (5)
$
with a sufficiently large absolute $A$. The event is
constant on each connected realization in $(w,b)$ of
the signs of at most $K^C$ polynomials of degrees at most
$K^C$. Pool the projection lists for the displayed
values of $R$. Their coefficient sizes play no role.

#pagebreak()
= A small box cannot be entirely bad

For any nested time sets $T subset T'$ with $T$ a union
of at most $P$ intervals or points and any nonnegative
function $f$ on $T'$, extend both restrictions by zero.
Then
$
    TV(bold(1)_T f)<=TV(bold(1)_(T') f)+2 P sup_(T') f .     quad (6)
$
This follows from the product rule for successive
differences and $TV(bold(1)_T)<=2P$. Each $T_R$ uses at
most $(n D)^C$ pieces, by the roots of $R^2 h_i^2-a_i^2$,
discarding identically zero tests.

Take any subcube of $[1,2]^n$ with side $2^(-l)$ and
lower corner $u$. Write $b=u-bold(1)+b'$ with $b'$ uniform
in $[1,1+2^(-l)]^n$. Use the #ma with the same $h_i$,
new centers $a_i+(u_i-1)h_i$ and threshold $R+1$. Its
time set contains $T_R$. The suprema and singular counts
on the smaller set can only decrease. Apply (6) to
variation. We obtain on this cube
$
                 EE J_b (2^m)<=(n D)^C (1+l+m)^8 .
$
In particular each test (5) fails somewhere in the
interior of the cube when $A$ is sufficiently large.

Fix $w$ and discard identically zero polynomials in $b$
from the pooled tests. If none of the remaining polynomials
vanishes in the cube interior, all the separate tests are
constant there. Each is therefore false, as is $E_w$
by its nullity. It follows that every such cube has
interior disjoint from $B_w$. This uses the separate
constancy of the tests. A collection of small probabilities
alone could have a large union.

#pagebreak()
= Boundary cubes in varying dimension

Put $N=2^l$. Translate a mesh of side $1/N$ by a generic
vector in $(0,1/N)^n$. No vertex in the unit box lies
on a zero set of the remaining polynomials. Discard
the boundary cubes of the unit box $[1,2]^n$ at total
volume cost at most $2n/N$.

For a single polynomial of degree $d>=1$, the number of
remaining closed cubes meeting its zero set is at most
$
       sum_(j=1)^n binom(n,j) (2N)^(n-j) 2^(n-j) (C d)^j.   quad (7)
$
Indeed choose a face of smallest dimension meeting the
zero set, allowing the cube itself. Its dimension $j$
is positive. In the affine coordinate plane of this
face a connected component of the polynomial zero set
is contained in the relative interior of the face,
since its boundary is avoided. For each choice of $j$
free coordinates there are at most $(2N)^(n-j)$ such
planes. On each plane there are at most $(C d)^j$
components by (4) of #sl, and distinct relative face
interiors are disjoint. Each face borders at most
$2^(n-j)$ cubes. This proves (7).

After division by $N^n$, (7) is at most $C^n d/N$
when $N>=d$. Summing over the lists, and using the
trivial probability bound for smaller $N$, gives
$
                Pr(B_w)<=K^C 2^(-l).                        quad (8)
$
Grid boundaries have zero volume. For example, with
$l>=C'(n+log(D+1))$ this gives a tail decreasing
exponentially in $l$. The cost $C^n$ in this step is
inside the bound (3). A factor $D^n$ would affect
the claimed bit count.

#pagebreak()
= A product grid and all real thresholds

Take the product of the $N$ ordinary cell centers per
coordinate in $[1,2]$. For the uniform measure on this
finite grid, (8) still holds after increasing $C$.
Replace one continuous coordinate at a time by the
grid measure. At any fixed remaining coordinates,
including grid values, discard the polynomial tests
identically zero along that line. The others have at
most $K^C$ roots altogether. Membership is constant
between the roots by connectedness. Only cells touching
a root or endpoint can contribute discrepancy, at most
$K^C/N$ in total per coordinate. This includes isolated
points lying exactly at grid centers.

Off $B_w$ all the bounds in (5) hold with the weak
reverse inequality. For integer $m>K$ they hold as
well since the singular count on $T_infinity$ is
finite and the finite bound on $J_b$ applies. Round
$R$ up to the next power of two and use (6) again.
For every direction outside $B_w$ we have
$
        J_b (R)<=(n D)^C (1+l+log R)^8 quad (R>=1),          quad (9)
$
and the order condition. This also proves a continuous
probability estimate simultaneous in $R$, by (8).

Choose $l=ceil(L (n+log(D+1)))$ with $L$ a sufficiently
large absolute constant. Then $1+l$ in (9) is absorbed
into an absolute power of $n D$. We obtain (2) on this
grid outside a set of probability at most $exp(-a)$,
where we may take $a=l/4$. The next step uses this small
failure probability to replace the whole grid by a
single short list independent of $w$.

#pagebreak()
= Sampling the list

For any $r$ grid points, the number of different membership
patterns in $B_w$ as $w$ varies is at most
$
                     (K^C r)^(C n D).                       quad (10)
$
Substitute each point into the pooled tests for (5) and
$E_w$. This gives at most $K^C r$ polynomials of degrees
at most $K^C$ in at most $5n(D+1)$ variables. On any
connected realization of their signs all membership
decisions are fixed. Apply (4) of #sl.

For completeness take $M=ceil(C_0 n D)$ independent grid
samples. Add independent samples up to $r=ceil(M e^(a/2))$.
If some $B_w$ hits at least $M/4$ original samples, select
one such subset of the finite grid. With conditional
probability at least a half it misses all added samples,
since $r e^(-a)<=1/2$ for large enough $L$. Permuting
the $r$ samples uniformly preserves their law. For each
pattern on these samples with at least $M/4$ hits, the
probability all its hits are in the first $M$ positions
is at most $(M/r)^(M/4)$ by sampling without replacement.
Thus the original probability of a failure for some
input is at most
$
                    2 (K^C r)^(C n D) (M/r)^(M/4).
$
Choose $C_0$ sufficiently large, then $L$ large. Indeed
$log(K^C r)<=2a$ with these choices and
$log(r/M)>=a/2$. The last display is less than one.
This proves Theorem 2, counting list positions throughout.
The dyadic midpoints cost at most $l+1$ fractional bits.

The construction is by existence. It does not require
testing over all real values of the input when using the
bound, and gives no efficient search algorithm for a list.

#pagebreak()
= Four signed sites per prescribed failure

Here is a lower bound with no restriction on the precision
of the list. Take any $g=floor(n/4)$ strictly positive
multiplier vectors of length $n$. We will arrange distinct
collinear sites and signed strengths so that each vector
gives an isolated zero of order three at its own center.

Space $g$ centers far apart on a common axis. Give each
center a group of four sites at axial displacements
$a=1,2,3,4$. Put any extra sites farther away, with fixed
nonzero strengths. At center $j$ impose vanishing of the
first three nonconstant axial potential coefficients after
applying multiplier vector $j$ to the *whole* array.
These equations are linear in the initial strengths.

In the limit of infinite separation the system is block
diagonal. For one block the coefficient of axial degree
$d>=1$ after absorbing that vector's positive factors has
row $(a^(-d-1))_(a=1,...,4)$. The rows through degree
three have every three-column minor nonzero by Vandermonde.
The fourth row completes an invertible matrix. Choose one
fixed kernel vector of the first three rows per block,
all entries nonzero. Divide each entry by its assigned
multiplier. Fix the fourth initial strength at this value
and solve the square system for the other three per group.

For sufficiently large finite separation the system is
invertible and the solution is arbitrarily close to the
limiting one, by continuity of matrix inversion. In
particular the fourth axial coefficient remains nonzero
at every assigned center. The signs of the initial
strengths may be fixed independently of the multipliers
by consistently choosing the limiting kernel vectors.

#pagebreak()
= Isolation and time interpolation

Each homogeneous potential term is harmonic and invariant
under axial rotations. Such a term is determined by its
axial coefficient, by the recurrence from the Laplace
equation in powers of the squared horizontal radius.
Equivalently use the Legendre expansion in the #ord.
Thus the first nonconstant term has degree four and is a
nonzero multiple of
$
           8 z^4-24 z^2 r^2+3 r^4, quad r^2=x^2+y^2 .
$
Its gradient has no zero on the real unit sphere. For
$r z!=0$ the radial derivative requires $r^2=4 z^2$
and the vertical derivative requires $2 z^2=3 r^2$,
which are incompatible. If $r z=0$ the other derivative
is nonzero there. The leading field term therefore has
norm bounded below on the sphere, proving isolation and
order three.

Now prescribe up to $g (D+1)$ vectors. Divide the list
into batches of $g$ and pad any short batch by arbitrary
positive vectors. Use the same groups and centers for
all batches. A single large separation works because
there are finitely many systems. Assign distinct real
times to the batches and interpolate the solved initial
strengths of each label by a polynomial of degree at
most $D$. Each listed vector has its prescribed failure.
This proves the first lower bound.

If strengths must stay nonzero with fixed signs on the
whole time axis, use $floor(D/2)+1$ batches instead.
With $L_j$ the Lagrange basis for the batch times, use
$s mapsto sum_j q_(i j) L_j (s)^2$ for the initial
strength of label $i$, where $q_(i j)$ are the solved
values. These squares never vanish simultaneously and
the signs are fixed. The degree is at most $D$.

#pagebreak()
= Positive strengths

We give the corresponding obstruction to the noncollinear
order condition. For $n>=9$ take
$
                    floor(n/9) (floor(D/2)+1)
$
arbitrary strictly positive vectors. Use batches of
$floor(n/9)$, and use the nine-site groups on pages
fifteen and sixteen of #sl. We recall the features
needed for interpolation.

At each center the group consists of two horizontal
squares on the unit sphere at heights $1/2,-1/2$ rotated
by $pi/4$ relative to each other, and the north pole.
The effective strengths three per upper vertex, five per
lower vertex and four at the pole annihilate the dipole
and traceless quadratic moment. The eight moment rows
have rank eight. The cubic term is a nonzero multiple
of $2 z^3-3 z r^2$ in the notation of page thirteen,
whose gradient has no zero on the unit sphere. These
calculations are given in the cited construction.

Divide by the prescribed positive factors, fix one
entry leaving an invertible block, and solve at large
separation exactly as on page twelve with eight linear
conditions per group. The solutions remain positive
and the nonvanishing of the leading field on the sphere
persists by compactness. The same sites and sufficiently
large separation work for every batch. Interpolate by
the squared Lagrange formula on page thirteen to keep
all strengths strictly positive at all real times.
The sites are noncollinear throughout, but every vector
has an isolated zero of order two at some time.

For $n>=4$ the list length in Theorem 1 is therefore
optimal up to absolute factors for the joint conclusion. These
examples force a failure of the order condition. They
do not produce a large number of isolated equilibria.

#pagebreak()
= What would transfer to a maximum?

For a fixed array use the path $q_i (1+s(b_i-1))$
on $-1<=s<=1$. By Theorem 2 at least three quarters
of a list of $O(n)$ directions satisfy
$
         Z_b (s)<=(C n)^C (1+log(1/abs(s)))^8
                         quad (0<abs(s)<=1).                 quad (11)
$
Indeed take $h_i=s q_i$ and $a_i=(1-s) q_i$ with
$D=1$, using $R=1+1/abs(s)$. This applies at each
individual nonzero parameter, including singular times.
The #sl gives a sharper integral estimate and a sharper
threshold outside short intervals. Here there are no
additional exceptional intervals.

In particular if the count is at least $M$ at any such
parameter on a successful line, then
$
             abs(s)<=exp(1-M^(1/8)/(C n)^C).
$
Retaining a fixed fraction of an unrestricted maximum
somewhere with $abs(s)>=exp(-exp(o(n)))$ on one of
these lines for maximizers at each $n$ would therefore
suffice for a subexponential count. Replacing the inner
exponential by a polynomial would give a polynomial
count. The estimate does not show such retention. Even
for a regular maximizing array, persistence on an open
neighborhood of the original parameter gives no lower
bound on the length of that neighborhood.

Thus the distinction between the moving and the
unperturbed problems persists even with a linear list,
a bound on all the changes along each successful line
away from zero, and control of the spatial orders.
