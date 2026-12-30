#set document(title: "Clearance on tilted slices near a pair of Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let pw = link("maxwell-pair-windings.typ")[pair winding proof]
#let pc = link("maxwell-packet-curves.typ")[one-variable packet theorem]
#let nr = link("maxwell-null-restoration.typ")[null line theorem]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair theorem]
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let dc = link("maxwell-deep-cone.typ")[deep cone proof]
#let grad = math.nabla
#let ii = math.upright("i")
#let card = math.op("card")
#let diam = math.op("diam")
#let dist = math.op("dist")
#let deg = math.op("deg")
#let pr = math.op("Pr")
#let Gram = math.op("Gram")
#let pt = math.partial

= Two contacts at arbitrary strength depths

In the #pw a planar Brownian motion makes
trials at marked points while two Coulomb
distance squares stay small. A potential must
keep almost the same value and have almost
zero derivatives. After fixing the parameter
of the trial endpoint there are still two
complex variables in which to search for such
a witness.

We bound the number of successful sign words
by a polynomial in the site count, independently
of the strength ratios. The site columns have
inverse polynomial margins. The new step is
to tilt the complex coordinate that carries
Brownian motion. This gives a finite map of
controlled degree for two derivatives, at
every sufficiently fine precision. It works
even if a charge is much smaller than the
precision used to construct the map.

Thus at $n$ sites the two logarithmic distance
depths need only exceed $C log^9 (n+2)$ for
a test with any prescribed inverse polynomial
failure probability. The number of outputs
is $exp(O(log^3 (n+2)))$. Strength depth still
enters the precision required of the *field*.

The results are on paper. They apply as long
as both distances stay small. We do not assume
that all motions escape before either distance
leaves that range.

#pagebreak()
= Configuration and field

Fix $A>=1$, $n>=4$, $N=n+2$ and $ell=log N$.
Take real sites $p_l$ in the ball of radius two
in three dimensions, with every four distinct
columns among
$
              (1,p_l,norm(p_l)^2), quad (0,0,1)
$
of least singular value at least $N^(-A)$.
Use complex strengths with
$
    0<abs(q_l)<=abs(q_1)=1, quad D_l=-log abs(q_l).
$
Use bilinear dot and cross products and
Hermitian norms. For $z in CC^3$ put
$
 b_l=p_l-p_1, quad c_l=norm(b_l)^2, quad u=z dot z, \
 G_l=1-2b_l dot z+c_l u=w_l^2 !=0, quad w_1=1, \
 C_l=(z-u b_l,z times b_l), quad d_l=-log abs(G_l), \
                         H=sum_l q_l C_l/w_l^3 .
$
The graph over $z$ with the indicated roots
is smooth. At $norm(H)<=3$ we use
$
                 norm(z)+abs(u)+max_l abs(G_l)<=n^C           quad (1)
$
from the #pa, as on page two of the #pw.
Constants $C$ can increase and $c>0$ can
decrease. Unless specified they depend only
on $A$. Polynomial means at most $n^C$.
All estimates are for sufficiently large $n$
in terms of the fixed parameters.

Fix two distinct labels $i,j$ other than $1$.
All other labels will be called exterior.

#pagebreak()
= Winding result

Fix a failure exponent $B>=1$ and any $M>=N$.
Take
$
            k=ceil(C_0 log M), quad K=C_1 k^8 ell ,           quad (2)
$
with sufficiently large constants after $A,B$.
Take any $D>=0$. Require that for each label
$l!=1,i,j$ either
$
            D_l<=D quad "or" quad D_l>=D+20K .
$
Test the labels in the first class. The two
strengths at $i,j$ are arbitrary. Impose
$
             d_i,d_j>=K, quad norm(H)<=e^(-D-20K) .           quad (3)
$
A packet here specifies an open half-plane
through zero for each tested root. Half-open
choices including just the counterclockwise
starting ray are also allowed.

*Theorem.* Start in a prescribed packet and
use either motion on the next page. Except
for probability at most $M^(-B)$ the endpoint
is in a common list of
$
                        exp(C_B ell^2 log M)                  quad (4)
$
angular packets for the tested roots. Each
gives a central direction per root with
angular tolerance $pi/8$. The list can be
chosen for all starts in the input packet and
all the motions with these data.

One may always use $D=max_l D_l$ to test
all exterior labels. The two remaining roots
can then be included at constant cost by
subdividing the circle. More generally roots
beyond the gap may be present on the graph
without being tested.

#pagebreak()
= Motions and a consequence

As in the #pw use either of the following.

+ Take harmonic measure at exit from a compact
  bordered Riemann surface with piecewise smooth
  boundary mapped holomorphically into the graph
  on a neighborhood of its closure. Require
  (3) throughout the surface.
+ Run a finite chain of analytic disks with
  closed images satisfying (3), each map
  holomorphic past the closed parameter disk.
  Run planar Brownian motion from the center
  to the boundary and use its disk image.
  Continue from this point or stop, allowing
  measurable adaptive choices and any fixed
  finite upper bound on the number of steps.

On any open part of the graph satisfying
(3), each input packet consequently has a
plurisubharmonic test $0<=h<=1$ with
$
   h>=1-M^(-B) quad "on the input packet"
$
and zero off (4) with angles enlarged to
$pi/6$. Indeed take a continuous payoff
between zero and one, one in (4) and zero
outside the enlarged list. Iterate the
infimum of boundary averages over disks
centered at the point. By pages thirty and
thirty-one of the #pw the decreasing limit
is plurisubharmonic and has the stated lower
bound. That proof uses translations in $z$,
continuing the nonzero roots by the ratios
near one. The payoff can ignore untested
roots.

In (4) the subscript on $C_B$ allows dependence
also on $B$. For $k>n$ the result follows
by recording every root, so we can work with
$k<=n$.

#pagebreak()
= Why tilt the parameter

Near the two contacts the coordinates can be
taken as an angular variable $t$ and
$
                     xi=G_i, quad eta=G_j .
$
We will instead hold
$
                  T=t+alpha xi+beta eta                      quad (5)
$
fixed, with two bounded complex constants.
The change in the projected motion is tiny,
and the new variable is still holomorphic.

Suppose both tangential derivatives of the
potential on this slice are very small.
We can treat two cases.

+ If the derivative across slices has appreciable
  modulus, then the two tilts are almost determined
  by the point. The incidence has complex dimension
  three in a space with three sampled parameters
  $alpha,beta,T$.
+ Otherwise all three derivatives are small.
  Away from extremely deep poles we detect two
  independent equations by null lines. This puts
  the point very close to an algebraic curve
  in the three variables. Now one sampled
  parameter $T$ suffices. At extremely deep
  poles we instead use a one-variable estimate.

In each incidence estimate a large algebraic
degree is affordable because we only exclude
long connected sets. Once there is no escape
to the transverse boundary, we prove a
*polynomial* degree bound by Taylor approximation
at a single polynomial log precision. At finer
levels the holomorphic maps themselves can be
used with this same degree.


#pagebreak()
= The conic

For $l!=1$ put $h_l=b_l/c_l$. Include $h_*=0$,
$c_*=1$, $G_*=u$. Then
$G_l=c_l (z-h_l) dot (z-h_l)$ for these labels.
The $h_l$ have polynomial size and the gaps and
triangle areas have polynomial inverses. This
follows by translation and inversion of the
columns as on page fourteen of the #pw.

Take a real orthonormal frame with
$
  h=(h_i+h_j)/2, quad h_i=h+a e_3, quad a>0 .
$
Write $z=h+sum_m x'_m e_m$ and
$
          t=x'_1+ii x'_2, quad t'=x'_1-ii x'_2 .
$
By the two distance equations,
$
 x'_3=frac(eta/c_j-xi/c_i,4a), quad
         t t'=frac(xi/c_i+eta/c_j,2)-a^2-(x'_3)^2 .          quad (6)
$
On (3), both $t,t'$ have polynomial bounds
and polynomial inverse bounds by (1), (2).
Thus $T$ has these properties for any
$abs(alpha),abs(beta)<=1$.

At $xi=eta=0$ write $A_l (t)=G_l$.
Use $A_1=1$. For $l!=1,i,j$ including $*$,
write $h_l-h=sum_m y_m e_m$, $d=y_1+ii y_2$.
Then
$
       frac(A_l (t),c_l)=norm(h_l-h)^2-a^2-overline(d)t
                                            +frac(a^2 d,t).
                                                               quad (7)
$
The triangle bounds give $abs(d)>=n^(-C)$.

#pagebreak()
= Circles of trials

By pages fifteen and sixteen of the #pw
the two roots of every quadratic $t A_l (t)$
in (7) are simple with polynomial bounds on
sizes, inverse sizes and inverse gaps. This
includes gaps across labels. The discriminant
after dividing by $c_l$ is
$
       (norm(h_l-h)^2-a^2)^2+4a^2 abs(d)^2 .
$
For different labels one uses exclusion of
four small squares by the site columns.
The leading coefficients have polynomial
inverse bounds too.

Call these roots marks except for those of
$*$. Fix $r=n^(-C_2)$ small enough that
the marks have disjoint disks of radius
$100r$ staying at least $100r$ from zero
and the two roots for $*$. Use a trial
circle
$
                   abs(T-gamma)=theta r , quad 2<=theta<=3   quad (8)
$
at a mark $gamma$. We will choose $theta$
and the tilts once for all marks and signs.

On all the trial annuli $A_l (T)$ for exterior
$l$ and for $*$ are bounded with bounded
reciprocals in polynomial units. In (6)
replace $t$ by $T-alpha xi-beta eta$.
Then throughout a bidisk of sufficiently
small inverse polynomial radius in $xi,eta$,
all $G_l$ for these same labels remain within
relative error $1/100$ of $A_l (T)$, with
polynomial derivative bounds. This holds
also for the root functions with either
choice at zero, in particular for $sqrt(u)$.

#pagebreak()
= The tangential pair

Fix signs for the exterior roots and a branch
of $sqrt(u)$ from zero in this bidisk. Put
$
         w=(w_i,w_j), quad xi=w_i^2, quad eta=w_j^2, \
            V=sqrt(u) sum_l frac(q_l,w_l) .
$
The value $V$ is meromorphic with poles on
the two axes. Use $A_x,A_y,A_t$ for the
derivatives of $V$ in $xi,eta,t$ respectively,
off the axes, *before* the tilt. Define
$
         Q=(A_x-alpha A_t, A_y-beta A_t) .                    quad (9)
$
Thus on a slice of fixed $T$ we have
$dif V=Q_1 dif xi+Q_2 dif eta$. We use
the maximum norm on pairs and bidisks.

Fix $r_c=n^(-C_3)$ sufficiently small after
the geometric bounds, decreasing it further
below. On $norm(w)<=4r_c$ all three derivatives
are sums of holomorphic functions of $xi,eta$
times the entries of
$
              (1,q_i/w_i^3,q_j/w_j^3) .
$
These functions are polynomially bounded on
a larger bidisk, uniformly in the choices.
For the last two entries in $Q$ the two
coefficient columns equal those of
$-sqrt(u) I/2$ up to
$O(n^C norm(w)^2)$, since differentiating
the prefactor adds terms with $xi,eta$.
Consequently
$
  norm(Q)<=1 quad ==> quad
             abs(q_i/w_i^3)+abs(q_j/w_j^3)<=n^C .             quad (10)
$
In particular for fixed data the indicated
sublevel stays away from both axes.

#pagebreak()
= Clearance statement

There are a fixed polynomial $P=n^C$,
$P>=n^20$, and choices
$
                abs(alpha),abs(beta)<=1, quad 2<=theta<=3
$
such that on each circle (8) the following
statement holds outside normalized arc
measure $e^(-n^2)$. It holds there for all
exterior signs and either auxiliary branch
simultaneously.

*Clearance theorem.* In $norm(w)<r_c$ off
the axes, every component of
$
                         norm(Q)<e^(-P)                      quad (11)
$
has diameter at most $e^(-n^12)$. Each such
component meeting $norm(w)<=r_c/4$ maps
properly and finitely by $Q$ onto the target
bidisk in (11). The sum of their degrees is
polynomial for each fixed set of signs.

The constants including the polynomial powers
depend only on $A$. In particular the choices
of $C_0,C_1$ in (2) need not enter. A parameter
choice and a set of exceptional angles may
depend on the array. The angular conclusion
on a circle concerns the trial endpoint,
without any assumption of uniform geometry
at all points of an actual motion.

We first prepare the null direction test for
the case of a small $A_t$. Next we select
parameters by averaging, then prove the
degree bound. If there are no marks there
are no trials to consider.

#pagebreak()
= Avoiding a finite set of planes

For every pair of distinct inverted sites
$h_l,h_s$ including $h_*$ consider the
degeneracy
$
    ((z-h_l) times (z-h_s)) dot
                  ((z-h_l) times (z-h_s))=0 .              quad (12)
$
Its left side is the squared length of the
real gap times the product of two affine
linear forms. Indeed in a real orthonormal
frame with one axis along the gap, take
the two perpendicular coordinates of
$z-h_l$ and form their sum and difference
with the second multiplied by $ii$. The
resulting normals are null, with real and
imaginary parts orthonormal.

On the pair conic in (6) a factor restricted
to the parameter has the form
$u_1 t+u_0+u_(-1)/t$ with polynomial
coefficients and
$
                   max(abs(u_1),abs(u_(-1)))>=n^(-C).
$
The normal has projection of norm at least
one to the complex span of $e_1,e_2$.
Now use $t'=-a^2/t$ and the gap bound.
Thus neither null plane can contain this
conic.

After excluding disks of sufficiently small
inverse polynomial radius about the zeros
of these Laurent polynomials, all the
products in (12) have polynomial inverse
bounds on the trial annuli. Indeed multiply
by $t$ and factor the polynomial. Normalize
each root factor by the larger of one and
the modulus of its zero. The remaining
constant has an inverse polynomial bound
by the coefficient estimate, and each
normalized factor does too away from its
root in this bounded range.

#pagebreak()
= Slopes of a null line

Exclude the corresponding radii from
$[2,3]$ in (8) for every mark. Their total
length is less than $1/10$ by taking the
excluded disks small enough, since we have
only polynomially many tests and $r$ is fixed.
Restrict $theta$ to the remaining set.
Decrease $r_c$ so the lower bounds persist
at all positions of page eight by (6).
They also persist in small neighborhoods
of the trial circles in $T$ of inverse
polynomial width after fixing the bounds.

In ordinary coordinates centered at $p_1$ put
$
 x=z/u, quad d'_l=x-b_l, quad
 R_l=d'_l dot d'_l=G_l/u, quad a_l=d'_l/R_l .
$
These formulas are used off the axes. The
change $z arrow.r x$ and its inverse have
polynomial derivative bounds. For every
unit null $v$ the slopes
$
                           s_l=2 v dot a_l
$
determine the powers of
$R_l (1+s_l tau)$ along $x+tau v$.
Use the complex orthogonal reflection
$R=I-2z z^top/u$. It and its inverse have
polynomial norms. Then
$
    a_1=z, quad
    a_l-a_1=frac(u c_l,G_l) R(z-h_l) quad(l!=1).              quad (13)
$
Hence for some fixed $C_4$, at most one
$l!=1$ has $abs(s_l-s_1)<=n^(-C_4)$.
Otherwise $R v$ is almost orthogonal to
two vectors from (12), because $abs(G_l)$
is bounded above in polynomial units.

#pagebreak()
= Handling one coincidence

Indeed the cross product of those two
vectors, together with the vectors, forms
a basis with polynomial inverse by (12).
The Gram matrix of the two vectors also has
polynomial inverse. Thus $R v$ would be very
close to a multiple of the cross product.
That multiple must have norm at least
$n^(-C)$ since $norm(R v)>=n^(-C)$.
The nonzero square in (12) contradicts
nullity when $C_4$ is sufficiently large.

Suppose further that
$
        abs(G_i),abs(G_j)>=e^(-J), quad J>=ell .              quad (14)
$
For a fixed sufficiently large $C_5$, if
$abs(s_l-s_1)<=e^(-C_5 J)$ for one $l!=1$
then
$
                    abs(det(v,d'_1,d'_l))>=e^(-C_5 J) .       quad (15)
$
To prove this let $a=z-h_l$, $b=z times h_l$.
By (12) for $h_*,h_l$ the square of $b$ has
polynomial inverse, and $a dot a=G_l/c_l$
has inverse at most $e^(C J)$. The basis
$a,b,b times a$ is orthogonal for the
bilinear form, with all squares having
inverses at most $e^(C J)$. If (15) fails,
both $R v dot a$ and $R v dot b$ are at most
$n^C e^(-C_5 J)$ in modulus by (13) and
$R b=b$. The same nullity argument then
gives a contradiction by increasing $C_5$.
Take it large also for the uniqueness above.


#pagebreak()
= Interpolating the active field

With $r_l=w_l/sqrt(u)$ take the ordinary
holomorphic germ
$
     F(x)=sum_l frac(q_l d'_l,r_l^3),
            quad r_l^2=R_l .
$
It is minus the gradient of the harmonic
potential $V$ in $x$. On a ball of radius
$e^(-C J)$ all radicals continue from their
chosen values by (14). There
$norm(F)<=e^(C J)$. Along any unit null
direction,
$
 v times F(x+tau v)=
    sum_l frac(q_l (v times d'_l),r_l^3)
                             (1+s_l tau)^(-3/2).
$
If a slope is within $e^(-C_5 J)$ of the
anchor slope, except for the anchor itself,
omit its index $l$ temporarily. Apply to the
vector sum the linear functional of dotting
with $d'_l$, which kills this term and
retains an anchor coefficient of modulus at
least $e^(-C J)$ by (15). Otherwise select
one coordinate with the same lower bound
for the anchor. Such a coordinate exists
because $d'_1 dot d'_1=1/u$ has polynomial
inverse, so $d'_1$ cannot be very close to
a multiple of $v$.

Use the polynomial
$
       product_m frac(X-s_m,s_1-s_m)
$
over all remaining non-anchor slopes. Its
coefficient sum in absolute value is at
most $e^(C n J)$ since the denominators
are separated from zero and
$abs(s_m)<=e^(C J)$. It kills their moments
and has value one at the anchor.

#pagebreak()
= A transverse jet

The moment of order $a$ is obtained from
the coefficient of $tau^a$ by dividing by
$binom(-3/2,a)$, of modulus at least one.
Thus uniformly in all unit null directions,
$
    max_(0<=a<=n) norm([tau^a] F(x+tau v))>=e^(-C n J) .     quad (16)
$
No term in the interpolation required a
lower bound on any other strength.

Apply the plane bound on pages two and
three of the #nr. For detail its input has
$k=n$, and an upper bound $exp(n^C J)$
through the required polynomial jet order
by Cauchy's estimates. It uses harmonicity
in the ordinary coordinates and allows
complex coefficients. We obtain integers
$m,Q_0<=n^C$, $Q_0>=m(m+6)$, and a real
orthonormal two-frame $E$ such that the
coefficient matrix through degree $Q_0$ in
the two variables $y$, with columns for
$
            y^gamma F_l (x+E y), quad abs(gamma)<=Q_0 ,
$
has a minor of size $binom(Q_0+2,2)-m$
of modulus at least $exp(-n^C J)$. In this
matrix $l$ indexes field components.
The frame may vary with the center and
the signs.

This gives a quantitative curve approximation
by the #tp. We describe the resulting cover
and its degree. In using (14) we will have
$J$ a fixed polynomial. For now the
dependence on this parameter is displayed.

#pagebreak()
= Local cylinders and a global list

At each such center use the frame and a
third axis for coordinates centered there.
By (2) through (5) of the #tp there is
a pair $g$ of polynomial combinations of
the entries of $F$, with multipliers of
degrees $n^C$ and coefficients of modulus
at most one. On a cylinder with radii
at least $exp(-n^C J)$, it has finite
transverse fibers over zero, with no
boundary zeros. Its common zero set $Z_0$
in the cylinder satisfies
$
  norm(g)>=exp(-n^C J) min(1,dist(dot,Z_0))^(n^C)            quad (17)
$
inside, with unit distance factor for an
empty set. Indeed take the theorem with
one center, its integer parameter a polynomial
bounding $Q_0$ and its log cost a sufficiently
large $n^C J$. Its estimate with distance
in a fiber gives (17). The chart can be
taken small enough that all earlier analytic
bounds and continuations hold throughout.
The multipliers are polynomially bounded
on it by the use of centered coordinates.

There is a list of at most $exp(n^C J)$
such cylinders covering all the tested
ordinary points with their choices of signs,
inside the half-sized cylinders. Use a grid
of sufficiently fine mesh $exp(-n^C J)$ in
the polynomial range of $x$. In each occupied
cell take a representative for each choice of
the germs there. At most $2^n$ lists occur
by continuation on a common neighborhood
from any representative using the distance
clearances. These cylinders may be chosen
using the geometric region alone and all
signs, before the tilts and trial endpoints.

#pagebreak()
= Algebraic curves for small full gradients

In the interior of each cylinder the common
zero set is empty or pure one-dimensional.
There are two equations in three variables,
and the fibers over the last coordinate are
finite. It lies in algebraic curves of total
degree at most $exp(n^C)$ for that cylinder,
also after mapping back to $(t,w_i,w_j)$.
Indeed impose the ordinary radical equations,
their inverse variables and the two polynomial
combinations, then use
$
   z=x/(x dot x), quad
   w_i=r_i/r_1, quad w_j=r_j/r_1
$
and the formula for $t$ in (6). The bounded
nonzero denominators can be inverted by more
equations. These give only $O(n)$ equations
in $O(n)$ variables of polynomial degree.
Locally they describe the given analytic
branches of dimension one. Use the affine
Bézout bound on their components, then
projection and algebraic closure. Degree does
not increase under linear projection, by
intersecting with generic linear slices,
cutting any excess fiber dimensions too.
We include possible point images.

In particular for any sufficiently large
power $P$ after $J$, the set of points of (14)
in our geometric region with
$
                      norm(F)<=e^(-P/3)
$
in the $(t,w_i,w_j)$ coordinates lies within
$
                delta=exp(-P/n^C)                           quad (18)
$
of curves and points of total degree
$exp(n^C J)$. Use (17) in the covering
cylinders and enlarge the fixed power in the
denominator of (18) to absorb the
$exp(n^C J)$ Lipschitz costs. Both exponents
here are chosen before $P$.


#pagebreak()
= What happens closer to the axes

We choose $J$ next. Denote the part of $V$
from the exterior by $V^o$. With any choices
of exterior roots and auxiliary branch, put
$
    R_0 (T)=pt_t V^o (T,0,0)
      =frac(dif,dif T) lr((
          sqrt(A_* (T)) sum_(l!=i,j) frac(q_l,sqrt(A_l (T)))
                         )) .                               quad (19)
$
Use $w_1=1$ here. For some fixed $B_0=n^C$,
on each trial circle
$
                     abs(R_0 (T))>=e^(-B_0)
$
outside normalized arc measure $e^(-n^3)$,
simultaneously for all the root choices.

Here are the details. At large modulus of
$T$ the anchor derivative has modulus at
least $n^(-C) abs(T)^(-1/2)$ on every branch
by (7), including its formula for $*$.
The other terms cost at most
$n^C abs(T)^(-2)$ since the square root of
each ratio $frac(A_*,A_l)$ is analytic there in
$1/T$ with polynomial bounds. Thus dominance
holds for sufficiently large polynomial
modulus. No branch is constant, since the
dominant term tends to zero and is nonzero,
and continuation to this region is possible.

On disks with fixed enlargements at small
fractions of the clearance from zero and the
roots in (7), each radical lies in a prescribed
half-plane after choosing its branch. The
#pc gives valence at most $n^C$ for (19).

#pagebreak()
= Excluding small derivative values

Indeed the derivative is a sum of $O(n)$
radical products with rational coefficients
and polynomial total divisor degrees. One
can subtract any constant. By the growth
argument on pages ten and eleven of the #dc,
a holomorphic function of valence $v$ on
a disk has supremum on the half disk at most
$e^(C v)$ times its supremum on the inner
eighth. This follows by Jensen's formula
applied to shifts by constants of modulus
the latter supremum, averaged in argument.

Use a chain of polynomially many overlapping
disks from the dominance region to test disks
of radius comparable with $r$ on (8).
The clearances along a connecting path can
be taken inverse polynomial by detours around
the finitely many separated points. Continue
backwards from each test branch. The growth
bound gives supremum at least $exp(-n^C)$
on the inner eighth of each test disk.

Use a polynomial upper bound there on full
test disks with the stated clearances. After
normalizing, divide out Blaschke factors of
the zeros in relative radius $3/4$. The
quotient has log modulus bounded below by
$-n^C$ in the half disk by Harnack's inequality
and the supremum lower bound. Exclude disks
of relative radius $e^(-n^4)$ at the zeros,
at most $n^C$ of them. The remaining loss is at most
$n^C n^4$ in negative log modulus. This proves
(19)'s lower bound with sufficiently large
$B_0$, since the $2^n$ sign lists can be
included in the arc estimate.

#pagebreak()
= A one-dimensional estimate at a pole

Take $J$ a sufficiently large power of $n$
after $B_0$. At a point with $norm(w)<=r_c$,
$norm(Q)<=1$, suppose
$
         abs(A_t)<=e^(-P/2), quad abs(xi)<=e^(-J),            quad (20)
$
for $P$ sufficiently large after $J$. Use
a trial endpoint satisfying (19)'s lower
bound. Set $xi$ to zero at fixed $T,eta$
and drop the $i$ term. The resulting value
of $A_t$ has modulus at most $n^C e^(-J)$
by (10). In fact dropping $i$ costs this
much since $q_i/w_i=(q_i/w_i^3) xi$.
The coefficient $q_j/w_j$ left unchanged
is bounded by (10), and all the other factors
have polynomial derivative bounds with the
chosen branches.

With $w=w_j$ temporarily scalar, we conclude
$
               abs(B_1 (w))<=e^(-J/2),
$
where the following function is holomorphic
on $abs(w)<=4r_c$,
$
 B_1 (w)=w pt_t V^o (T-beta w^2,0,w^2)
       +q_j pt_t sqrt(u) (T-beta w^2,0,w^2) .
$
The partials are taken in the untilted
coordinates and evaluated as indicated.
The coefficient of $w$ is precisely $R_0 (T)$,
since the second term is even. No lower
bound on $q_j$ is needed.

#pagebreak()
= Choosing the first precision

The function $B_1$ has a polynomial upper
bound, and its supremum in $abs(w)<=r_c/2$
is at least $r_c e^(-B_0)/2$ by Cauchy's
estimate. Jensen's formula, or the Blaschke
factors on the disk of radius $4r_c$, give
at most $C(B_0+log N)$ zeros in $abs(w)<=2r_c$.
After division by their factors and by the
polynomial upper bound, the log modulus on
$abs(w)<=r_c$ is at least $-C(B_0+log N)$
by Harnack.

Thus the small values in (20) require $w_j$
within $exp(-n^15)$ of one of those zeros
after choosing $J$ sufficiently large. Outside
these disks the loss per factor is at most
$C n^15$. Also $abs(w_i)<=e^(-J/2)$.
This covers the indicated points in the
two $w$ variables by balls of total diameters
at most $exp(-n^14)$ even after including
all root choices. The other case
$abs(eta)<=e^(-J)$ is the same, now setting
$eta$ to zero and using the linear coefficient
after multiplication by $w_i$.

Fix this $J$. In particular it is chosen
independently of the later precision $P$,
the constants in (2) and the strength depths.
We next give the two sampling estimates on
which the clearance theorem depends.

#pagebreak()
= Covering algebraic sets

In a fixed complex dimension, a complex
affine algebraic set of dimension at most $d$,
total degree $D'$, in a ball of radius $R>=1$
can be covered by at most
$
                      C D'(R/delta)^(2d)                    quad (21)
$
balls of radius $delta$ for $0<delta<=1$.
We recall the volume argument. Work on
irreducible components, with their actual
dimensions. For dimension $a>0$ the
$2a$-volume in the doubled ball is at most
$C D' R^(2a)$ after summing at this dimension,
by the complex area formula on all coordinate
projections to $a$ coordinates. Indeed their
real Jacobians on a complex tangent plane sum
to one by Cauchy–Binet, and the projection
fibers are generically bounded in number by
degree whenever the projection has full rank.

A ball of radius $delta/4$ at a smooth point
costs at least $c delta^(2a)$ by the monotonicity
formula for complex analytic sets. In this use
one may take the standard positive closed
current of integration on the component.
The normalized volume in concentric balls is
nondecreasing by Stokes with the complex Hessian
of log distance on annuli, with limit the
volume of the unit ball in the complex tangent
plane at a smooth center. Approximation of a
singular point by smooth points suffices.
Thus packing gives (21), with zero-dimensional
components counted directly. Total degree
here and in projection means a sum over
components, including those of lower dimensions.

#pagebreak()
= Sampling where the field is small

Take $P$ a sufficiently large power after
the estimates (17), (18), and keep the
corresponding $delta$ in (18).
For each mark sample $T$ by (8), with
$theta$ uniform in the allowed set from
page eleven and the angle uniform. The
density in the plane is at most $C/r^2$.
Sample the tilts independently by normalized
area in the unit disk for each.

Suppose $norm(Q)<e^(-P)$ and
$abs(A_t)<=e^(-P/2)$. With (14) we have
$
                           norm(F)<=e^(-P/3) .                quad (22)
$
Indeed these assumptions make $A_x,A_y$
at most $2e^(-P/2)$ in modulus by (9).
The local change from ordinary coordinates
to $t,xi,eta$ has polynomial derivative
bounds by (6) and inversion. The chosen
potential is the ordinary potential of $F$
on these germs. This proves (22).

By (18), (21) all such candidates lie in
$
                        exp(n^C J) delta^(-2)
$
balls of radius $C delta$ in $t,w_i,w_j$,
using only the polynomial position range.
For each choice of the tilts, a ball can
meet a tested slice only for $T$ in a disk
of radius $C' delta$ by (5). The expected
number of balls needed after sampling is
therefore at most $exp(n^C J)$, absorbing
polynomial costs. This estimate did not
use an independence assumption between
the roots and the choice of tilts.

#pagebreak()
= Sampling where the field may be large

It remains to allow $abs(A_t)>e^(-P/2)$.
At a candidate in (11) put
$
           alpha'=A_x/A_t, quad beta'=A_y/A_t,
                quad T'=t+alpha' xi+beta' eta .
$
These three numbers differ from the sampled
parameters by at most $C e^(-P/2)$.
With the signed positions they belong to a
fixed incidence, projected to
$
                         (alpha',beta',T',w_i,w_j) .
$
Its algebraic closure has dimension at most
three and degree at most $exp(n^C)$.

To see this, (6), the radical equations and
$sqrt(u)$ give algebraic functions of
$t,w_i,w_j$ on the open part in use. Each
branch has dimension three. Invert all
required nonzero quantities by additional
equations including the inverse of $A_t$.
The three derivatives are given by implicit
differentiation of the square roots and (6).
All expressions use $O(n)$ variables and
polynomial degrees, including the graph of
the three displayed parameters. The dimension
bound follows on this open part and we use
only closures of its components. Apply the
same degree argument as on page sixteen.

Set $delta'=e^(-P/2)$. By (21) the required
bounded part of this projection uses at most
$exp(n^C)(delta')^(-6)$ balls of radius
$delta'$. The sampled parameters have joint
density at most $C/r^2$. The expected number
of balls meeting the parameters within
$C delta'$ is at most $exp(n^C)$.
The projected $w$ diameters of those balls
are at most $2delta'$.


#pagebreak()
= Fixing the tilted trials

Outside probability at most $e^(-n^4)$ for
each mark, the two sampled counts of balls
are at most $exp(n^C J+n^5)$ by Markov's
inequality after increasing the fixed exponent.
This bound accounts for all root choices.
The relevant ball collections in the sampling
arguments can be specified before sampling.
Only the elementary tests that a projected
ball be close enough are needed. The two
exponents controlling their expected counts
are independent of $P$.

By averaging there is a common choice of
$alpha,beta,theta$ such that the total bad
fraction in angle summed over marks is
at most $e^(-n^3)$. Include also the exceptional
sets of (19), still keeping the total below
$e^(-n^2)$. In the two estimates of the
preceding pages take $P$ large enough that
$
           exp(n^C J+n^5)(delta+delta')<=e^(-n^14).
$
This is possible by (18), with a fixed
polynomial. In particular we can fix $P$
before the averaging. On every good angle
of every trial circle the set (11) in $w$
has a cover of total diameters below
$e^(-n^12)$ by the two estimates and the
axis estimate of pages nineteen and twenty. Every
connected subset has at most this diameter,
for example by projecting onto a real line
through two of its points.

The same parameters work for every later
choice of signs and every deeper precision.
The exclusion of (12) used only the radius,
so continues to hold after this selection.

#pagebreak()
= From confinement to polynomial degree

A component in the clearance theorem meeting
the inner quarter stays inside the half
bidisk. By (10) it also stays away from
the axes for fixed nonzero strengths.
Its boundary is at $norm(Q)=e^(-P)$.
Thus it maps properly to the target bidisk,
with finite fibers since there are no
positive-dimensional compact analytic sets
in an open subset of $CC^2$. The map is onto
by openness of a finite map or by its local
degrees. Its degree counts the zeros with
multiplicity.

To bound the sum for one sign choice, use
the representation on page eight. Approximate
the holomorphic coefficients of
$1,q_i/w_i^3,q_j/w_j^3$ in both entries by
Taylor polynomials of degree $C P$ on the
bidisk, using their polynomial bounds on
the larger bidisk. The error in $Q$ itself
is at most $e^(-2P)$ on the closures of the
components by (10). This avoids a dependence
of the degree on the strength depths in
controlling derivatives near the axes.

Take any finite collection of these components.
The approximation has the same degrees at
zero there by the straight homotopy and the
boundary bound. If needed translate the
approximation by a generic constant of norm
below $e^(-2P)$ to count isolated zeros.
Clearing the axis denominators, Bézout gives
at most $C P^2$ in all. This bound for every
finite collection proves the clearance theorem.

#pagebreak()
= The stationary value problem

Keep a good angle, and any given $s<=k$
distinct tested labels. In addition impose
$
  abs(sum_(l in I) frac(plus.minus q_l,sqrt(A_l (T))))
          >=e^(-C k^6 ell) max_(l in I) abs(q_l)              quad (23)
$
for every nonempty sublist $I$ of them,
with arbitrary signs. This costs at most
$e^(-c k)$ in arc fraction for that list by
(13) of the #pw. Its proof works uniformly
at every radius in (8), using disks with
radii comparable to $r$, (7) and the stated
separations. The tilt has no effect at
$xi=eta=0$.

Fix the other exterior signs and the choice
of $sqrt(u)$. For each word $sigma$ on these
$s$ labels use the actual potential on the
tilted slice and the corresponding pair
$Q_sigma$. For arbitrary fixed $v_0 in CC$
we will bound the number of words admitting
a witness with
$
   0<abs(w_i),abs(w_j)<=e^(-K/2), \
   abs(V_sigma-v_0)+norm(Q_sigma)<=e^(-D-8K).                 quad (24)
$
The bound will be $n^C$ with exponent fixed
independently of $C_0,C_1$ in (2).
For this uniformity we assume these constants
fixed and sufficiently large as in the proof
below, raising the threshold on $n$ after
choosing them. For $k<=n$ we have $K<=n^9$
for sufficiently large $n$.


#pagebreak()
= Differences and a split in precision

Put $R=e^(-K/4)$ and work in $norm(w)<R$.
This is inside the clearance bidisk. For
words differing only at charges of modulus
at most $lambda$, the poles cancel and
$
     V_sigma-V_(sigma')=c_(sigma sigma')+E(w), \
  abs(E)+norm(grad_X E)<=n^C lambda R^2, quad X=w/R , \
                  norm(Q_sigma-Q_(sigma'))<=n^C lambda .
                                                               quad (25)
$
Use the analytic square dependence of all
exterior summands on the tilted slice.
Here $c_(sigma sigma')$ is their difference
at zero with the factor $sqrt(A_* (T))$.
By (23) its modulus is at least
$lambda exp(-C k^6 ell)$ if $lambda$ is
the largest modulus actually differing.

Choose $p in [2P,3P]$ avoiding all trial
strength depths in the closed interval
$[p,p+100K]$. This is possible since
$P>=n^20$ and $k<=n$, $K<=n^9$.
Call the varied labels with $D_l<p$ moderate
and the others fine. Set
$
                         D'=min(D,p).
$
For each distinct successful moderate word
choose one full witness. Change all fine
signs to common choices. In value and gradient
in $X$ the change costs at most
$e^(-p-50K)$ by (25) and the constant term
bound from above. Thus we have witnesses
to accuracy $e^(-D'-7K)$ for these data,
using (24) and the chain rule from $Q$.

#pagebreak()
= Rational functions at the moderate scale

On the unit $X$ bidisk write
$
 V_sigma=U_* lr((frac(q_i,R X_1)+frac(q_j,R X_2)))
                              +U_sigma^o ,
$
where $U_*=sqrt(u)$ and $U_sigma^o$ uses the
exterior labels. Replace the analytic functions
$U_*,U_sigma^o$ by Taylor polynomials of degree
$C P$, keeping the pole fractions. Use
summandwise truncation of the regular terms.
The value and gradient errors at all selected
witnesses can be taken at most $e^(-6P)$.

Indeed the functions are polynomially bounded
on the doubled bidisk, and all witnesses have
the pole bounds (10) for the original word.
Even the gradients in $X$ of the pole
fractions cost at most a polynomial there,
since $abs(q_i/w_i^2)<=n^C abs(w_i)$ and
similarly for $j$. Thus the approximation
does not require $D_i$ or $D_j$ polynomial
or a lower distance condition. Add one common
generic linear perturbation of size at most
$e^(-6P)$ to these rational functions, now
called $U_sigma$.

Their gradients $P_sigma=grad_X U_sigma$
have finite zero sets off the axes by generic
translation and Bézout, and tend to infinity
in norm at the axes, including near their
intersection. Indeed the truncated $U_*$
is bounded below in modulus by an inverse
power, and its gradient by $n^C R^2$ from
above. The largest pole gradient has modulus
at least that of each pole fraction. The
derivative of the prefactor therefore cannot
cancel the leading gradient near the axes.

#pagebreak()
= Splitting the moderate words

The rational functions and their gradients
have degrees at most $d=C P$ after clearing
the axis denominators, increasing the constant.
The first two lines of (25) persist, with the
same constants at zero and the same types of
bounds by Cauchy's estimates and even powers.
At each selected witness the word's value
error from $v_0$ and its gradient have sum
at most $e^(-D'-6K)$.

For a group with at least two moderate words,
let $lambda$ be the largest differing modulus
among them. Choose
$
   lambda e^(-K/30)<=l_0<l_1<=lambda, quad
         l_1/l_0>=exp(K/(30(k+1)))                          quad (26)
$
with no differing modulus strictly between
$l_0,l_1$, by taking a largest logarithmic gap.
Divide the group by fixing signs at moduli
at least $l_1$. For one representative $U$
from the group, the gradient at *every*
group witness is at most $lambda e^(-2K/5)$
in norm. Its values at two witnesses in
different parts differ by at least
$
                          lambda e^(-K/20).                  quad (27)
$
Indeed $lambda>=e^(-D')$. The values differ
from $v_0$ plus the corresponding shifts
by at most $lambda e^(-2K/5)$ using (25).
The shifts are separated by
$l_1 exp(-C k^6 ell)$ using (23).
Take $C_1$ sufficiently large in (2).

#pagebreak()
= Using the nested count

Consider the components of
$
          norm(grad_X U)<a, quad a=lambda e^(-K/6)
$
in the unit bidisk that contain witnesses.
By pages five and six of the #pw the paths
in such a component cost at most $C d^C$
in length, so the oscillation of $U$ is
smaller than (27) by (2). Thus each component
uses only one part of the split. Regard its
own witnesses as a new group and repeat.

The occupied components form the forest in
the nested count on pages ten through thirteen
of the #pw. Indeed each meets the inner eighth
since $norm(X)<=e^(-K/4)$ at a witness. The
children use one common new gradient. The
threshold decreases by the factor in (26)
and the gradient change is at most
$n^C lambda e^(-K/2)$ throughout the bidisk
by (25). Hence (6) of that count holds with
$
                     H_0=exp(K/(1000(k+1))) ,
$
since $log H_0>=C(k+log d)$ with sufficiently
large constants in (2). It implies containment
in the parent by the common witness.
Each division fixes at least one further
sign and makes at least two groups. Thus
depth is at most $k$, and size at most
$2^(k+1)$ from the number of words.

By (7) there the total count is polynomial
in $k+d$, with an absolute exponent.
This proves the required polynomial bound
for the moderate words, including the
immediate case of at most one such word.

#pagebreak()
= An oscillation bound for exact derivatives

Fix a moderate word. We now work with the
exact potentials at the corresponding full
witnesses of (24), allowing all fine signs.
For any one such potential $V$ let $U$ be
a connected component of $norm(Q)<a$,
$0<a<e^(-P)$, containing a witness position
with $norm(w)<=e^(-K/2)$. By the clearance
theorem it is relatively compact and lies in
$norm(w)<R$, since $K<=n^9$. The map to the
target bidisk is proper with finite degree
$d<=n^C$, by restriction of the larger map.
We have
$
             sup_(x,y in U) abs(V(x)-V(y))<=C d a R^2 .       quad (28)
$
Here $x,y$ denote points of this component.

To see this, any two points can be approximated
by points above regular values. Connect such
points by a path in $U$ avoiding the inverse
image of the branch set. Indeed the branch
set is a proper analytic subset by finiteness,
and deleting a proper analytic subset of a
connected complex manifold leaves it path
connected. One can use piecewise smooth paths,
by small perturbations in coordinate balls.
We show one can take a path of variation at
most $C d a$ in the *target*, without controlling
its length upstairs.

#pagebreak()
= A bound using the covering degree

Choose a regular base value and connect each
of the two given values to it by target paths
of length $C a$ avoiding the branch set.
Such paths between any two regular values
exist by convexity and small detours in their
complex line. The branch set on this line
is discrete since one point is regular.

Similarly subdivide the projected path of
the preceding page into arcs of length at
most $a$. Connect each subdivision value to
the base value by such a short path, with
consistent choices at shared vertices.
Lifting from each vertex of the original
path gives a succession of points above the
base value. Each successive pair is joined
upstairs with projected length at most $C a$
by the two lifted connecting paths and the
original subdivision arc. Lifts exist over
the regular values by the finite covering.
Erase loops from the succession to leave at
most $d$ vertices. Including the paths to
the two original points gives the required
variation bound.

On this lifted path use
$
    dif V=dif(xi Q_1+eta Q_2)-xi dif Q_1-eta dif Q_2 .
$
Both $abs(xi),abs(eta)$ are bounded by $R^2$.
This proves (28) by integration and then
approximation. In particular complicated
branch values at very small scales do not
increase the cost. The only power of the
precision radius $a$ on the right of (28)
is the first power.

#pagebreak()
= The fine count

For a group of full witnesses within one
moderate word, split the differing signs as
in (26). Now
$
          lambda<=e^(-p-100K), quad a=lambda e^(K/20) .
$
Take the exact potential and pair $Q$ of a
representative. At each group witness
$norm(Q)<=n^C lambda<a$ by (24), (25)
and $lambda>=e^(-D)$. The value separation
(27) still holds by (25), (23). On components
of $norm(Q)<a$ containing these witnesses,
(28) costs at most
$n^C lambda exp(K/20-K/2)$, smaller than
the separation. Once again no component
serves two parts.

At the first split the total degree of these
occupied components is at most $C P^2$, since
$a<e^(-P)$ and the larger parent maps have
that total degree. Each component consumes
at least one by properness. At each further
division the representative pair changes by
at most $n^C lambda$ throughout the bidisk by
(25), and the threshold decreases by the
factor of (26). Their sum is less than $a$.
Thus child components lie within the parent.
The total multiplicity of zeros of the new
pair there is the old degree, by boundary
homotopy. The sum of the children's degrees
is at most this multiplicity.

The number of leaves is therefore polynomial.
Together with the moderate count this proves
the claim for (24). Its exponent uses only
the clearance power, the fixed geometry and
the absolute nested count exponents.


#pagebreak()
= Motion and the full potential

Consider either motion of page four.
Run Brownian motion for harmonic measure,
using smooth conformal metrics. Carry the
additional root $w_*=sqrt(u)$ on the normalized
cover of each surface. Its projected exit law
is unchanged by the Dirichlet problem, so
we may use this lift also for steps chosen
from the projected history. At a branch one
can start on the normalized cover, and for
identically zero $u$ use the zero root.
Exhaustions by interior domains give the
same estimates up to exit by boundedness
for the given data. We recall the derivative
calculation on pages twenty-three and
twenty-four of the #pw because the precision
in (3) now concerns only some of the signs.

Write $a_0,Z$ for the sums of $q_l/w_l^3$
and $q_l b_l/w_l^3$, including all the charges.
Then
$
  H=(a_0 z-u Z,z times Z), \
       dif V=(a_0-2z dot Z) dif w_* + w_* Z dot dif z .       quad (29)
$
The first distance condition gives
$norm(z)>=n^(-C)$. Match the component along
$z$ by subtracting a multiple of $(u,z)$
from $(a_0,Z)$. By (29) the remainders are
bounded by $n^C norm(H)$, first using the
cross product and then the first block.
This subtraction preserves $dif V$ since
$z dot dif z=w_* dif w_*$. Thus the derivative
estimate holds even at $u=0$, without dividing
by the additional root.

#pagebreak()
= Reaching a trial endpoint

The sums of expected quadratic variations of
the martingale coordinates $z,w_*$ are bounded
by a polynomial by (1) and the square identity,
telescoping over the disk steps. By (3), (29)
and the martingale maximal bound,
$
   pr[ sup abs(V-V_0)>e^(-D-9K)]<=e^(-c K),                 quad (30)
$
where $V_0$ is the starting value. In particular
this holds with no lower strength or distance
bounds at the two contacts.

The process $T$ is a planar Brownian motion
up to a change of clock and stopping by
holomorphy, as on page twenty-four of the
#pw for $t$. Continue the free planar path
independently to the exit of a large disk of
polynomial radius enclosing the entire range
and the marked disks well inside.

At any good angle of a trial on the actual
motion, the small field in (3) gives
$
                 norm(Q)<=n^C exp(-D-20K)
$
by (29) and the bounds on the derivatives of
$z,w_*$ in $xi,eta$ holding $T$ fixed. There
is no division here by $w_i,w_j$. On this
slice the untested labels other than $1,i,j$
have total contributions in value and these
derivatives at most $n^C exp(-D-20K)$ by
the strength gap and square clearances.
Thus one may set their signs arbitrarily
at the endpoint. Off the exception of (30),
(24) holds there with target $V_0$ for the
appropriate exterior signs and with these
untested signs fixed in advance.

#pagebreak()
= Free trial bits

At first entrance of the continued $T$ path
to radius $r$ at a new tested label, run
a trial until first exit at its radius
$theta r$ in (8). Use either of the two
marks, whichever comes first. Omit the
possible one tested label starting within
$3r$ of its mark. Stop the trials after $k$
new labels. They have disjoint time intervals.

As on page twenty-five of the #pw, condition
on the free path outside the trials through
the last trial exit, including the trial
endpoints, omitting durations. The independent
parities of winding on the trials have both
probabilities bounded below by an absolute
$c'>0$. Indeed by the strong Markov property
one can disintegrate each trial by its exit
location. The two lifts to the square root
disk have Poisson densities bounded above and
below, since the relative starting radius
is $1/sqrt(theta)$. All trials and their order
are known from exterior data. On this free
path there is no conditioning on survival of
the original motion.

Call a tested label affected if approached
to within $e^(-K/2)$ of one of its marks
by the free path before completion. Besides
the possible initial label, all affected
labels are among the trials. For any small
fixed $epsilon>0$, the probability of a
completion with $ceil(epsilon k)$ or more
of them is at most
$
                (C k ell/K)^(ceil(epsilon k)).               quad (31)
$

#pagebreak()
= Necessary parities

Indeed starting at radius $r$ the probability
of an approach to the smaller disk before
large disk exit is at most $C ell/K$ by the
harmonic logarithm in an annulus. This bound
includes later returns and the other mark
at the same label. After each new affected
label the others are at distance at least
$r$. Apply this bound for the already tried
labels and at the future entrances, then
iterate the union bound as on page twenty-six
of the #pw. This proves (31).

The last trial endpoint avoids the exceptional
angles from clearance and (23) for the
trial list except for probability
$C(e^(-n^2)+e^(-c k))$, by the Poisson
density at the last entrance, when the list
is already known. For any unaffected tested
label on a surviving path we have
$
                  G_l=A_l (T)(1+O(e^(-K/3))).
$
Use (6), (7), the tilt of size at most
$2e^(-K)$, and separation of the two zeros
with distances at least $e^(-K/2)$. Hence
its continued sign is given by that of
$sqrt(A_l (T))$ with the small correction
near one.

For fixed exterior data this leaves exactly
one free trial parity per unaffected trial.
All other trial disks avoid its two zeros
and the denominator zero. An untried label
besides the initial one has its sign fixed
by the same continuation. These prescriptions
are needed only for data consistent with a
surviving path, in particular with $T$ away
from zero. The initial signs are fixed at
the given start.

#pagebreak()
= The probability of many visits

Off (31) allow any set of at most $epsilon k$
exceptions among the trial labels, as well
as the possible initial one. Prescribe their
signs arbitrarily and allow either choice
for $sqrt(u)$ at the endpoint. Apply (24)
to the remaining trial labels, with (23)
available for every sublist. The other
exterior signs are as on the preceding
two pages. Averaging over free parities at
fixed exterior data, the necessary condition
then has probability at most
$
             4 n^C sum_(s<=epsilon k) binom(k,s) 2^s
                              (1-c')^((1-epsilon)k) .
$
This union bound does not require conditioning
the bits on avoidance of the small disks.
One only uses the claimed sign formula at
labels proposed as unaffected. The probability
bound holds for every fixed starting value
$V_0$, and we include the bounded number of
choices of the auxiliary root at the start.

Choose $epsilon$ small, $C_0$ large after
$B$ and the fixed power in the word count,
and $C_1$ sufficiently large. The last display,
(30), (31) and the exceptional arc probabilities
sum to at most $M^(-B)/2$ for large $n$, since
$k<=n$. The actual motion thus reaches at
most $2(k+2)$ distinct tested radius $r$
disks with the asserted probability, allowing
an unfinished trial. If the projected clock
is constant this visit bound holds directly.

#pagebreak()
= Recording the signs

For completeness subdivide a large square
of polynomial side covering the large disk
by halving both axes, to side between $r/10$
and $r/5$. Assign each tested mark to one
child per subdivision, and count a square
when it contains an assigned mark and its
tenfold enlargement is visited. At a scale
of side $a$ begin an attempt at such a new
visit, running until reaching distance
$100a$ from that center. The free motion
may be continued for this calculation. Only
boundedly many new squares can be met per
attempt. Each attempt has conditional chance
at least $c/ell$ of visiting the $r$ disk
of an assigned point, by harmonic logarithms.
These assigned points are distinct across
attempts.

As on page twenty-eight of the #pw, the
probability of at most $2(k+2)$ successes
in $b'$ completed attempts is at most
$exp(C k-c b'/ell)$ by the conditional
exponential moment of minus the success
count. Allow one unfinished attempt. Thus
on our event except for further probability
$M^(-B)/2$ we have at most
$
                        C_B ell^2 log M                      quad (32)
$
visited occupied squares on all scales, using
$O(ell)$ scales.

Keep the tree splitting only visited occupied
squares. This costs exponentially many choices
in (32) by recording the child slots and
visit indicators. At a visited terminal square
its one mark may have a free final sign.

#pagebreak()
= Completing the bound

For each unvisited occupied leaf with center
$z_0$, the factors of its marks $gamma$ satisfy
$
            T-gamma=(T-z_0) lr((1+frac(z_0-gamma,T-z_0)))
$
with the fraction of modulus below $1/4$
along the whole path. Thus one bit specifies
the square root continuation of all of them
from their endpoints. Use one additional bit
for the denominator $T$ in (7). For labels
with both marks in unvisited leaves the
near-one correction from $A_l (T)$ is single
valued by the inverse polynomial clearances.
Record both endpoints of $T$ to a sufficiently
fine inverse polynomial mesh. These factors
can then all be determined to angular error
below $1/100$ up to the indicated choices.

At the initial point refine the input
half-planes into sectors of width at most
$pi/4$. The joint possibilities are polynomial
by linear ray tests on the squares as functions
of $(1,z,u)$, including consistent endpoint
rules. This resolves the initial choice of
approximate square root. Allowing boundedly
many output sectors at each free sign gives
the common list (4). This completes the
winding theorem.

For example when $M=N$, if all exterior signs
are tested and $D=max_l D_l$, the approximation
used in the stationary argument has degree
polynomial in $n$ even if $D$ exceeds every
exponential in $n$. The experiment still
needs (3) at that precision. If a gap is
used instead, the total cost excludes the
untested signs. Restoring an unrestricted
choice at every such sign could be exponential.


#pagebreak()
= A contact with its term omitted

There is a second version with no charge
at $j$. Keep that site for geometry and work
on the exact surface $G_j=0$, omitting
$w_j$ and the term of $j$ from every sum.
Keep the remaining strength assumptions
and the same test set. For any fixed $A'>=1$
replace (3) by
$
  d_i>=K, quad norm(z)<=n^(A'), \
                     dist(H,CC C_j)<=e^(-D-20K) .             quad (33)
$
Then (4) and the plurisubharmonic consequence
hold with constants allowed to depend on
$A'$ as well. In particular the term of $i$
is still included, without a strength floor.
This is the analogue of (23) in the #pw
with the costs of (2) independent of $D$.

We give an independent stationary value count
in one variable, using the scalar valence
directly at all precisions. Use $T=t$,
$eta=0$ in (6), without any generic choices,
and $theta=2$ in (8). Equations (6), (7) and
(23) hold with the same geometric bounds
including the given position cost. Use
$
              X=w_i/R, quad R=e^(-K/4).
$
Test the words in (24) with just $w_i$, and
with $Q_sigma$ replaced by $V'_sigma$ in
the $X$ coordinate.

The scalar count allows any $k$ varied labels
with $D_l<=D$, irrespective of the other
fixed exterior strengths. As before, fix
the branch of $sqrt(u)$ at the trial and use
an arbitrary target value.

#pagebreak()
= A level with controlled perimeter

For each word, $g=V'_sigma$ takes every value
at most $d=n^C$ times with multiplicity in
the punctured unit disk. Indeed apply the
#pc to the derivative with a constant subtracted.
The radicals other than $w_i$ are holomorphic
units in a larger disk with values in fixed
half-planes. Their squares and the coefficients
have bounded rational degrees per term by (6).
The pole of $V$ at zero has nonzero residue.

Given $a>0$ choose a regular level
$a<s<2a$ such that the length of $abs(g)=s$
in the unit disk is at most $C sqrt(d)$.
Indeed
$
 integral_(a<abs(g)<2a) abs(g')^2 dif A<=4 pi d a^2
$
by valence and the area formula. Use
Cauchy–Schwarz and coarea for $abs(g)$.
We can require transversality also on the
unit circle by the one-dimensional Sard
theorem, avoiding a constant boundary value
if needed.

A component of $abs(g)<s$ meeting the
inner eighth and approaching the outer
boundary meets every circle of radius
between $1/4$ and $1/2$. If there are two
or more such components, their number is
bounded by the number of level crossings
on almost every such circle, by the disjoint
open arcs. Integrating in radius bounds the
number of these long components by $C sqrt(d)$,
including the singleton case. All relatively
compact components combined cost at most $d$,
since each contains a zero by properness.
The pole prevents escape through the puncture
for a fixed level.

#pagebreak()
= Oscillation and children

The oscillation of $V_sigma$ on any component
at the chosen level is at most $C a sqrt(d)$.
For detail use the segment between two
interior points, detouring along the boundary
when it leaves the component. The boundaries
are finitely many piecewise smooth Jordan
curves by regularity, transversality and
analyticity on a larger disk off the pole.
From the first encounter with a boundary
curve one can pass to its last intersection
on the segment along that curve. Continuing
in this way never uses a curve twice and
stays in the closure. Tangencies can be
avoided by approximating the two points.
Thus the needed length is bounded by two
plus the total perimeter, at most
$C sqrt(d)$ including the unit circle.
Integrate $g$ on this path.

Use the same split (26) on all successful
words of this scalar test. Set
$a=lambda e^(-K/6)$ and choose the level
just constructed for the representative
derivative $g$. The difference estimates
for the regular terms in (25) hold unchanged
with the single variable. Thus every group
witness satisfies $abs(g)<a/4$, and the
representative values from different parts
have separation (27). Since the oscillation
on each component is smaller, divide the
witnesses by occupied components as on
page thirty. Child components stay inside
the parent and even in $abs(g)<a/4$ there,
by (26), the derivative change at most
$n^C lambda R^2$ and the common witness.

Compact components pass their zero counts
to the children by the same boundary
homotopy as on page thirty-three. We check
the cost of long components over the tree.

#pagebreak()
= A long child charges area

If a component has a long child, it contains
a path reaching from the inner eighth to
radius $3/4$ with $abs(g)<a/4$. In this
parent use a cutoff equal to one on that
path, supported in radius $7/8$ and
$abs(g)<a/2$. Use smooth cutoffs in position
and $g/a$, then extend by zero off the
component. Its Dirichlet energy is at most
$C d$ by valence as on page nine of the #pw.
Consequently the parent's area is at least
$c/d$. Indeed projection of the path on
some real axis contains an interval of
length at least $1/4$. On every corresponding
perpendicular line the absolute derivative
integrates to at least one. Integrate over
the interval and use Cauchy–Schwarz.

Parents with a long child thus cost $C d$
per depth by disjointness at each depth.
Each has at most $C sqrt(d)$ long children
and at most $d$ compact ones by page
forty-two. Counting also the first level,
the number of long nodes of the whole tree
is polynomial in $d+k$. At each of them
the total multiplicity of the first compact
children is at most $d$, since their function
is common. All subsequent generations there
cost at most this multiplicity per depth.
The compact roots have the same bound.
This proves the polynomial count, uniformly
in $D$, since there are at most $k$ levels.
This argument avoids multiplying a separate
valence bound at each division.

#pagebreak()
= Applying the scalar count

On (33) we may subtract a multiple of
$C_j$ pointwise to obtain the small residual.
In (29) this amounts to subtracting the
corresponding multiple of $(1,b_j)$ from
$(a_0,Z)$. It does not change the derivative
on the surface because
$
  (1-2b_j dot z) dif w_*+w_* b_j dot dif z
                    =G_j dif w_*-frac(w_*,2) dif G_j=0 .
$
The assumption $G_j=0$ still gives a
polynomial inverse bound on $norm(z)$.
Thus (29), (30) and the derivative test
at a trial endpoint hold on the surface.
The remaining arguments on pages thirty-five
through forty go through with $T=t$, using
only (23) as an angular exception. For the
disk envelopes the coordinates $t,w_i$
from (6) are regular here. The other roots
continue by ratios as before. This proves
the assertion under (33).

The scalar test concerns the actual analytic
derivative on a disk with the pole at zero.
In particular it can be used even if the
smallest varied strength is far below the
size of any fixed Taylor remainder. The full
two-variable argument needed the additional
clearance estimate because perimeter on one
disk no longer controls the oscillation on
components in a bidisk.
