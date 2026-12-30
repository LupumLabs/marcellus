#set document(title: "Area needed to model Coulomb signs on Green domains")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain theorem]
#let gl = link("maxwell-green-levels.typ")[Green level construction]
#let dr = link("maxwell-directional-ratios.typ")[directional estimates]
#let grad = math.nabla
#let card = math.op("card")

= How much area must a model have?

Consider the complex curve through the real
equilibria of $n$ signed point charges in
three dimensions given by the #pa. Assume
inverse polynomial margins on four site
columns. There is no strength margin.

On a whole Green component approximate the
three complex inversion coordinates by a
point of an arbitrary algebraic curve of
degree at most $d$. Require a holomorphic
map to its normalization. We allow this
map on a branched cover of the component,
of unrestricted degree. The accuracy needed
is a fixed inverse power of $n$, independent
of $d$, the coefficients and the genus.

With $ell=log(n+2)$, if
$
                      log(1+d)=o(n/ell^3)
$
then all such physical starts together cost
$exp(o(n))$ at any regular level $F$ with
$log(1+F)=o(n)$. Each start can use its own
model. We can even omit $o(n)$ of the labels
and work with the *directions* of the other
squared distances up to common rotation
under the area test below.

We measure area on the model, with no
multiplicity from its use on the polar
curve. We also give a local version allowing
an artificial boundary in the motion. These
are paper results. A close point in every
fiber without any continuation is a different
hypothesis.

#pagebreak()
= Coulomb setup

Let $n>=4$, $L>=ell$. Take distinct real
sites $p_i$ in the unit ball and require
least singular value at least $e^(-L)$
for any four distinct columns among
$
                 (1,p_i,norm(p_i)^2), quad (0,0,1) .
$
Use nonzero real or complex charges with
$abs(q_1)=max_i abs(q_i)=1$. Count distinct
real off-site zeros of
$
                    sum_i q_i frac(x-p_i,norm(x-p_i)^3).
$
Use the #gc. With $b_i=p_i-p_1$ write
$
 u=z dot z, quad G_i=1-2 b_i dot z+norm(b_i)^2 u=v_i^2!=0, \
 H=sum_i frac(q_i,v_i^3)(z-u b_i,z times b_i), quad v_1=1 .
$
Here $z in CC^3$, with bilinear products
and Hermitian norms. On the normalization
of the polar curve cut out by two rows on $H$
take $Omega={norm(H)<r}$ for a regular
$1<r<2$. Mark one point $P$ for each real
zero with $z=(x-p_1)/norm(x-p_1)^2$ and
positive roots. Write $g$ for the sum of
the positive Green functions in $Omega$
with unit logarithmic poles at the marks.

Use $V=Omega$, ${g>F}$ or
${norm(H)<r exp(-F)}$ in $Omega$, with
$F>=0$ and regular boundary. A packet
specifies an open half-plane through zero
for each $v_i$. For every packet on
$partial V$, the sum of its harmonic measures
from the marks is at most $(1+F)e^(C L)$,
by pages four and five of the #gc.

#pagebreak()
= A test with no coefficient bound

For the component $X$ of $V$ containing a
mark, allow a finite proper holomorphic
surjection $pi_0:hat(X)->X$ of connected
bordered surfaces, extending continuously
to their compact closures and taking boundary
to boundary. Use smooth boundaries. There
is no charge for the degree of $pi_0$.

On $overline(hat(X))$ suppose that
$
                 norm(z compose pi_0 - Z compose t)
                                      <=e^(-C_0 L) .        quad (1)
$
Here $t$ takes values on a compact connected
Riemann surface, holomorphic inside and
continuous to the boundary. The three
coordinates of $Z$ are meromorphic there,
each constant or of degree at most $d>=1$,
and finite on the image. Take $C_0$ sufficiently
large and absolute.

*Theorem 1.* Set $B_0=ell+log(1+d)+log(1+L)$.
For every integer $b>=2$ the number of marks
admitting (1) is at most
$
 (1+F) exp(C(L+b B_0 ell)) sum_(s=0)^m binom(n,s) C^s ,      quad (2) \
 m=min(n,ceil(C (1+b B_0+n L^2/b))) .
$
The constants in this test are absolute.

In particular for any irreducible algebraic
curve of degree $d$ in $CC^3$, use its
projective normalization and the coordinate
functions. A generic level of a nonconstant
coordinate cuts at most $d$ points there by
the hyperplane degree. The constant case
in (1) also allows a point as model.

#pagebreak()
= Size of the exponent

If $L^2 B_0 ell=o(n)$ take $b/L^2$ tending
to infinity sufficiently slowly that
$b B_0 ell=o(n)$. Then $m=o(n)$, so the sum
in (2) is $exp(o(n))$ by
$binom(n,s)<=(e n/s)^s$ for $s>=1$. This
gives the claim on page one. In fact with
$
       R=frac(n,L^2 B_0 ell)>=2, quad
             b=ceil(L^2 sqrt(R log(2R))) ,
$
the logarithm of the cost after $1+F$ in
(2) is
$
                  O(n sqrt(frac(log(2R),R))).                quad (3)
$
Indeed the term $b B_0$ in $m$ can be
charged $O(ell)$ per label. The remaining
$O(1+n L^2/b)$ labels cost
$O(ell+(n L^2/b)log(2+b/L^2))$. One may
encode the two sets separately. Substitution
gives (3), including $L$.

Thus if $L=O(ell)$, $log(1+F)=o(n)$ and
at least $exp(c n)$ marks occur, for fixed
$c>0$, all but at most $exp(c n/2)$ of
them must fail (1) for every model with
$
                   log(1+d)<=c' n/ell^3
$
for some $c'>0$ and large $n$. The same
conclusion holds at each such level with
uniform control on $F$, allowing different
exceptions at each.

For fixed degree and suitable size bounds
on a rational parametrization the #dr give
a better rate and allow larger $L$. Here a
surface parameter can have positive genus
and arbitrarily many branch values.

#pagebreak()
= The area test

Use a compact connected bordered Riemann
surface with interior $Y$ and nonempty
analytic boundary. For a set $I$ of labels
take holomorphic functions $f_i$, $i in I$,
on a neighborhood of the closure. Allow
interior zeros. Require each $f_i$ nonzero
everywhere on the boundary. Let
$T>=1$, $B>=ell+log(1+T)$, $0<=r_0<=n$.
On the whole closure assume
$
   abs(f_i)<=e^T, quad
   card{i in I:abs(f_i)<e^(-T)}<=r_0,                       quad (4)
$
$
 sum_(i in I) integral_(Y inter {abs(f_i)>e^(-T)/5})
             frac(norm(grad f_i)^2,abs(f_i)^2)<=e^B .        quad (5)
$
Use ordinary conformally invariant Dirichlet
integrals. Divide the unit circle into 32
equal half-open sectors beginning at angle
zero. The list of sectors for the $f_i$ is
a word. Use sector zero at zeros. Require
all these words to belong to a prescribed
dictionary of size at most $e^A$, $A>=1$.

We may restrict a common dictionary to $I$.
For instance when the $f_i$ are fixed complex
affine forms on $CC^k$ at a varying argument,
allow every argument in $CC^k$. Then $A=O_k (ell)$
by the real hyperplane count on page two of
the #gl. We use this with $k=4$.

In case $I$ is empty, (4) on individual
values is vacuous and all the labels below
can be recorded separately.

#pagebreak()
= Following directions

With $n>=4$ on a compact connected bordered
surface of interior $X$, let the $v_i$ be
continuous nonvanishing complex functions. Fix input
directions $alpha_i$ of modulus one.
At a launch require each $v_i$ within
$pi/64$ of its input direction in angle.
Throughout we use shorter angular distances
modulo $2pi$.

Allow $pi_0:hat(X)->X$ as on page three.
Let $D$ be the interior of a compact connected
bordered subsurface of $overline(hat(X))$,
possibly the whole. Require smooth boundary
and a launch lift in $D$. Use a holomorphic
map $t:D->Y$, continuous into the closure
up to the boundary. Let $lambda$ be a
continuous function on $overline(D)$ of
modulus one. With all functions pulled back
require on $overline(D)$
$
  abs(arg frac(v_i^2,lambda f_i))<=pi/3 quad
   "when" quad i in I, quad abs(f_i)>=e^(-T)/8 .           quad (6)
$
Take continuous data $0<=w<=1$ on
$partial Y$. At every point of
$partial D$ mapping to the *interior* of $X$
require $t$ on $partial Y$ with $w(t)=0$.
Let $0<p<=1$ and require the harmonic
extension of $w$ at the image by $t$ of
the launch lift to be at least $p$.

When $D=hat(X)$, take $w=p=1$. In this case
the map to $Y$ can be constant at any
interior point. In the general case $p$ is
tested on the model. We need no degree
bound on the map $t$.

#pagebreak()
= Exit estimate

For an integer $b>=2$ and $0<=q<=n$ put
$
 J=b B, quad M=frac(1+n T^2/b,p), \
     m=min(n,ceil(q+C(1+r_0)(1+J)+C M)) .                  quad (7)
$
Here $C$ denotes sufficiently large absolute
constants.

*Theorem 2.* Under (4) through (6), with
$card(I)>=n-q$, a common list of at most
$
                 exp(C A J) sum_(s=0)^m binom(n,s) C^s       quad (8)
$
packets has harmonic measure at least
$p exp(-C J)$ on $partial X$ from the launch.

Only the input directions, full dictionary
and numerical bounds enter the list.
In particular one can use different surfaces,
maps, omitted labels and continuous rotations
for every launch. No ordering of the omitted
labels is prescribed.

The main term in $m$ counts the possible
errors in transporting signs. Charging
$O(ell)$ for each error even when many
occur can lose a logarithm at the threshold
on $B$. We only record the labels with
incorrect *final* signs. This works despite
ties in choosing the nearest direction.

We first give the details of this change to
the #gl, with the area in (5). We then pass
its subharmonic function to $D$ and prove
the exit estimate. Taking a union over the
winding numbers of the lifts would introduce
an unwanted dependence on $pi_0$ or $t$.

#pagebreak()
= A function on the model

Let $P_0$ be the model point at launch.
On the normalized cover $u_i^2=f_i$ for
$i in I$ prescribe input directions $beta_i$.
The cover includes every choice of signs.
We want a continuous function $0<=h<=1$
on the closed cover, subharmonic inside,
bounded by $w$ at the boundary and with
$
                    h(P_0,u)>=p e^(-C J)                    quad (9)
$
whenever $u_i$ lies within $pi/4$ of $beta_i$
at every $abs(f_i (P_0))>=e^(-T)$. It must
be unchanged under arbitrary sign choices
where $abs(f_i)<=e^(-T)/4$. At zeros this
includes the choices of normalized branches
with fixed other signs.

Here are details of the estimates in the
#gl needed for these parameters. Use its
smooth $Z_i=phi(e^(T/2) u_i)$, zero at
$abs(u_i)<=e^(-T/2)/2$ and equal to the
unit direction at $abs(u_i)>=e^(-T/2)$.
For any point $R$ of the cover put
$
                 K_R (S)=sum_(i in I) abs(Z_i (S)-Z_i (R))^2.
$
As in (7) there, $abs(Delta K_R)$ is bounded
by the pullback of a smooth nonnegative
density $W$ on $Y$, independent of $R$. Its
integral is at most $C e^B$ by (5). With
$G$ the positive Green function at $P_0$,
$
                       integral_Y G W<=C n T^2 .             quad (10)
$
For this use Green's formula on
$(log abs(f_i)+T+3)_+^2$ as in (9) there.
The function vanishes near zeros.

#pagebreak()
= Descending bands

Take regular levels starting at $s_0$ between
$5T+10$ and $5T+11$, multiplying by $1-1/b$
down to the first $s_l<=e^(-B-10)$. End at
$s_(l+1)=0$. Use the bands
$
     D_j={abs(G-s_j)<d_j}, quad d_j=s_j-s_(j+1)
                          quad (0<=j<=l).
$
We can avoid all critical and branch values
at the relevant positive levels by varying
$s_0$, as in the #gl. The number of bands is
$O(J)$ since $log(1+T)<=B$.

Let $nu_s$ denote harmonic measure from
$P_0$ on level $s$ in ${G>s}$. On each
band solve $-Delta P_j=W$ with zero data.
The triangular weight identity (6) of the
#gl gives
$
                 sum_(j=0)^l nu_(s_j)(P_j)<=C(1+n T^2/b).
$
Indeed the last weight is at most $e^(-B-10)$.
The others are at most $2G/b$ with bounded
overlap, so use (10).

Starting with $a_(l+1)=w$, work backwards.
Take $A_j$ harmonic on the band with lower
data $a_(j+1)$ and upper data zero. On the
middle level set $a_j=2(A_j-P_j/M')_+$
with $M'=C_1 M$ for a large absolute $C_1$.
Then $0<=a_j<=1$, $nu_(s_0)(a_0)>=p/2$
by summing the band identities, since
$
             2 nu_(s_j)(A_j)=nu_(s_(j+1))(a_(j+1)).
$
This is the base recursion on page ten of
the #gl.

#pagebreak()
= How the records arise

For clarity, in band $j$ use arbitrary
histories $R_0,...,R_j$ on the lifted middle
levels. Require $R_0$ on the boundary of an
upper piece over $G>s_0$ reached from a
matching lift at $P_0$. Include every
translate by flips at labels small at $P_0$,
meaning $abs(f_i (P_0))<e^(-T)$.
Set $r'=sum_(k<j) K_(R_k)(R_(k+1))$,
$L_j=(s_j+d_j-G)/(2d_j)$. Use at $S$
the maximum over histories of
$
  2^(-(l-j)) lr((A_j-frac(L_j r'+K_(R_j)+P_j,M')))_+ .       quad (11)
$
The histories are compact, and $K_(R_j)+P_j$
is superharmonic. Thus the maximum is
continuous and subharmonic. It vanishes on
the upper level by $A_j<=L_j$. Appending
the lower point as the next middle point
makes the next function dominate (11) there
by the recursion, using $L_(j+1)=1/2$.
The last lower side is bounded by $w$.

Paste by maxima with zero and with the
functions on the later bands, as on pages
eleven and twelve of the #gl. On each
allowed upper piece also paste the harmonic
extension from level $s_0$ of
$2^(-l-1) a_0$, pulled back from the base.
This works by taking $R_0=S$ at the interface
and proves (9). With no matching lift one
may take zero.

Sign invariance follows from the cutoff
and the inclusion of the upper translates.
Indeed on $G>=s_0$ each $f_i$ changes from
its launch value by at most $2 e^(T-s_0)$
by disk Green comparison. Thus small signs
at the quarter cutoff there are among the
allowed translates.

#pagebreak()
= Counting final disagreements

At an interior zero the normalized cover is
described on page fourteen of the #gl. Use
a square parameter if some order is odd.
All Laplacian comparisons pull back, and
the cutoff is constant near each affected
zero. This justifies (11) across ramification
and the invariance claimed on page eight.

Use 64 equal half-open sectors for the $u_i$.
At a zero assign sector zero. Reduction of
the index modulo 32 gives the sector for
$f_i$. A word at the beginning determines
a predicted record upstairs. Use the sector
whose midpoint is closer to $beta_i$.
It is correct except on at most $r_0$ labels
by the upper comparison on page ten and
continuation from the input window. For
each next word use the midpoint closer to
the previous predicted midpoint, breaking
ties counterclockwise throughout.

Changing the previous index by 32 changes
the prediction by 32, even at a tie. For a
step from $R$ to $S$, the prediction from
the actual previous index is correct unless
the label is small at either end or
$
                      abs(Z_i (R)-Z_i (S))>=1/2 .
$
Indeed otherwise even with sector rounding
the angular change is less than $pi/2$.
Thus there are at most $2r_0+4 K_R (S)$
new disagreements. At a positive value
of (11), $r'+K_(R_j)(S)<M'$ because
$A_j<=L_j<=1$. Consequently the final
record differs from the successive predictions
on at most $C r_0 (1+J)+C M$ labels.
On an upper piece the initial rule suffices.

Only the sequence of at most $C J$ words
has to be recorded before correcting these
final errors. We can complete each word by
one of the full dictionary words, predicting
also at labels to be omitted.

#pagebreak()
= Returning to the actual roots

Locally take a continuous square root $mu$
of $lambda$. At a label with
$abs(f_i)>e^(-T)/8$ select the model root by
$
                 abs(arg frac(v_i,mu u_i))<=pi/6 .           quad (12)
$
It exists uniquely by (6) and varies
continuously. At all remaining labels use
arbitrary model signs. Evaluate $h$ at
these choices over $t$. To remove the
choice of $mu$ take the maximum of the
values for the two square roots of $lambda$.

This defines a continuous subharmonic
function in $D$, continuous up to the
boundary. Indeed in a neighborhood of any
point, impose (12) at the labels above the
eighth cutoff there. They stay above that
cutoff after shrinking. All others stay
below the quarter cutoff, where their signs
and branches are immaterial. At the imposed
labels the local roots are holomorphic in
the model argument. Over a small model disk
the invariant function therefore descends
to a continuous subharmonic function on
those sheets. This holds off the isolated
branch values by local inversion and at
them by removability. Pull it back by $t$
and take the indicated maximum. In particular
$lambda$ need not be holomorphic or have a
global square root.

At the launch choose a unit number $mu_0$
from a fixed grid of 64 directions within
$pi/64$ of one choice of $mu$, and use
$beta_i=alpha_i/mu_0$. The resulting
angular difference at ordinary labels is
at most $pi/6+2pi/64<pi/4$. Thus we obtain
(9) at the launch lift.

#pagebreak()
= Exit through the prescribed boundary

At any boundary point with positive value
take the successful choice of $mu$. Rotate
the predicted midpoints by a grid direction
within $pi/64$ of this $mu$. Outside the
omitted labels, the final disagreements
and at most $r_0$ small labels, (12) puts
$v_i$ within
$
                        pi/6+2pi/64<pi/2
$
of the rotated midpoint. These labels use
the corresponding open half-planes. Record
all exceptions once by their subset and one
of four covering half-planes per label.
This gives (8) with (7), also counting the
two grid choices and all word sequences.
The same list works for all the choices
allowed on page seven.

The function on $overline(D)$ is bounded
by one. It vanishes on the portion of its
boundary over the interior of $X$, by the
hypothesis on $w$ and the model boundary
bound. On the rest of the boundary, a
positive value implies that the projected
point belongs to the relatively open set
on $partial X$ covered by (8).

Take the harmonic extension of the indicator
of this open set to $X$. Its pullback by
$pi_0$ on $D$ is harmonic, even across the
branch points. Its lower boundary limits
are at least the values just obtained,
since at every point of the open set the
extension tends to one. Comparison on $D$
and evaluation at the lift prove Theorem 2.
In particular the artificial boundary
needs no lower bound on its distance from
the launch.

#pagebreak()
= Verifying the area bound

To prove Theorem 1, for $Z$ as on page
three take
$
          f_i=1-2 b_i dot Z+norm(b_i)^2 Z dot Z .
$
Delete identically zero functions. By the
#pa, on $overline(X)$ for some absolute
$C_2$ we have $norm(z)<=e^(C_2 L)$ and
$
       card{i:abs(G_i)<e^(-C_2 L)}<=3 .
$
Use $T=C_3 L$ with $C_3$ sufficiently large
in terms of $C_2$. Choose $C_0$ in (1)
sufficiently large after $C_3$. Then on
the closed lifted component
$
                      abs(G_i-f_i)<=e^(-T)/100 .             quad (13)
$
Indeed the coefficients are bounded, and
the quadratic difference loses at most
$e^(C L)$ with $C$ depending only on $C_2$.
Thus $q=3$ suffices. We have (6) with no
rotation. Also $abs(f_i)<e^T$ and the fourth
smallest modulus before deletion exceeds
$2e^(-T)$ on the compact image.

Consequently (4) with $r_0=3$ holds on a
neighborhood of the image avoiding poles.
For nonconstant $Z$ this is a proper subset
of the model surface. Take an analytically
bordered subdomain $Y$ inside the neighborhood
containing the image in its interior with
no boundary zeros of retained functions.
We detail a choice of regular boundary
next. If $Z$ is constant
use a constant map to a disk with constant
model functions.

#pagebreak()
= Cutting out a bordered surface

Here is one way to make the choice for
nonconstant $Z$. We use the strict
tests on page fourteen. A single real
analytic sublevel will suffice. Take
$
     U=sum_i abs(e^(-T) f_i)^(2k)
       +sum_(card(S)=4) lr((frac(4 e^(-2T),
                  sum_(i in S) abs(f_i)^2)))^k .             quad (14)
$
Here use all labels. On the image every
base of a power is strictly below one by
the margins just proved, so the sum is
less than $1/4$ for sufficiently large
integer $k$. To keep away from the poles
add also $norm(e^(-T) Z)^(2k)$, enlarging
$k$ if needed. This term diverges at poles
and a vanishing denominator gives infinite
value. Use the formula on the entire surface
away from those points, without additional
cuts.

Choose a regular value in $(1/2,1)$ avoiding
the values at the finitely many zeros of the
retained functions. Take the component of
the open sublevel containing the connected
image. Its boundary is real analytic and the
closure avoids the excluded points. By the first sum
in (14) every modulus is less than $e^T$.
By the second each quartet sum of squares
exceeds $4e^(-2T)$, so at least one modulus
exceeds $e^(-T)$. This gives (4).

#pagebreak()
= Degree enters through logarithmic area

Any nonconstant $f_i$ has degree at most
$6d$. Indeed the sum of the three pole
divisors of the coordinates has degree at
most $3d$ and its double bounds every pole
divisor here. Constants contribute zero
in (5). The area formula on each remaining
label gives
$
 integral_(Y inter {abs(f_i)>e^(-T)/5})
       frac(norm(grad f_i)^2,abs(f_i)^2)
   <=12d integral_(e^(-T)/5<abs(u)<e^T) frac(dif A(u),abs(u)^2)
   <= C d T .
$
Here $dif A$ is planar area. Critical values
form a finite set and do not affect the
integral. Thus take $B=C B_0$. In particular
the integral near a pole of a coordinate
does not require any bound on its principal
part.

The common argument for the dictionary is
$(Z,Z dot Z)$ in $CC^4$. Use $A=C ell$.
Apply Theorem 2 with $p=1$, $D=hat(X)$ and
positive input directions. Its common exit
list captures at least $exp(-C b B_0)$
from each qualifying mark. Sum over these
marks and apply page two to each packet,
bounding by the sum over all marks if
needed. This proves (2).

The same reasoning with Theorem 2 directly
allows $q$ arbitrary fixed omissions per
model and $r_0$ simultaneous small labels.
The index sets can vary between models and
the small labels can vary from point to
point.

#pagebreak()
= What the test allows

For example fix $L=O(ell)$ and use any of
the regions on page two with $log(1+F)=o(n)$.
Suppose the models on page six at the marks
of interest have
$
 T=O(ell), quad A=O(ell), quad r_0=O(1), \
 q=o(n), quad p>=c>0, quad B=o(n/ell^3).
$
Then all these marks together cost $exp(o(n))$.
Indeed take $b/ell^2$ tending to infinity
sufficiently slowly as on page four.
It suffices that the model can stop on the
artificial boundary specified on page six.
The area available in other parts of a
continuation of the model can be arbitrary.

In (1) the loss on replacing (13) by a
direction comparison can be substantial.
Even errors larger than the whole absolute
size of an individual $G_i$ are allowed by
(6) if the directions still agree to within
the required angle. A common rotation can
also have nontrivial winding. One still
needs the same dictionary and the estimates
on the model over the domain in use.

The area of the actual polar curve in *one*
packet from the #pa is insufficient as an
input here. On the whole component the
logarithm of the available bound on total
area can be linear in $n$. Nor does (1)
follow just from small distance to the
image of an algebraic curve. A choice of
nearby values can jump between unrelated
branches. The task of producing models
through the full motion, or bounding the
cost of those changes, remains open.
