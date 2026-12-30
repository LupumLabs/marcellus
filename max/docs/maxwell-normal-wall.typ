#set document(title: "A movable normal wall for Coulomb sign tests")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 15.25pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area estimates]
#let cp = link("maxwell-complex-planes.typ")[complex plane theorem]
#let am = link("maxwell-active-minors.typ")[active minors]
#let cc = link("maxwell-cone-clearance.typ")[cone clearance theorem]
#let pas = link("maxwell-pair-ascent.typ")[pair ascent]
#let pj = link("maxwell-pair-jensen.typ")[pair comparison]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair theorem]
#let pd = link("maxwell-projection-disks.typ")[projection disks]
#let mt = link("maxwell-majority-transfer.typ")[majority transfer]
#let gm = link("maxwell-root-mass.typ")[root mass theorem]
#let ps = link("maxwell-packet-surface.typ")[packet surface estimates]
#let dp = link("maxwell-distance-priority.typ")[distance priority]
#let gl = link("maxwell-green-levels.typ")[Green levels]
#let ee = link("maxwell-exit-exceptions.typ")[exit exceptions]
#let aw = link("maxwell-active-witnesses.typ")[active witnesses]
#let dd = link("maxwell-dormant-distances.typ")[dormant distances]
#let diam = math.op("diam")
#let dbar = $overline(partial)$
#let grad = math.nabla
#let card = math.op("card")

= A movable normal wall

A small distance square defines a thin
region around a complex Coulomb cone.
A projection onto the cone can lose the
very variable needed to keep a sign test
inside this region. We retain the normal
variable and choose a model with two
transverse equations through the full
spatial chart. We can move the lower
wall of the region and prescribe its
logarithmic width down to inverse
polynomial size.

The cost of the test is sensitive to the
depths of the *other* retained poles.
The distinguished depth enters through
a logarithm. There is no lower bound on
the omitted distance squares in terms of
any of these parameters. We prove a
second version for a pair of deep poles.

Under the level ratios and inverse polynomial
diameters on pages twenty-two and twenty-three,
some charge of polynomial log strength depth
reaches log distance depth above $n^(1-epsilon)$
for every fixed $epsilon>0$. We also quantify
the obstruction to further ascent near
a maximum, including a restriction on the
variation of that maximum across levels.
The results are on paper.

#pagebreak()
= Data and costs

Fix $A>=1$ and $a>=2$. Put $ell=log(n+2)$,
$n>=4$. Take $n$ real sites in the unit ball in
three dimensions. Each four distinct columns
among
$
             (1,p_l,norm(p_l)^2), quad (0,0,1)
$
must have least singular value at least
$e^(-A ell)$. The middle block in the last
column is zero. Use complex charges
$0<abs(q_l)<=abs(q_1)=1$, $D_l=-log abs(q_l)$.
Use bilinear products and Hermitian norms,
$
 z in CC^3, quad u=z dot z, quad b_l=p_l-p_1, \
 G_l=1-2b_l dot z+norm(b_l)^2 u=v_l^2!=0, quad v_1=1, \
 s_l=-log abs(G_l), quad C_l=(z-u b_l,z times b_l), \
 W_l=q_l C_l/v_l^3, quad H_I=sum_(l in I) W_l .
$
Write $H$ for the full sum.

Take a compact metrizable family $cal(X)$
with continuous $(z,(v_l)_l)$ as here and
$norm(z)<=n^a$. Use any test disks in the
family on which these coordinates are
holomorphic. A window specifies directions
for the roots, with tolerance $pi/5$ in angle.

Take $R>=n$ and a retained list $I$
containing one. For $0<=T<=n$ put
$
 X=T+n^(2/3)ell+log R, \
            E=C (X+ell sqrt(n ell X))ell^2 .                quad (1)
$
Changing constants $C$ may depend on $A,a$.
All conclusions hold for sufficiently large
$n$ in terms of the fixed parameters.

#pagebreak()
= The wall theorem

Take a depth $x$ and bounds as follows.

+ For one label $j in I$ other than one,
  put $x=s_j$. Require $s_l<=T$ on
  $I without {j}$.
+ For no wall take $x=0$, requiring
  $s_l<=T$ on $I$.
+ For two distinct labels $i,j in I$
  other than one take $x=s_i+s_j$,
  $T=0$. Use instead the requirements
  on the next page.

In all cases suppose on $cal(X)$
$
 s_l<=R quad (l in I), quad norm(H_I)<=e^(-n^c R),          quad (2)
$
with $c$ a sufficiently large *fixed* power
depending only on $A,a$. Take
$
           x<=m, quad abs(m)<=2 R, quad n^(-a)<=tau<=4 R .
$
For no wall set $m=0$, $tau=1$. Fix a start
$Q in cal(X)$ with $x(Q)>=m-10^(-6)tau$.

*Theorem 1.* There is a continuous
$w:cal(X) arrow.r [0,1]$, subharmonic on the
test disks, such that
$
  w(Q)>=e^(-E), quad w>0 ==> x>=m-tau/10 .                  quad (3)
$
The full tuples of roots on its positive
set are covered by at most $e^E$ windows.

Neither the lower bounds for $abs(G_l)$
nor the membership of $l$ in the field in
(2) extend to omitted labels. Their roots
are still included in the output windows.
In the single case $j$ is retained even for
an arbitrarily small contribution $W_j$.

#pagebreak()
= The two-contact option

For this option set $K_0=C_0 ell^9$ with
$C_0$ sufficiently large depending on $A$.
Require $s_i,s_j>=K_0$ on $cal(X)$. Require
some $0<=D<=R$ such that every retained
exterior label $l in I without {1,i,j}$
satisfies
$
               D_l<=D quad "or" quad D_l>=D+20K_0 .
$
At most $ceil(sqrt(n))$ of these labels
may be in the latter class. There are no
such restrictions on the charges at $i,j$.
We pay for the latter class individually
on the retained graph. On this graph the
other retained exterior signs are tested by
the #cc.

== Why the normal coordinate is affordable

When $R$ is polynomial and $T=n^(1-epsilon)$
with $0<epsilon<1$, (1) gives
$
       E<=C (n^(5/6)+n^(1-epsilon/2))ell^4 .
$
For $T=o(n/ell^7)$ and $log R=o(n/ell^7)$
it gives $E=o(n)$. We will use one
polynomial perturbation whose logarithmic
precision costs at most $n^C R$. Its
selected curve area costs $exp(C X)$.
Only the second cost is used directly in
the sign count.

We follow the construction of the #pas
with two changes. We impose the wall on
the actual normal coordinate independently
of all omitted roots. We also let the
squares of the omitted roots vanish on
the model. This will require an absolute
error estimate when identifying signs.

#pagebreak()
= The retained graph

Use the graph in $(z,(v_l)_(l in I))=Z$
requiring only the retained squares to be
nonzero. Write $J$ for the singleton,
empty set or pair defining $x$. Put
$
   N=ceil(n^2/tau), quad
   Y=e^(-N m-8) product_(l in J) G_l^(-N).
$
Then $N<=2 n^(a+2)$, $N tau>=n^2$ and
$abs(Y)=e^(N(x-m)-8)$.

Use the auxiliary list $A_0$ with maximum
norm between blocks, containing
$
    z/n^(a+2), quad (e^(-R-8)/G_l)_(l in I), quad Y .
$
In the first two cases add the block
$(e^(-T-8)/G_l)_(l in I without J)$. For
two contacts add instead
$
             e^(K_0/2) G_i, quad e^(K_0/2) G_j, quad
                        e^(D+K_0) H_I .
$
Use Euclidean norms inside vector blocks
other than the indexed lists of reciprocals.
On $cal(X)$ we have $norm(A_0)<=1/100$.

Work on $norm(A_0)<4$. We have
$s_l<=R+10$ on $I$, with $T+10$ in
place of $R+10$ where the extra reciprocal
is used. All retained roots continue on
charts in $z$ of radius $exp(-C R)$,
with small relative change, by polynomial
bounds on $z$ and the polynomials $G_l$.
On smaller charts the functions of $A_0$,
the retained roots and field, and their
first two derivatives have bounds
$exp(n^C R)$ by these formulas and
Cauchy's estimates. The powers in $Y$
are polynomial even at the narrowest wall.

#pagebreak()
= Selecting the ordinary signs

We construct $0<=Z_1<=1$ on $norm(A_0)<3$
with plurisubharmonic logarithm,
$
  log Z_1 (Q)>=-10^(-5), quad
  log Z_1>=-1/5 ==> Z " uses one of " e^(C X)
                                   " windows".               quad (4)
$
Only retained roots are specified in (4).
Require Lipschitz bound $exp(n^C R)$ on
charts about $norm(A_0)<=5/2$. The function
may use $Q$.

In the single and no wall cases take
the cyclic order in
#link("maxwell-contact-transfers.typ")[contact transfers]
restricted to $I without J$. Rotate
$u_l=alpha_l v_l$ by constants of modulus
one so $u_l (Q)>0$. Put
$
 W=product_(l arrow.r k)
     lr((abs(frac(1+u_l/u_k,2))^2+n^(-4)))^(1/2) .
$
Then $W(Q)>=1$ by the arithmetic and
geometric mean inequality around the cycle.
We have $log W<=C_1 X$ by pages eleven
and twelve of #am. In fact the variation
of $log abs(v_l)$ around the cycle is
$O(n^(2/3)ell+T)$ by integrating the crossing
bound for modulus thresholds down to a
small inverse polynomial. Below this level
at most three roots contribute. This uses
the four-column estimate on page four of
the #pa on the polynomial spatial range,
independently of the field.

Take
$
                 Z_1=(e^(-C_1 X) W)^(1/(10^5 C_1 X)) .
$
Its log has the required sign of curvature
and the derivative bound follows from the
regularization and the reciprocal bounds.

#pagebreak()
= The window count

To check (4) it suffices to count the windows
at $W>=e^(-C_2 X)$ for any fixed $C_2$.
Divide $W^2$ edge by edge by the factors
$
               frac(abs(u_l)^2+abs(u_k)^2,2abs(u_k)^2) .
$
Their product is at most $e^(C X)$ by the
variation estimate. Choose one determination
of each square root by a fixed half-open
argument. Writing $epsilon_l$ for the signs
relative to it, the new factors are
$
      frac(1+epsilon_l epsilon_k d_(l k),2)+O(n^(-4)),
                      quad -1<=d_(l k)<=1 ,
$
where $d_(l k)$ is twice the real inner
product of the rotated reference values
divided by the sum of their squared moduli.

Round each $d_(l k)$ to mesh $1/n$ in
$[-1,1]$ and add $2/n$ to each resulting
factor to dominate the errors. For fixed
rounded data the sign sum of this product
is bounded by an absolute constant. In
the expansion only the empty and full
selections on the cycle survive, including
a cycle of length two. A singleton needs no
estimate. Each sign word used here contributes
at least $e^(-C X)$.

The joint list of rounded data and angular
sectors of width $pi/8$ of reference roots
has polynomial size by the sign condition
argument of #am on page twelve. Each
comparison eliminates at most two radicals
of bounded degree in fixed dimension.
This gives (4) on the cycle. For $j$ when
present allow a fixed subdivision of the
circle at constant extra cost.

#pagebreak()
= Selecting at two contacts

If $card I<=ceil(sqrt(n))$, use $Z_1=1$
and subdivide each circle separately.
Otherwise apply the #cc on *just* the
retained graph. Its site count is $card I$,
so $2A$ suffices for its margin. Take its
parameter $M=n+2$ and failure exponent ten.
We choose $C_0$ on page four large enough
that the threshold there in the cone
estimate is at most $K_0/40$.
Its depth gap holds, and on $norm(A_0)<4$
$
  s_i,s_j>=K_0/2-log 4, quad
                    norm(H_I)<4e^(-D-K_0).
$
Thus $20K+log 4<=K_0$ for its threshold
$K$, giving (3) there.

Use the half-planes centered on the
directions at $Q$ for the tested roots.
Pages three and four there give a
plurisubharmonic $0<=h<=1$, at least
$1-(n+2)^(-10)$ at $Q$, supported up to
the angular tolerance $pi/6$ on a list of
$exp(C ell^3)$ windows for these roots.
On $norm(A_0)<3$ smooth by a nonnegative
radial probability kernel in $z$ of radius
$exp(-n^C R)$, using local continuation
from each center. The charts on page five
allow this with angle changes below $1/100$.
As on page seven of the #pas, this gives a
smooth plurisubharmonic $h_1>=h$ with
$h_1<=1$ and derivative bound $exp(n^C R)$.

Set $Z_1=e^(h_1-1)$. For $h_1>0$ the
original list applies with tolerance $pi/5$.
Add one, $i,j$ and the at most $ceil(sqrt(n))$
remaining roots by subdivision. This proves
(4) in the last case too.

#pagebreak()
= A transverse minor

Apply the #cp to $H_I$ at $Q$ with log
bound $C R$. Site separation follows by
subtracting two site columns. The strength
and chart conditions use the anchor,
$abs(q_l)<=1$ and (2). The theorem allows
all choices of branches, $u=0$ and even
a single retained site.

In its real orthonormal frame write
$z=(y,t)$ with $y in CC^2$. Take its
defect $k<=n^C$, $q=k(k+6)$, and use
the matrix with columns the coefficients
through degree $q$ in $w in CC^2$ of
$
            w^nu H_(I,l)(y+w,t), quad abs(nu)<=q ,
$
where $l$ indexes the six field entries.
Write $chi$ for the vector of minors of
size $binom(q+2,2)-k$. We may take
$P_*=n^C R$ with
$
   Z_0=e^(-P_*) norm(chi)<=1, quad Z_0 (Q)>=e^(-2P_*) .
$
Indeed the theorem supplies one such
minor at $Q$. For the upper bound use
Cauchy's estimates on page five, also
bounding first derivatives by $exp(n^C R)$.
The logarithm of the number of minors is
polynomial in $n$.

Choose $U=n^C R$ with $2P_*<=U/10^5$ and
$U>=N tau$. On $norm(A_0)<3$ put
$
      Gamma=Z_0 Z_1^U (e^(-4)abs(Y))^(U/(N tau)) .          quad (5)
$
The powers are at least one. Thus $Gamma$
is continuous, has plurisubharmonic log,
takes values in $[0,1]$ and has Lipschitz
bound $exp(n^C R)$ on the required charts.

#pagebreak()
= The support of the cutoff

At $Q$ we have
$
 -log Gamma <= 2 U/10^5 + U (10^(-6)+12/(N tau))
                                                  <=U/1000 .
$
Use the compact set
$
 cal(T)={norm(A_0)<=5/2, quad Gamma>=e^(-U/5)} .
$
Compactness uses the spatial and reciprocal
blocks, with only retained roots specified.
Every point of $cal(T)$ has a minor of size
at least $exp(-n^C R)$ and lies in the list
of (4). On the part with $Gamma>=e^(-U/10)$,
the last factor in (5) gives
$
                       x>=m-tau/10+12/N .                   quad (6)
$
If nothing is omitted we may already use
$(1+10(log Gamma)/U)_+$ on $cal(X)$, with
value zero at vanishing $Gamma$. It satisfies
(3) and the window assertion.

== One common model

Use the #tp for the list $H_I$ and frame
of page nine, at the centers in $cal(T)$.
The required chart count holds by taking
a spatial mesh $exp(-n^C R)$ sufficiently
fine and including all choices of retained
branches. The number of charts is at most
$exp(n^C R)$ after increasing the power.
Thus we get a single pair $g$ of polynomial
combinations of $H_I$ with multipliers of
polynomial degrees and coefficients bounded
by one. Take $2<=K<=n^C$ bounding the local
transverse degrees including multiplicities,
the one-variable counts and the exponent
in its inverse estimate (5).

#pagebreak()
= Accuracy

Use a common bound $A_*$ for the logarithmic
costs of the charts, Lipschitz constants,
cylinders, boundary and inverse estimates
and perturbation allowances, with
$
                      U+n+K+10<=A_*<=n^C R .
$
This is possible by the linear dependence
on the input log scale in the #tp. Use the
scales
$
 Q_*=1+log K, quad J_*=ceil(frac(log(10K),log(1.005))), \
 P_s=1000^s K^C A_* quad(0<=s<=J_*), \
                        T'=1000 K P_(J_*) .
$
The power of $K$ is sufficiently large for
all uses below. We still have $T'<=n^C R$.

As on page twelve of the #pas take one
affine perturbation $g'$ bounded in change
by $e^(-T')$ on the charts and bounded
spatial range. Its curve $cal(C)$ on the
retained graph is smooth, without vertical
components over $t$, with
$
 norm(dif g'_1 and dif g'_2)>=e^(-C T')
          quad "on " cal(C) inter {norm(A_0)<=2}.            quad (7)
$
Here the norm uses the exterior product in
$z$ coordinates. The perturbation proof in
the #pd needs just the chart bounds and
the free affine perturbations, as detailed
on page twelve of the ascent argument.

Taking $c$ in (2) sufficiently large gives
$norm(g')<=2e^(-T')$ at actual points, by
the degree and spatial bounds. Thus on
$cal(T)$ they have a model root in the same
$t$ fiber within
$
             (2 e^(A_*-T'))^(1/K)<=e^(-40 P_(J_*))
$
by the inverse estimate. No choice above
used this power $c$ in its cost bounds.

#pagebreak()
= Selected area

Put $cal(R)=cal(C) inter cal(T) inter {norm(A_0)<=2}$.
We claim the conformally invariant estimate
$
 integral_(cal(R)) (
 norm(grad Z)^2+norm(grad A_0)^2+sum_l norm(grad G_l)^2)
                                     <=exp(C X).             quad (8)
$
For clarity we verify the changes to pages
thirteen through sixteen of the #pas.
The sum includes every omitted square.

Cover the polynomial spatial range by
polynomially many boxes of sufficiently
small inverse polynomial diameter. In a
box used, choose one point of $cal(R)$.
Leave as variables the at most three
retained roots whose moduli there are
below a fixed small inverse polynomial.
Use the four-column estimate as on page
six. The other retained roots continue
with angular oscillation less than $1/10$
on an inverse polynomial ball about this
point containing the box in its inner
quarter. One such radius works by the
polynomial derivatives of all squares.
By (4), each window allows at most one
choice for each continued root across
the box, since the opposite choices stay
at angular separation at least $pi-1/10$.
Thus each box costs at most $exp(C X)$
joint choices of the ordinary branches.

At each point assign a scalar coordinate
of $(Z,A_0,(G_l)_l)$ whose differential
has largest modulus on a unit tangent in
the $z$ metric. This modulus is at least
$1/sqrt(3)$. Its fiber equation with the
two model equations has determinant at
least $e^(-C T')$ in absolute value by
(7), using an orthonormal basis ending
in this tangent.

#pagebreak()
= Projection counts

Adjoin the quadratics for the at most
three extra root variables. Implicit
elimination gives an extra determinant
factor $2v_l$ per variable. Clear $v_l^3$
in each model equation for each extra root,
and likewise in a field coordinate when
used. For a reciprocal coordinate clear
$G_l$, and for $Y$ clear
$product_(l in J) G_l^N$. Each clearing
multiplies its row at a zero by the
clearing factor. As all retained
$s_l<=R+10$, the resulting determinant
has modulus at least $exp(-n^C R)$.

On the ball of page twelve times a polydisk
of polynomial radii in the extra variables,
containing the counted values in its inner
quarter, the cleared equations have modulus
at most $exp(n^C R)$. Use $D<=R$ for the
scaled field, the polynomial degrees,
$abs(m)<=2R$, the bounded coordinate targets
and the continued ordinary branches.
Cauchy's estimates and cofactors give
derivative bounds through order two and
inverse derivative bounds at counted zeros
of the same size.

Thus each box, branch choice and fiber
costs at most $(n^C R)^6$ points. Indeed
the inverse derivative normalization gives
disjoint isolation balls of radii
$exp(-n^C R)$. A single Taylor system of
degree $ceil(n^(C')R)$ approximates through
first derivatives on the inner half with
errors arbitrarily small on this log scale,
increasing $C'$ last. Contraction gives a
regular root per isolation ball. Apply Bézout
in at most six variables, as on page sixteen
of the ascent proof. The area formula with
$O(n)$ scalar coordinates of polynomial range
now gives (8) since $log R<=X$.

#pagebreak()
= The witness surfaces

Use the #mt with the actual family of page
two projected to $Z$. Its charts, cutoff,
scales and proximity are supplied on pages
five to eleven, with all the omitted roots
as weak signs. We specify how we obtain its
analytic inputs. We will replace its relative
sign comparison by an absolute comparison
with a small-modulus cutoff.

For the #gm use accuracy $10^(-6)$ in the
local cylinders of the perturbed pair.
The derivative and boundary bounds, both
root counts and stability under the affine
perturbation follow from pages ten and
eleven. Thus the continuous mass estimates
on page three of the majority argument hold,
increasing the power in $P_0$ if needed.
Its pages five through eleven give the
priority bands and the surfaces of majority
classes over $t$ with compact parts and
bordered domains as in (9) there. These
constructions precede the identification
of weak signs and use no estimates on the
omitted squares.

Use the #pd from page ten onward, at
precision $P_s$ for each such scale and
chart cost $A_*$. As on page seventeen
of the #pas the degree and mark counts
are at most $exp(C A_*)$. The equations
for the model have polynomial degrees
after clearing, including a variable
inverse to the product of the retained
squares. Zeros of omitted squares stay
in the graph. The auxiliary functions have
no role in these equations. The rectangle
bounds and chart radii are those of page
eleven. This gives (5), (6) of the disk
proof and its terminal matching, with
buffer $V_s=10^4 A_*^2 P_s$ as on page three
of the #ps.

#pagebreak()
= Descent and smoothing

For the representatives in the #ps on
pages four and five we have
$
            norm(A_0)<=2, quad Gamma>=e^(-U/5) .
$
Indeed their $Z$ coordinates are within
$e^(-6P_s)$ of the witnesses of (7) in the
majority proof. Use $norm(A_0)<=1.5$ and
$Gamma>=e^(-U/15)$ at these witnesses and
the Lipschitz estimates. Different choices
of retained roots at the same position
here are separated by $e^(-C R)$ or more.
The corrected minimum on pages six and
seven of the surface proof therefore gives
its superharmonic descent, input (10) of
the majority argument.

For signs, use pages seven through ten of
the surface proof with (8) on page twelve
here for the area. Regular representatives
belong to $cal(R)$ and each costs at most
one copy of its area per disk with bounded
overlap. Terminal sign representatives
are constant. In particular the proof needs
no further weight on $cal(C)$.

Write $P'=P_s$. For each omitted label
we get a smooth square $G=hat(G)_l$ within
$e^(-5.6P')$ of the witness square, given by
the *same* linear form as $G_l$ on one
smooth five-vector for all labels. For
$delta=n^(-C_3)$ sufficiently small there
are at most three moduli $<=delta$ by
the four-column estimate with slack.
Their sector words, including zeros, have
polynomially many possibilities by the
fixed-dimensional sign conditions on
the five-vector. We drop the first lower
bound in (8) of the surface proof.

#pagebreak()
= Energy away from zeros

For the Green function $g_q$ of any
interior pole of the bordered domain
$O$, equations (9) through (12) of the
surface proof give
$
 abs(dbar G)^2+abs(Delta G)<=eta=e^(-4P') cal(R)_0, \
    sum_l integral_O norm(grad hat(G)_l)^2<=e^(C X), \
            integral_O (1+g_q) cal(R)_0<=e^(P'/3) .
$
Here $dbar=frac(partial,partial overline(t))$,
$cal(R)_0$ is the sum of scaled disk cutoffs
there, and the sum uses omitted labels.
The Green function is zero on other
components. These estimates only use
absolute approximation. For each square
$
       integral_(abs(G)>=delta/5) g_q
                    frac(norm(grad G)^2,abs(G)^2)<=C ell^2 . quad (9)
$
Indeed use page eleven of the surface proof
with $L_*=log(1/delta)$, increasing $C_3$
to include the polynomial upper bound.
As on pages twenty-eight and twenty-nine
of #am the smoothed positive-part square
of $log abs(G)+L_*+3$ is extended by zero
near $G=0$. All derivatives used are
supported where $abs(G)>=e^(-4)delta$.

For arbitrary constants $abs(c_l)<=1$
and choices $w_l^2=hat(G)_l$, form
$
   Z'_l=phi(w_l/sqrt(delta)), quad
                  K_c=sum_l abs(Z'_l-c_l)^2
$
with $phi$ from page six of the #gl. It
gives direction at $abs(G)>=delta$ and
zero up to $delta/4$. Thus $K_c$ ignores
both choices near zeros.

#pagebreak()
= The sign estimate on the surface

In local choices $abs(Delta K_c)<=F_0$ with
the smooth majorant of page twelve of the
#ps, for which
$
      integral_O F_0<=e^(C X), quad
                     integral_O g_q F_0<=C n ell^2 .        quad (10)
$
Indeed its gradient terms use (9), with
the cutoff vanishing below $delta/5$.
The error $C n eta/delta$ costs less than
one by page sixteen.

Use pages nineteen through twenty-two of
#dp as on pages thirty and thirty-one of
#am. The boundary data $f$ on $partial O$
from page eleven of the #mt have harmonic
mean at least $p=1/(100 Q_*)$ at each launch
in this band and scale. For an input window
the sign test is between zero and one,
bounded by $f$ on the boundary and invariant
under flips at $abs(G)<=delta/4$. It is
continuous over all choices and subharmonic
in local evaluations, ignoring near-zero
labels locally at zeros. It is at least
$e^(-E_0)$ at these launches matching the
input directions within $pi/4$ for labels
with $abs(G)>delta$. Its positive set uses
at most $e^(E_0)$ lists of directions at
tolerance $pi/8$ there, where
$
                  E_0=C (X+ell sqrt(n Q_* X))ell .           quad (11)
$
For the upper comparison take a regular
height between $2V_s$ and $2V_s+1$. As
on page thirteen of the surface proof the
upper region lies on one section with a
fixed transverse witness coordinate.
Thus each square varies by less than
$delta/100$ there. Allow both signs on the
at most three small labels at the launch.

#pagebreak()
= Checking the loss

For (11) use
$
                   b=max(2,ceil(ell sqrt(frac(n Q_*,X)))) .
$
The band construction on page fourteen
of the #ps, using (10), needs $O(b X)$
jumps down to height $exp(-C X)$ and exit,
since $log V_s<=C X$. Its penalty budget
is $O((1+n ell^2/b)/p)$ by the Green tents.
The same Poisson solutions with source
$F_0$ work since adding them to $K_c$ gives
superharmonic functions in local choices.
The invariance at small squares in the
history maxima is exactly the construction
on page twenty-one of #dp. Its comparison
gives a lower bound $2^(-O(b X))p/4$,
including taking finite maxima over starts.
Each sector record uses the polynomial
list of page fifteen and the additional
errors by jump and label on page twenty-two
of that argument. Thus the logarithmic
cost is
$
            C (b X+(1+n ell^2/b)/p) ell<=E_0
$
with the constant in (11) sufficiently
large. For the records one may assume
$X<=n$, since otherwise (3) follows with
a direct cutoff by (5), (6), recording
all signs individually. In particular
the jump indices cost $O(ell)$ per error.

At attachments as on page ten of the #mt
we have $abs(v_l^2-hat(G)_l)<delta/1000$
from the witness comparison on page
fifteen and the polynomial derivatives of
$G_l$. Choose the closest angular root
where $abs(hat(G)_l)>=delta/4$ and ignore
the choice elsewhere. This is continuous
as a choice down to $delta/5$ with angle
error below $1/100$ wherever needed.

#pagebreak()
= From the surface to the wall

Use these local evaluations at interior
attachments. The value is continuous and
subharmonic along the actual disks there,
as on page thirty-three of #am. In fact
the attachment is holomorphic by the
coordinate $t$. Where a square is zero the
function locally ignores its sign. This
replaces (12) of the #mt with the absolute
comparison of page eighteen here.

At a boundary attachment in the open
range of priority on page thirteen of that
argument, $f=0$ by its witness comparison.
Thus extension by zero is continuous and
subharmonic on the disks there by compactness
of the attachment relation and nonnegativity.
The angular slack takes input tolerance
$pi/5$ to $pi/4$, output tolerance $pi/8$
to $pi/5$. Fill up to three free labels
and their indices by subdivision at
polynomial cost. This verifies exactly the
band conclusions needed on pages thirteen
and fourteen there, with (11) and all
omitted roots tested.

Use the finite recursion on page fourteen
with an input window centered at $Q$ on
the omitted roots. By page ten here this
is a start. The resulting weight is at
least one there and supported in
$Gamma>=e^(-U/10)$. Its upper bound and
number of output windows on omitted roots
are at most $exp(C Q_* E_0)$. Divide by this
upper bound and use (4) for retained roots.
Since $Q_*=O(ell)$ this gives (1) and (3),
completing the proof of Theorem 1.

#pagebreak()
= Consequences on a polar curve

We give the precise exit comparison. Use
the polar curve, levels and marks of pages
two and three of #ee, with $L=A ell$ and
the data of page two. Thus on the normalized
polar cut by two rows on $H$ we take
$Omega={norm(H)<r}$, $1<r<2$ regular.
Use $g$ the sum of positive Green functions
in $Omega$ with one mark on the positive
sheets per off-site physical equilibrium.
By those pages and the #pa we have
$
 norm(z)+max_l (abs(G_l)+norm(W_l))<=n^C, \
               s_l<=D_l+C ell, quad norm(H)<=2e^(-g).       quad (12)
$
Choose $a$ large enough after $A$ for the
spatial bound.

Take a component $V$ of $g>F$ for $F>0$
regular. Tests on $overline(V)$ use its
interior disks. One may impose the walls
as follows.

+ For one label use the part $x>=m-tau$.
  Require $x<=m$ and the other hypotheses
  of Theorem 1 on this closed part alone.
+ For two labels impose also $s_i,s_j>=K_0$.
  Require $x<=m-tau/5$ wherever an added
  wall is at equality on this part.
+ For no wall use all of $overline(V)$.

One may take just the closure of an open
component cut out by the strict lower tests.
All positive boundary points of the weight
then belong to $partial V$ by (3).
By extension by zero in $V$ and boundary
comparison, some open packet has exit
probability at least $e^(-2E)$ from each
admissible start. We detail the argument.

#pagebreak()
= A cost in levels

Enlarge the output windows to open
half-plane packets. The harmonic extension
in $V$ of the boundary indicator of their
union dominates the weight on the interior
of its region. At positive boundary points
use the lower limit one by regularity of
$V$. At other boundary points use
nonnegativity. This also proves the
comparison without any regularity of
the internal boundaries. Now use (3)
and divide by the number of windows.

Take any connected subset $S$ of these
admissible starts with $g>=F'>F$ and
$diam z(S)>=d>0$. The list and test can
vary with the start, with uniform cost (1).
Equation (12) on page nine of #ee gives
$
          frac(F'-F,1+F)<=n^C e^(2E)
                         (n+log(n^C/d)) .                   quad (13)
$
In particular no estimate of sign variation
between launches is needed.

For a useful way to apply (13), take an
open connected component $V'$ of $g>F'$
inside $V$ with $diam z(V')>=n^(-b)$,
$b$ fixed. Suppose $x<=m$ throughout $V$
and
$
     sup_(V') x>=m-10^(-7)tau, quad R>=n .
$
Assume the remaining hypotheses of page
twenty on the entire indicated closed
part. In the pair case suppose further
that both individual depths at near-maximal
starts are at least $K_0+1$.
Then we can take
$
                           d=e^(-4R)                          quad (14)
$
in (13), by the following elementary argument.

#pagebreak()
= Moving a launch

Take a point of $V'$ with
$x>=m-2 dot 10^(-7)tau$. Join it by a path
in $V'$ towards a point at distance at least
$n^(-b)/3$ in $z$. Use the path up to its
first displacement $e^(-4R)$. The initial
moduli of the marker squares are at least
$e^(-R)$ by hypothesis. Their changes along
this segment are bounded by $n^C e^(-4R)$
by (12) and the polynomial formulas.
Thus each of the depths changes by at most
$n^C e^(-3R)$, less than $10^(-8)tau$.
This supplies the connected set of starts
in (14). For two contacts we require the
initial point to lie in the indicated part
with the stated slack at the individual
walls. For no wall use $V'$ itself.

== Negligible terms

Fix $d_0>0$. Use a regular level
$F_0>=e^(d_0 n)$ and a component $V$
as above with $F>=e^(d_0 n) F_0$ and
$diam z(V)>=n^(-b)$. Here and below
$b$ is any fixed positive constant.
For any fixed $a$ as on page twenty there
is a fixed $C_*$ depending only on
$A,a,d_0,b$ such that the list
$
                      I_*={l:D_l<=n^(C_*)}
$
has on $overline(V)$, for every $I$ with
$I_* subset.eq I$,
$
                    norm(H_I)<=e^(-n^c n^a) .              quad (15)
$
Indeed apply page three of #aw with
exponent $c+a+2$ and rate $d_0/2$ to
$overline(V)$, and use (12). The power
$c$ is already fixed by Theorem 1.

#pagebreak()
= One polynomially bounded contact

In particular use $R=n^a$, any
$j!=1$ and $I=I_* union {j}$. Assume
$
      s_j<=m<=n^a, quad abs(m)<=n^a, quad n^(-a)<=tau<=n^a
$
throughout $overline(V)$ for the upper
bound on $s_j$. Suppose
$
      s_l<=T quad (l in I_* without {j})
                 quad "where" s_j>=m-tau                     quad (16)
$
on $overline(V)$, with $0<=T<=n$.
For $V'$ as on page twenty-one with
$sup_(V') s_j>=m-10^(-7)tau$, (13) gives
$
                  log frac(F'-F,1+F)<=2E+C ell .             quad (17)
$
This is a normal wall at arbitrary charge
depth $D_j$. The only lower bound on an
omitted square is that it is nonzero.
Even (16) need only be imposed on this
single cap. In particular the ratio
cannot reach $exp(d_0 n)$ if
$T=o(n/ell^7)$.

*Corollary.* If $(F'-F)/(1+F)>=exp(d_0 n)$
and $V'$ has the indicated diameter, there
is some $j in I_* without {1}$ with
$
                      sup_V s_j>n/ell^8 .                    quad (18)
$
Indeed otherwise take $T=n/ell^8$, $I=I_*$
in the no wall case using (15). Equation
(13) with $S=V'$ gives (17), a contradiction.
In particular (18) exceeds $n^(1-epsilon)$
for any fixed $epsilon>0$ and all large $n$.
This assertion uses one fixed polynomial
strength cutoff for all such $epsilon$.

#pagebreak()
= Comparing polynomial maxima

We quantify when (16) follows from the
#pj. Use (15) on $V_0$ with its regular
level $F$ in place of $V$ on page
twenty-two. For clarity write $f_0=F$.
Use nested components $V_2 subset V_1
subset V_0$ at regular levels $f_2>f_1>f_0$,
with $diam z(V_2)>=n^(-b)$. Put
$
   m_r=max_(l in I_*) sup_(V_r) s_l quad (0<=r<=2), \
   log frac(f_(r+1)-f_r,1+f_r)>=n^rho quad (r=0,1), \
               5/6<rho<1 .                                  quad (19)
$
Dependence on $rho$ is allowed below.

*Proposition.* If $m_1<=n^a$, then
$
             m_0-m_2 >= c_1 n^(2rho-1)/ell^7                 quad (20)
$
for some fixed $c_1>0$.

To see this take any pair $i,j$ of distinct
nonanchor labels of $I_*$. Apply pages
three through six of the #pj to the first
step in (19), with fixed $0<theta<rho-3/4$.
Every label here has $D_l<=B=ceil(exp(n^theta))$
for large $n$. Use the basic region in
$V_0$ of $s_i,s_j>K$, $K=C_2 ell^9$ as
there. Write $M=max(m_0,K+1)$. Outside
the exceptional balls, (6) there gives
on $V_1$
$
                     s_i+s_j<=M+K+4/B .
$
Indeed take $X_i=X_j=M$ on the internal
boundary. If either depth is at most $K$,
the estimate already follows.

#pagebreak()
= The cost of a change of maximum

On all of $overline(V_1)$ we therefore
have
$
                         s_i+s_j<=M+K+1 .                    quad (21)
$
As on page twenty-four of the comparison,
approach within $e^(-2B^2)$ in $z$ outside
the exceptional balls using connectedness
and the diameter bound. Their total radii
are at most $exp(-exp(n^rho/2))$. At this
proximity the change in either depth is
$o(1)$ by (12) and the fixed polynomial
bound on $D_i,D_j$. Extend by continuity.

Suppose $Delta=m_0-m_2<c_1 n^(2rho-1)/ell^7$,
taking $c_1<=1$. If $m_1<=2K$ use the
no wall case on $V_1$, getting a contradiction
from (13) with $T=2K$ since $rho>5/6$.
Otherwise use a label $j$ attaining $m_2$
in the maximum over labels when $m_2>0$.
If $m_2=0$ use any nonanchor label of
$I_*$, which exists since $m_1>2K$.

Put $m=m_1$, $tau=10^8 (Delta+C_3 ell)$.
Take $C_3$ large enough for the lower
bound $s_j>=-C_3 ell$ in (12). Then
$sup_(V_2) s_j>=m-10^(-7)tau$ in every
case with the choice at $m_2$ when
positive. We have $tau<=n^a$. By (21),
(16) holds on $overline(V_1)$ with
$
                   T=K+1+Delta+tau<=n .
$

#pagebreak()
= What the powers give

Use (17) between $V_1$ and $V_2$. With
$R=n^a$ and this $T$ the right side is
bounded by
$
       C n^(5/6) ell^4+C Delta ell^2+
                               C sqrt(n Delta) ell^(7/2) .
$
Here the fixed powers of logarithms from
$K$ are absorbed in the first term. For
$c_1$ sufficiently small the displayed
sum is less than $n^rho$, a contradiction.
This proves (20).

The exponent of the variation in (20)
records a limitation of this comparison.
For instance using $asymp n^alpha$ intervals
of log ratio $asymp n^(1-alpha)$ with
$0<alpha<1/6$ permits summing a lower
bound of order $n^(1-alpha)/ell^7$ for
disjoint pairs of intervals if all middle
maxima are polynomially bounded as stated.
Indeed replace $n^rho$ in (19) by a fixed
positive multiple and change $c_1$ in (20).
This argument alone cannot exclude a
total change of order $n$ or larger.
Also $C_*$ in the definition of $I_*$
is chosen *after* $a$. An upper bound
$m_1<=n^a$ need not follow from the
definition of this list.

== Why these regions matter

For a count at least $e^(delta n)$ with
$delta>0$ fixed, page ten of #ee gives
regular upper levels of size at least
$e^(delta n/2)$ and components of inverse
polynomial diameter carrying at least half
the marks in total. For $d_0$ sufficiently
small in terms of $delta$, one has room
below these levels for the comparisons on
pages twenty-two to twenty-five.

#pagebreak()
= Larger caps with one retained list

There is a complementary choice for which
we can impose an upper bound on *all*
retained depths simultaneously. Use $V,F_0,F$
as on page twenty-two. Put
$
    E_*=exp(C (n+2)^(5/6) ell^C), quad R_0=10E_*
$
with $C$ sufficiently large for Theorem 2
on page six of #dd. Thus for
$B_*=exp(d_0 n/2)$
$
  s_l<=2E_* quad (D_l<=B_*), \
  norm(H_({l:D_l<=Y}))<=e^(-Y/6)
                              quad (10E_*<=Y<=B_*)           quad (22)
$
on $overline(V)$. No bound on $s_l$ for
$D_l>B_*$ is used in what follows.

Take $c$ from Theorem 1, enlarged to an
integer at least four. Use disjoint bins
$
 [S,n^(c+2) S), quad S=R_0 n^((c+2) r),
              quad 0<=r<ceil(sqrt(n))
$
with integer $r$. One contains at most
$ceil(sqrt(n))$ of the $D_l$. Fix it.
Choose $D in [S,2S]$ so that no $D_l$ lies
in $[D,D+20K_0]$. This is possible since
$n dot 20K_0<S$. Put
$
             R=2 S, quad I={l:D_l<=n^(c+1) S}.
$
Then $log R=O(n^(5/6) ell^C)$ and
$n^(c+1) S<=B_*$. Consequently (22) gives
(2), since $n^(c+1) S/6>=n^c R$.
The gap and size conditions on page four
hold for *every* pair in $I$ other than
one. These choices work also on every
nested subdomain of $V$.

#pagebreak()
= One-step restrictions

Let $V'$ be as on page twenty-one with
$
                  log frac(F'-F,1+F)>=n^rho, quad
                              11/12<rho<1 .                   quad (23)
$
Use the list from page twenty-seven and set
$
    M=max_(l in I) sup_V s_l, quad
    P=max_(i,j) sup_V (s_i+s_j) .
$
Use distinct nonanchor labels in the pair
maximum, with $P=-infinity$ for an empty
choice. Write $M',P'$ for the same quantities
on $V'$.

By the no wall comparison as on page
twenty-three, for some fixed $c_4>0$ we
have the bound
$
                     M>=c_4 n^(2rho-1)/ell^7 .               quad (24)
$
The stronger threshold $n/ell^8$ applies
when the log ratio is bounded below by
a positive multiple of $n$.

Indeed if (24) fails use $T=c_4 n^(2rho-1)/ell^7$
in (13) with no wall. In the logarithm of
its right side, $log R$ costs at most
$O(n^(5/6) ell^C)$ in $X$, hence at most
$O(n^(11/12) ell^C)$ in (1). The remaining
cost is below $n^rho/2$ for $c_4$ sufficiently
small, giving a contradiction. The stronger
assertion follows identically with (1)
and $T=n/ell^8$ for the larger ratio.

#pagebreak()
= Comparing the two maxima

In fact under (23), for some fixed $c_5>0$,
$
       M-M'+(P-M)_+ >= c_5 n^(2rho-1)/ell^7 .                quad (25)
$
Otherwise put $m=M$ and use
$tau=10^8 (M-M'+C_3 ell)$ as on page
twenty-five, taking $C_3$ sufficiently
large. By (24) and $c_5<c_4/2$ we have
$M'>0$. Take $j$ attaining $M'$ in the
maximum over labels. On the single cap
$s_j>=m-tau$ every other retained depth is
bounded by
$
                     T=tau+(P-M)_+ .
$
This uses the definition of $P$ for
nonanchor labels. Under the proposed
failure $T<=n$ and the logarithm in (13)
with (14) is less than $n^rho$, for $c_5$
sufficiently small. Indeed the extra cost
from $d$ is at most $O(ell+log R)$.
This proves (25).

For the pair maximum we have
$
  H_0=P-M-K_0>=4 ==> P-P'>=10^(-8) H_0 .                    quad (26)
$
Otherwise take $m=P$, $tau=H_0/2$ and
a pair attaining $P'$ in its maximum.
Both individual depths are at least
$K_0+H_0/2$ on the sum cap, so the
individual lower walls are absent. The
launch condition of page twenty-one
holds. The two-contact option and (13),
(14) with $T=0$ give log ratio at most
$O(n^(11/12) ell^C)$, contradicting (23).

#pagebreak()
= Scope of the comparison

For example (25), (26) imply that either
the single or the pair maximum drops
by at least a fixed positive multiple of
$n^(2rho-1)/ell^7$ across (23). Indeed if
the first term of (25) pays less than half,
then $P-M$ pays at least half and the
subtraction of $K_0$ is negligible.

A further use of (26) is to bound the
positive excess of a pair above the earlier
single maximum. With the same list, take
$r$ successive comparisons as in (23),
with the same diameter requirement at
the end. Write $P_r$ for the final pair
maximum and $M$ for the initial single
maximum. Then
$
    P_r<= M+K_0+4+
                 (1-10^(-8))^r (P-M-K_0)_+ .
$
Indeed the current single maximum never
increases. Until the excess is at most
four, (26) contracts it by at least the
stated factor. Afterwards use monotonicity
of the pair maximum.

This contraction does not give (21) for
the entire list of page twenty-seven at
the costs used here. Its initial excess
can be bounded by $R$, but $log R$ in the
construction can exceed the available
number of steps at log ratios of order
$n^rho$ with a total log ratio of order
$n$. A lower wall on one pole while another
passes through a wide range of depths
remains a separate problem. We obtain no
unrestricted subexponential count.
