#set document(title: "Ascent with two Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pw = link("maxwell-polynomial-window.typ")[polynomial windows]
#let td = link("maxwell-transfer-depth.typ")[depth comparison]
#let ct = link("maxwell-contact-transfers.typ")[contact transfer test]
#let cc = link("maxwell-cone-clearance.typ")[cone clearance theorem]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let cp = link("maxwell-complex-planes.typ")[complex plane theorem]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair theorem]
#let pd = link("maxwell-projection-disks.typ")[projection disks]
#let mt = link("maxwell-majority-transfer.typ")[majority transfer]
#let ps = link("maxwell-packet-surface.typ")[packet surface estimates]
#let gm = link("maxwell-root-mass.typ")[root mass theorem]
#let gl = link("maxwell-green-levels.typ")[Green levels]
#let card = math.op("card")
#let ii = math.upright("i")
#let arg = math.op("arg")
#let grad = math.nabla

= Ascent with two contacts

We give a local subharmonic test for the
polar curve with fixed charges. The test
can be used while two prescribed distance
squares are small. The depth to be increased
is a weighted sum of their logarithmic
depths with a subtraction for the other
labels. There is no restriction on how small
the other charges can be.

The #cc detects the winding of all labels
above a strength cutoff, using very high
precision of the field. The field is small
enough for this on a model retaining *more*
charges than we need to test. A choice of
cutoff leaves only a short list of retained
signs uncontrolled. We pay for those signs
in an area estimate, then use a separate
test for all the roots outside the model.

The construction adapts the #td and the
#pw. The area cost will use a selected part
of just one perturbed curve per comparison.
The common list of output windows will work
even when the perturbation, the transverse
frame and the starting point vary.

We prove the subharmonic assertion on paper.
It does not require regularity of the extra
walls of the region. It does not assert that
the two distance squares stay small until
the desired increase occurs.

#pagebreak()
= Configuration

Use pages two and five of the #pw. Fix
$A>=1$, $2/3<beta<1$, and an integer $B>=10$.
Set $ell=log(n+2)$, $L=A ell$, $T=n^beta$.
Use $n$ sites in the closed real unit ball
in three dimensions with every four distinct
columns among
$
             (1,p_l,norm(p_l)^2), quad (0,0,1)
$
of least singular value at least $e^(-L)$.
The infinity column has zero middle block.
Take complex charges with
$0<abs(q_l)<=abs(q_1)=1$ and set
$
 D_l=-log abs(q_l), quad S={l:D_l<10T}, \
 W={l:D_l>=10T}, quad h=max(L,max_(l in S) D_l), \
 K_*=n^(2/3)L, quad
        B(t)=frac(K_*+t,1+log(1+t/K_*)).
$
The argument distinguishes the function
$B(t)$ from the fixed integer $B$.

Use the normalized polar curve of the #pa
with
$
 z in CC^3, quad u=z dot z, quad b_l=p_l-p_1, \
 G_l=1-2 b_l dot z+norm(b_l)^2 u=v_l^2!=0, quad v_1=1, \
 s_l=-log abs(G_l), quad C_l=(z-u b_l,z times b_l), \
 H_E=sum_(l in E) frac(q_l C_l,v_l^3), quad
                      H=H_({1,...,n}).
$
Products are bilinear and norms Hermitian.
Let $Omega$ be any relatively compact open
part of the normalization with
$
   norm(H)<e^(-F) " on " overline(Omega), quad
                          F>=exp(ell^16).
$

#pagebreak()
= The local step

Fix distinct $i,j in W$ with $D_i,D_j<=n^B$.
Use $C_5$ from page seven of the #td. Take
integers $1<=M,alpha<=n^B$ and a real
$0<=X<=n^B$. Put
$
 Lambda=sum_(l!=i,j) (s_l+C_5 L), quad
             y=s_i+alpha(s_j-X)-Lambda/M .
$
Use an interior start $Q in Omega$ with
$y_0=y(Q)>=T/2$. Put $m=(1+10^(-6)) y_0$.
Take the component containing $Q$ in
$
  s_i>T/3, quad s_j>T, quad max_l s_l<n^(5B),
                   quad y<m, quad "in" Omega .               quad (1)
$
Require these strict inequalities at $Q$.
Use its closure $cal(X)$ in $overline(Omega)$.

Fix an input window matching $Q$.

*Theorem.* For all large $n$ there is a
continuous $w:cal(X) arrow.r [0,1]$,
subharmonic in the interior, with
$
                       w(Q)>=exp(-n/ell^3).
$
Where $w>0$, including on the boundary,
we have $y>=0.8 y_0$. The relative signs
from $Q$ have at most $C B(h)$ switches on
$S$. The tuples of all $n$ roots on the positive
set lie in a common list of at most
$exp(n/ell^3)$ output windows.

Each window specifies an angular center
for each root and allows distance at most
$pi/5$ from that center. The list works
simultaneously for all the starts, parameters
$X,M,alpha,y_0$ and regions $Omega$ for
fixed data on page two, pair and input.
Constants and thresholds may depend on
$A,B,beta$.

#pagebreak()
= Choosing a gap

Let $c>=2$ be a sufficiently large fixed
integer. It will be chosen after all
polynomial powers in the local estimates.
Consider $b=ceil(ell^14)$ disjoint bins
$
 [R,n^c R), quad R=n^(100 B+c r), quad 0<=r<b
$
with integer $r$. One contains at most
$n/ell^14$ of the $D_l$, counting labels.
Use that bin, with a fixed tie rule. Then
$
 n^(100 B)<=R<=exp(ell^(31/2)), quad F>=n^c R .             quad (2)
$
Indeed $log R=O((B+c ell^14)ell)$ for each
fixed $c$.

Choose $D in [R,2R]$ so that no depth belongs
to $[D,D+n^(10B)]$. For example use the first
of $n+1$ disjoint intervals of this length
in $[R,2R]$ which misses all depths. Fix
the candidate intervals in advance. Put
$
 P={l:D_l<n^c R}, quad N={1,...,n} without P, \
              V={l:D_l<=D}, quad J=P without V .
$
Thus $S subset.eq V$, $1,i,j in V$ and
$
                        card J<=n/ell^14 .                   quad (3)
$
We call $P$ retained and $V$ visible. Only
the signs on $J$ will be charged individually
in the area estimate.

The log precisions required of the field
will be at most $n^C R$ with powers independent
of $c$. Disk buffers may be polynomial in
this bound. Only their logarithms will
enter the cost. No field precision
proportional to the largest retained
strength depth is needed.

#pagebreak()
= Auxiliary coordinates

Work on the retained radical graph over $z$,
with all $G_l$ nonzero and just the roots
on $P$ specified. Take $A_0$ to be the
following list with maximum norm,
$
 z/e^(C_3 L), quad (e^(-C_4 h)/G_l)_(l in S), \
 (e^(-n^(5B)-8)/G_l)_(1<=l<=n), quad
                   e^(T/4) G_i, quad e^(T/2) G_j, \
                        e^(D+n^(8B)) H_P, quad Y ,
$
where
$
  Y=e^(-M(m+alpha X)-8) G_i^(-M) G_j^(-alpha M)
                  product_(l!=i,j) (e^(-C_5 L)G_l).
$
In particular $abs(Y)=exp(M(y-m)-8)$.
Use $C_3,C_4$ as on page seven of the #td,
large enough for the bounds below, and
$C_5$ so $s_l+C_5 L>=1$ for every label
throughout $norm(z)<=4e^(C_3 L)$. For the
first block take its Euclidean norm within
the maximum.

At actual points in $cal(X)$ the #pa gives
$
     norm(z)<=e^(C L), quad -C L<=s_l<=D_l+C L .
$
Consequently $T/2<=y_0<=4n^(2B)$, and
$norm(A_0)<=1/100$ on $cal(X)$. Indeed the
two upper tests are exponentially small
by (1), the reciprocal and $Y$ bounds
include their slack, and
$
 norm(H_P)<=e^(-F)+exp(-n^c R+2 n^(5B))
$
by (1), (2) and the strength depths on $N$.
This handles the scaled field block too.

#pagebreak()
= A test for the visible signs

Throughout $norm(A_0)<4$ take all choices
of the additional roots on $N$. They give
a finite covering because the reciprocal
block uses *every* label. At all these
lifts,
$
 s_i>=T/4-log 4, quad s_j>=T/2-log 4, \
 norm(H)<=C e^(-D-n^(8B))+exp(-n^c R+2 n^(5B)).
$
Indeed all $s_l$ are at most $n^(5B)+10$,
and the second term bounds the sum of
the omitted contributions with any signs.
The charges here are the original ones.

Apply pages three and four of the #cc
with parameter $n+2$ in place of its $M$,
failure exponent ten and the cutoff $D$
of page four here. Its depth threshold is
$O(ell^9)$, well below the two displayed
lower bounds. Its gap of twenty times
that threshold is available by the choice
of $D$, and the field bound is stronger than
its (3) for large $n$.

The set under consideration is open on the
full graph. Use the prescribed input
directions on
$V without {1,i,j}$, enlarging the input
windows there to open half-planes.
The plurisubharmonic test of that theorem
has values in $[0,1]$, is at least
$1-n^(-10)$ at matching points and
vanishes off a list of $exp(O(ell^3))$
windows on these labels with angular
tolerance $pi/6$.

Take its maximum over the lifts on $N$.
This descends to a plurisubharmonic
function $h_0$ on $norm(A_0)<4$ on the
retained graph by local holomorphic
continuation and finite maxima. Both
properties persist with the same list.

#pagebreak()
= Smoothing on the retained graph

On $norm(A_0)<=3$ we have branch charts
on balls of radius $e^(-C R)$ in $z$,
since every square has modulus at least
$e^(-n^(5B)-10)$ and the spatial range
is polynomial. All the $G_l$ vary by
small relative amounts, and roots on $P$
continue uniquely by ratios near one.
Directly from the formulas, $A_0$ and its
first two derivatives are bounded by
$exp(n^C R)$ on smaller such charts.
Indeed $D<=2R$, the powers in $Y$ are
at most $n^(2B)$ per factor, and the
strengths only contribute upper bounds.

Take one radius $r_0=exp(-n^C R)$ so small
that all balls of twice that radius about
these centers are inside $norm(A_0)<4$
on the same sheets. Use it also to keep all
root angles within $1/100$ of their initial
values there. On $norm(A_0)<3$ set $h_1$
equal to the convolution of $h_0$ in $z$
with a smooth nonnegative radial probability
kernel supported in radius $r_0$.
Use a fixed kernel rescaled to this radius.

These definitions agree on overlaps since
they use the same translations in $z$ with
local continuation from the center. The
function $h_1$ is smooth plurisubharmonic by
translation and averaging, with derivative
bounded by $C/r_0$ by the kernel formula.
It satisfies $h_0<=h_1<=1$ by submean.
Wherever $h_1>0$ the roots in the test on
page six belong to its common output list
at tolerance $pi/6+1/100<pi/5$. Adding
$1,i,j$ by a fixed subdivision of the circle
gives this list on all of $V$ with the same
order of cost.

#pagebreak()
= Relative signs and the jet test

Use the cyclic order of the #ct on $S$,
with the induced order on sublists, and
take $0<=arg G_l<2pi$. Use the sign
$
 epsilon_l=frac(v_l,sqrt(abs(G_l))) exp(-ii(arg G_l)/2).
$
At any point use the relative word
$(epsilon_l (Q) epsilon_l)_(l in S)$,
counting switches on its cyclic edges.
Rotate $v_l$ by a constant unit $xi_l$
so it is positive at $Q$, and put
$
 W_S=product_(l arrow.r k) frac(1+frac(xi_l v_l,xi_k v_k),2).
$
Its modulus at $Q$ is at least one by
the geometric mean. On
$norm(A_0)<3$ we have $s_l<=C h$ on $S$.
The relative sign bounds on page six
of the #td give
$
       Z_S=e^(-C_(6)(K_*+h)) abs(W_S)<=1
$
for a fixed large $C_6$, and a lower bound
$abs(W_S)>=e^(-C'(K_*+h))$ with any fixed
$C'$ gives $O(B(h))$ relative switches.
The bounds use only the spatial and
square bounds and the four-column margin.

At $Q$ use the #cp on $P$ with scale $C R$
and anchor one. Its hypotheses follow from
the margins, which imply separation
$e^(-C L)$ by subtracting site columns,
the all-label reciprocal block,
the spatial bound and $abs(q_1)=1$.
It gives a fixed real orthonormal frame
for the launch, with the first two
coordinates used for a transverse test,
and a large minor for the list $H_P$. We describe
the choice on the next page.

#pagebreak()
= The cutoff

Write the frame coordinates of $z$ as $(x,t)$
with $x in CC^2$. Use the Taylor coefficients
through degree $q$ in $w in CC^2$ of
$
          w^nu H_(P,l)(x+w,t), quad abs(nu)<=q
$
as columns. For the defect $k<=n^C$ in
the plane theorem use $q=k(k+6)$. Form
the vector $chi$ of minors of size
$binom(q+2,2)-k$. By that theorem and
Cauchy bounds on the charts of page seven
we may take $P_0'=n^C R$ with
$
   Z_0=e^(-P_0') norm(chi)<=1, quad Z_(0)(Q)>=e^(-2 P_0').
$
Indeed a single minor at launch suffices.
All the entries, minors and their first
derivatives are bounded by $exp(n^C R)$,
and the log of their number is polynomial.

Use the following cutoff on $norm(A_0)<3$,
$
 Gamma = Z_0 Z_S^(U/(10^5 C_(6)(K_*+h))) e^(U(h_1-1))
        e^(-Lambda) (e^(-4) abs(Y))^(U/(M y_0)).             quad (4)
$
Choose $U=n^C R$ sufficiently large that
$2P_0'<=U/10^5$ and both displayed powers
are at least one. Each factor is in $[0,1]$
and has plurisubharmonic logarithm. Here
$e^(-Lambda)$ is a product of moduli of
holomorphic functions and is at most
$abs(G_l)$ for each $l in N$. The cutoff is
continuous and has Lipschitz bound
$exp(n^C R)$ on charts about $norm(A_0)<=5/2$
by the derivative bounds and the powers
being at least one.

#pagebreak()
= Thresholds in the cutoff

The negative logarithm of (4) at $Q$ is
at most
$
  frac(2U,10^5)+U n^(-10)+Lambda(Q)
                    +U lr((10^(-6)+frac(12,M y_0))) .
$
The last term uses $abs(Y)=e^(M(y-m)-8)$.
By (1), $Lambda(Q)<=n^(5B+1)+C n L$, and
$M y_0>=T/2$. Thus $Gamma(Q)>=e^(-U/1000)$.

On the compact region
$
 cal(T)={norm(A_0)<=5/2, quad Gamma>=e^(-U/5)}
$
we have the following controls. Compactness
uses the spatial and reciprocal blocks.
+ Some minor used in $chi$ has modulus
  at least $exp(-n^C R)$ by (4) and the
  number of minors.
+ The relative switches on $S$ are bounded
  as on page eight, since (4) gives
  $log Z_S>=-20000 C_(6)(K_*+h)$.
+ The roots on $V$ lie in the list of page
  seven, since $h_1>=4/5$. For $l in N$
  we have $abs(G_l)>=Gamma$.

Finally on this region where
$Gamma>=e^(-U/10)$ the last factor gives
$
               y>=m-y_0/10+12/M>=0.8 y_0 .                  quad (5)
$
Thus it remains to get a subharmonic
weight supported above this latter
threshold and to control the signs on $N$.
If $N$ is empty we can already use
$(1+10(log Gamma)/U)_+$ on $cal(X)$,
taking zero at vanishing $Gamma$.
It has all the required properties by
these bounds and (3), after recording the
signs on $J$ as explained at the end.

#pagebreak()
= A transverse model

We detail the use of the #td for the new
$A_0$ and (4). The model list in that
argument is $H_P$ with no omitted label in
the sense of its page nine. All the retained
charges appear in $H_P$ and all the others
have the depth bound $D_l>=n^c R$.

Use the #tp on $cal(T)$ for the frame and
order of page nine. We have one minor of
sufficient size at each point, and the
required charts with precision at most
$n^C R$. In fact a net in the spatial range
at mesh $exp(-n^C R)$ with all choices of
retained signs costs at most $exp(n^C R)$
charts, enlarging the power. All list
bounds follow from page seven. The order
parameter there is polynomial in $n$.

We get one pair $g$ of polynomial combinations
of $H_P$ working throughout $cal(T)$, with
multiplier degrees polynomial in $n$ and
coefficients bounded by one. There is an
integer $2<=K<=n^C$ bounding both the local
transverse degrees with multiplicities and
the one-variable counts in that result.
Use $K$ also to bound the exponent of
distance in its (5).

Take a common enlarged precision
$
                U+K+n+10<=A_*<=n^C R
$
for the charts, all local bounds, transverse
cylinders, boundary and inverse estimates
and perturbation allowances, as on page
eleven of the #td. In particular on charts
of radius $e^(-A_*)$ about $cal(T)$ the
cutoff and auxiliary list have Lipschitz
constants at most $e^(A_*)$.

#pagebreak()
= Perturbation and proximity

Use the scales of the #mt with the values
$
 Q_*=1+log K, quad j_*=ceil(frac(log(10K),log(1.005))), \
       P_s=1000^s P_0 quad (0<=s<=j_*), quad P_0=K^C A_* , \
                        T'=1000 K P_(j_*) .                  quad (6)
$
Choose the power sufficiently large for all
uses below. In particular $T'<=n^C R$.
Use the #pd at perturbation precision $T'$
as on page twelve of the #td. Obtain a
single affine perturbation $g'$ of size at
most $e^(-T')$ on the charts and the entire
bounded spatial range, giving a smooth
algebraic model curve $cal(C)$ with no
vertical components and
$
 norm(dif g'_1 and dif g'_2)>=e^(-C T')
           quad "on " cal(C) inter {norm(A_0)<=2}.           quad (7)
$
Use the exterior product in $z$ coordinates.
The regularity argument of pages six and
seven of the disk proof only uses the
affine perturbations and chart bounds.
In particular the net on $norm(A_0)<=2$ with spacing
$eta e^(-C T')$ costs $eta^(-6) exp(C T')$
over all signs, and two values and a wedge
of size $O(eta)$ cost $eta^8 exp(C T')$
in probability.

At every actual point of $cal(X)$ the
smallness estimate on page five gives
$norm(g')<=2e^(-T')$, taking $c$ sufficiently
large after the powers in (6). On $cal(T)$
the inverse estimate then gives a model
root in the same $t$ fiber within
$
             (2 e^(A_*-T'))^(1/K)<=e^(-40 P_(j_*)).
$
This is the required proximity even at a
multiple root.

#pagebreak()
= Area with the visible signs

Define
$
     B_1=n/ell^14, quad Z=(z,(v_l)_(l in P)), \
      cal(R) = cal(C) inter cal(T) inter {norm(A_0)<=2}.
$
We claim the conformally invariant estimate
$
 integral_(cal(R)) lr(( norm(grad Z)^2 + norm(grad A_0)^2
                       + sum_l norm(grad G_l)^2 ))
                                             <=exp(C B_1).    quad (8)
$
We use the method of pages thirteen to
fifteen of the #td, changing the selection
of the branches. In particular, even when
$R$ is larger than a polynomial,
$
          log T'<=C ell+log R=O(B_1)
$
by (2). We may thus pay a fixed power of
$T'$ in a projection count.

Cover the spatial range by polynomially
many boxes of sufficiently small inverse
polynomial diameter. At a point used in
each box leave as variables the retained
roots with $s_l>C_7 L$ for a sufficiently
large constant $C_7$. There are at most
three by the four-column estimate on
page five of the #pa, which does not use
the field. Every other retained square
has inverse polynomial modulus there
and small relative change on a ball
centered at the chosen point with the
box in its concentric quarter. One radius
of inverse polynomial size works by
polynomial derivative bounds, making
the boxes sufficiently small first.
Each of the corresponding roots can be
continued on this ball with angular
oscillation less than $1/10$.

#pagebreak()
= The local sign count

Throughout $cal(R)$ the list of page seven
applies. For every one of its windows at
most one branch of each continued visible
root on the ball can occur. Indeed
opposite determinations have angular
separation at least $pi-1/10$ even across
the box, while each allowable angular
interval has length $2pi/5$.
For the continued roots on $J$ allow
both choices individually. In total each
box needs at most
$
             exp(C ell^3) 2^(card J)<=exp(C' B_1)
$
choices by (3). No lower bound on a cyclic
product on $P$ is needed.

For each choice, consider coordinates of
$(Z,A_0,(G_l)_l)$ on the curve. Select at
each counted point a scalar coordinate
whose differential has largest modulus on
a unit tangent in the $z$ metric, breaking
ties by index. The modulus is at least
$1/sqrt(3)$ since $z$ itself is included.

In a fiber of that coordinate, its equation
with the two equations of $g'$ has Jacobian
determinant of modulus at least $e^(-C T')$
at the assigned points, by (7). Indeed
augment an orthonormal frame of the normal
space by a unit complex tangent. The first
two rows vanish on that tangent, so the
absolute determinant is the wedge norm
times the last absolute derivative.

We check this fiber count including the
new coordinates of $A_0$. In particular
the scaled field must be projected only
on its bounded range.

#pagebreak()
= Clearing the exceptional roots

For the at most three roots left as variables,
adjoin $v_l^2=G_l$ and treat $(z,v_l)$
with all those variables as independent
coordinates. Extending the Jacobian before
clearing denominators gives a factor $2v_l$
per extra variable by implicit elimination.
The equations are considered first near
the assigned points. All $abs(G_l)$ at those points
are at least $e^(-n^(5B)-10)$.

Clear powers $v_l^3$ for the extra roots in
the two model equations and, if used as
last coordinate, in the scaled field.
For a reciprocal coordinate clear its $G_l$.
For $Y$ clear $G_i^M G_j^(alpha M)$.
Other varying coordinates are already
holomorphic on the full product of the
ball and a polydisk in the extra variables.
Every clearing multiplies a determinant
row at a zero by exactly the clearing
factor. The logarithmic losses are
$O(n^(7B))$ by the bounds on $M,alpha$,
so the resulting determinant has modulus
at least $e^(-C T')$.

Choose the polydisk with radii $e^(C L)$
containing all counted values in its inner
quarter. All equations after clearing have
modulus at most $e^(C T')$ throughout the
product. This uses the continued ordinary
branches bounded above and away from zero
by polynomial bounds, the polynomial
degrees of the multipliers and the factors
in $Y$, and $D+n^(8B)<=3R$ in the field
coefficient. All fixed coordinate values
used on the right sides have modulus
at most $e^(C L)$ by the selection and
$norm(A_0)<=2$.

#pagebreak()
= Counting one projection fiber

We recall how the preceding estimates give
a bound $(C T')^6$ per box, ordinary branch
choice and fiber. At every assigned point
the derivative of the cleared system has
inverse norm at most $e^(C T')$ by cofactors.
Its derivatives through order two have this
type of bound on an enlarged neighborhood
by Cauchy's estimate, since the spatial
ball has inverse polynomial radius.

Consequently the points are isolated
from each other by $e^(-C T')$. Indeed,
multiply by the inverse derivative at
a point and keep the derivative within
$1/4$ of the identity on a small ball.
Take disjoint balls of radius $e^(-C' T')$
at all the points. Approximate the system
in each box and branch choice by a single
Taylor system of degree $ceil(C'' T')$ at
the center of the product, with $C''$
sufficiently large after $C'$. On its inner
half the errors through first derivatives
can be made at most $e^(-C''' T')$ for
any required $C'''$ by geometric decay,
choosing $C''$ last.

The inverse derivative normalization now
gives a regular root in each disjoint ball
by contraction. Bézout in at most six
variables proves the bound, counting only
isolated zeros if needed. The assigned
points give distinct tuples since all
ordinary roots have fixed determinations.

Finally apply the area formula to each
chosen coordinate. The sum of squared
differentials is bounded by $O(n)$ times
the largest squared differential. There
are $O(n)$ coordinates of range within
radii $e^(C L)$. Together with the box
and sign counts and $log T'=O(B_1)$, this
proves (8).

#pagebreak()
= Local mass and projection disks

We verify the use of the #mt with the
#ps. Use the model of page twelve with
(6) and the same cutoff (4). The strong
sheets in those results are the retained
ones here. Work on $norm(A_0)<3$ with
the estimates on $cal(T)$. Use $cal(X)$
as the actual compact family with its
continuous projection forgetting just
the roots on $N$. Its projected points
satisfy $norm(A_0)<=1/100$.
Take as test disks the holomorphic disks
in its interior on the normalization.
Use the nonretained roots on $N$ as all
the weak signs, with no omission.

For the #gm use accuracy $10^(-6)$. Its
local counts and boundary bounds are
furnished by the perturbed cylinders
of page eleven and the derivative bounds
on the original charts. Thus the mass
estimates on page three of the majority
argument hold, increasing the power in
$P_0$ as needed before (6).

The construction of the #pd from page ten
onward applies to this same model, with
the estimates (5), (6) there at precision
$P_s$ and the terminal matching estimate
on its pages fifteen and sixteen. Indeed
the model equations have polynomial degrees
after clearing and adjoining the retained
quadratics. To preserve the open graph
one can add a variable inverse to the
product of *all* the $G_l$. Thus missing
points above the nonretained zeros are
also covered by the marks of poles or
ends. The degree and the mark counts in
the disk proof are at most $exp(C A_*)$,
including all branches.
The additional functions of $A_0$ are
absent from the model equations. The
spatial and branch bounds, the local
rectangles and the inverse estimate were
secured on pages seven and eleven here.
Use a buffer $10^4 A_*^2 P_s$ as on page
three of the surface estimates.

#pagebreak()
= Where the area is needed

We specify the selection in applying the
surface proof. That proof uses an auxiliary
strong product to place the representatives
in the part of the model having a good
area bound. We adapt that proof using
(8) directly. In particular we do not
include any global strength depth in
its area parameter. On the compact
set $K_0$ of page eight of
the majority argument, use a witness from
its (7). This gives
$
             norm(A_0)<=1.5, quad Gamma>=e^(-U/15).
$
The representatives of page five of the
surface proof have distance at most
$e^(-6P_s)$ in $Z$ to the witness, by its
(3). This uses the chart, matching and
projection disk bounds, with separation
of opposite retained roots by at least
$e^(-C R)$ in our range.

Hence every representative there satisfies
$
                  norm(A_0)<=2, quad Gamma>=e^(-U/5)
$
by the Lipschitz bounds. Thus it lies in
$cal(T)$ for the mass comparison, and the
regular representatives lie in $cal(R)$.
This is the replacement for the additional
product bound on page five of the surface
proof.

In its area calculation on page ten the
terminal representatives for signs are
constant. Regular representatives count
at most once per disk at the same point of
the model, with bounded overlap. Thus (8)
gives its (11), since derivatives of the
five-vector $(1,z,u)$ cost at most $e^(C L)$
times those of $Z$. Neither this use nor
the mass comparison needs a product bound
away from the selected part.

#pagebreak()
= The analytic inputs

The remaining hypotheses on the squares in
the surface argument hold. On $cal(T)$,
$abs(G_l)>=Gamma$ for $l in N$, and the local
chart estimates are covered by $A_*$. The
upper and small-value bounds in (8) on
page nine of that argument use only the
four-column geometry, the spatial bound,
the cutoff and the common five-vector
approximation. In particular its threshold
parameter $L_*$ can be taken $C L$. The
sector lists are polynomial in $n$, since
all the squares in that approximation use
the same five-vector. One can use all
its possible sector words, independently
of the model.

Use pages six and seven of the surface
proof for superharmonic descent, including
the logarithm of the cutoff. For the signs
use pages eight through fourteen with
the replacement on page eighteen here.
Thus we have the analytic inputs (10),
(12), (13) of the majority argument. To
check the costs, its local count parameter
gives $Q_*=O(ell)$ in (6), and
$
  log P_(j_*)<=log T'=O(B_1).
$
All log costs of the disk buffers and
the area exponent in the #gl are covered
by $C B_1$. Apply (2) on page three of the
surface argument with this bound for its
$B_1$, $p=1/(100 Q_*)$ and an integer
$
             b=max(2,ceil(L sqrt(frac(n Q_*,B_1)))).
$
We can take the sign cost in its exponent
to be
$
           E=C (B_1+L sqrt(n Q_* B_1)) ell .                 quad (9)
$
This includes $log(j_*+1)$. The use of $n$
as ambient size is valid also for a shorter
tested list, since it bounds every sum
and sector count there.

#pagebreak()
= Transfer and the common list

Apply (3) of the #mt with the input
window restricted to $N$. We have its start
condition by page ten here, and proximity
by page twelve. This gives a continuous
nonnegative weight on $cal(X)$ at least
one at $Q$, subharmonic on the test disks,
with support in $Gamma>=e^(-U/10)$. Its
pointwise upper bound and the number of
windows for $N$ on its positive set are at
most $exp(C E Q_*)$. The pointwise assertion
also follows from the band recursion on
page fourteen there. Divide by this upper
bound. The new weight is in $[0,1]$ and
satisfies (5) and the switch assertion.

By (9) and the number of bins,
$
 C E Q_*<=C'(B_1+L sqrt(n ell B_1)) ell^2
                   =O(n/ell^(7/2))=o(n/ell^3).
$
The lists for $N$ can be made common over
all choices in the theorem. Indeed the
surface estimates use only the input
window, sector list and uniform numerical
bounds for the output lists, followed by
the finite packet recursion of the majority
argument. Use common degree and precision
bounds throughout. The choices of frame and
model need no union in this construction.
Any packet exceptions can be filled by
subdividing the circle on at most three
labels at polynomial cost per packet.

Combine with the list on $V$ from page
seven. On $J$ use a fixed subdivision of
the circle at each root, costing
$exp(O(n/ell^14))$ by (3). All windows
may be taken of half-width $pi/5$. The
combined list and the loss in the launch
value satisfy the bounds on page three.
This proves the local step.
