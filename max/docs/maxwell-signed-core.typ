#set document(title: "A subexponential count above a small core of signed charges")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let am = link("maxwell-active-minors.typ")[active pole estimate]
#let aw = link("maxwell-active-witnesses.typ")[stationary witness estimate]
#let pj = link("maxwell-pair-jensen.typ")[boundary comparison]
#let ng = link("maxwell-null-graph.typ")[graph coefficient estimate]
#let ee = link("maxwell-exit-exceptions.typ")[exit estimate]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let dg = link("maxwell-deep-gap.typ")[deep gap argument]
#let wj = link("maxwell-weighted-jets.typ")[weighted jets]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair theorem]
#let pd = link("maxwell-projection-disks.typ")[projection disks]
#let mt = link("maxwell-majority-transfer.typ")[majority transfer]
#let ps = link("maxwell-packet-surface.typ")[surface estimates]
#let card = math.op("card")
#let grad = math.nabla
#let Re = math.op("Re")

= Few charges above a small threshold

Consider signed charges in three dimensions,
normalized to maximum magnitude one. Suppose
the sites have inverse polynomial margins.
Only a small power of the number of charges
may have magnitude above $exp(-n^beta)$,
for some fixed $5/6<beta<=1$.

We prove a subexponential bound on the
number of real equilibria. There is no
further condition on the strengths. In
particular the larger charges can contain
arbitrary intermediate scales. The small
charges can have either sign and can
concentrate near the same position.

We first improve the range of the #am.
On large pieces of the complex curve for
counting, every term below the magnitude
threshold makes a uniformly small contribution.
We use this to transfer sign information
from a model on just the larger charges.
With a small core its precision cost fits
the field error. We include the case of
a start extremely close to a core site.

This is a paper proof. It does not give
a bound of the same order for an arbitrary
number of larger charges.

#pagebreak()
= The count

Fix $A>=1$ and
$
              5/6<beta<=1, quad 11/6-beta<rho<=1 .
$
Use $n>=4$ real sites $p_i$ in the unit
ball, with least singular value at least
$(n+2)^(-A)$ for every four distinct columns
among
$
               (1,p_i,norm(p_i)^2), quad (0,0,1).
$
The last column has zero middle block.
Take nonzero real strengths normalized by
$abs(q_1)=max_i abs(q_i)=1$. Write
$
 D_i=-log abs(q_i), quad
      S={i:D_i<n^beta}, quad m=card S .
$
Let $N$ count distinct off-site real solutions
of
$
             sum_i q_i frac(x-p_i,norm(x-p_i)^3)=0 .          quad (1)
$

*Theorem.* There is $delta>0$, depending
only on $A,beta,rho$, such that for
sufficiently large $n$ in terms of the same
parameters,
$
                 m<=n^delta quad ==> quad
                 N<=exp(n^rho) .             quad (2)
$
One can always choose $rho<1$. For instance
$beta=0.90$ and $rho=0.94$ are allowed.
If $m=n^(o(1))$, the bound holds eventually
for every fixed $rho>11/6-beta$. No
regularity of a solution is assumed.

The proof will also show how to pass to
nonzero complex charges in this statement,
still counting real solutions.

#pagebreak()
= The curve and its marks

Use bilinear products and Hermitian norms.
With $ell=log(n+2)$ put
$
 z in CC^3, quad u=z dot z, quad b_i=p_i-p_1, \
 G_i=1-2 b_i dot z+norm(b_i)^2 u=v_i^2!=0, quad v_1=1, \
 s_i=-log abs(G_i), quad d_i=z-u b_i, \
 C_i=(d_i,z times b_i), quad
              W_i=frac(q_i,v_i^3) C_i, quad H_I=sum_(i in I) W_i .
$
Use $H$ for the full sum. Work on the
normalized polar curve and the domain
$Omega={norm(H)<r}$ of the #pa, at a
regular $1<r<2$. Take one mark over each
solution of (1), at
$
        z=frac(x-p_1,norm(x-p_1)^2), quad v_i>0 .
$
Use $g$ for the sum of the positive Green
functions with these poles in $Omega$,
of unit logarithmic weight. Then
$
                norm(H)<=r e^(-g), \
 norm(z)+max_i (abs(G_i)+norm(W_i))<=n^C, \
                    -C ell<=s_i<=D_i+C ell .                 quad (3)
$
Use the #ee and page four of the #am.
At most three squares at any one point
are below $n^(-C')$ in modulus, with $C'$
large. At a mark at most one is that small,
since for $i!=1$ we have
$
        G_i=norm(b_i)^2 norm(z-y_i)^2, quad
                    y_i=b_i/norm(b_i)^2
$
there, with inverse polynomial separation
of the inverted sites. Constants may depend
on the fixed parameters.

#pagebreak()
= Suppression on the curve

Here is a version independent of $m$.
Allow complex charges. Fix
$
 0<d<beta-5/6, quad 11/6-beta+d<alpha<=1 .
$
On every connected subset of $ {g>=exp(n^alpha)}$
of spatial diameter at least $e^(-n)$ in $z$,
for all large $n$,
$
           D_j>=n^beta quad ==> quad
                        norm(W_j)<exp(-n^d) .                 quad (4)
$
In fact one can replace $n$ in the diameter
exponent by any fixed positive power at
least one.

We detail the changes to the #am. First,
for $B=ceil(exp(n^(0.005)))$, throughout
the component above $exp(n^alpha/2)$
containing the set, every term with $D_i>B$
costs less than $exp(-n^2)$. Use the #aw
with field exponent two and the same
diameter power. In its two level hypotheses
replace $c n$ by $c n^alpha$ with $c>0$
sufficiently small, using for example
lower level near $exp(n^alpha/4)$.

Indeed this rate occurs in the exceptional
ball estimate (3) there and the final
absorption on page twenty-nine. With
the same replacement (3) follows directly
from the #ee. Its exceptional radii are
negligible against the fixed powers in
the exponent on pages four and five.
All model precisions there are polynomial
and
$
         E_1=O(n^(5/6) ell^C)=o(n^alpha)
$
in (19) there, as required in that absorption.

#pagebreak()
= Choosing the levels for (4)

Choose $epsilon>0$ small enough that
$
       11/6-beta+d+10 epsilon<alpha .
$
It suffices to take $n^beta<=D_j<=B$ and
exclude any point on the set with
$
                     abs(q_j/v_j^3)>=e^(-2 n^d)
$
by (3). On pages four through six of the
#am replace $c n$ in all the Green levels
by $n^alpha$. Use successive ratios at
least $exp(n^lambda)$ with
$
             lambda=5/6+2 epsilon
$
and call a packet exceptional at probability
$exp(-n^(5/6+epsilon))$. The total exceptional
radii cost at most $exp(-exp(n^lambda/2))$
by the #ee. Replacement within $2e^(-4B)$
in $z$ still works and changes the tested
depths by at most $e^(-2B)$.

The vertex argument on page five there
uses just (3) and probability at least
$1/(2B)$ to exit in four packets. Thus as
there $s_j<=2D_j/3+C ell$ in the component
above $exp(n^alpha/2)$. With the assumed
failure, the maxima over all intermediate
nested closed components vary by
$O(n^d+ell)$. Take
$
 floor(n^(1-beta+d+8epsilon)) quad "blocks of four", \
                  tau=n^(-(1-beta+6epsilon)) .
$
The levels fit between $exp(n^alpha/2)$ and
$exp(n^alpha)$. One block costs $o(tau)$ in
the maxima by averaging.

#pagebreak()
= Other distances at the cap

Write $m_*$ for the second maximum of the
chosen block, as indexed on page six there.
On the cap of (6) there, $s_j>=m_*-tau$,
for each $i!=j$ with $D_i<=B$,
$
             s_i<=C ell^9+C(1+D_i) tau/D_j+C/B .            quad (5)
$
This uses (6) of the #pj with its parameters
$theta=0.005$ and $rho=0.82$ and the first
two levels of the block. Use the component
bound on the first maximum and the individual
bound at $i$, just as on pages six and seven
of the #am. The replacement to avoid the
exceptional balls works for this estimate
also, since $lambda>0.82$.

Put
$
 R=n^(1+d+4epsilon), quad
    I={i!=j:D_i<=R}, quad P=I union {j}.
$
We may now use $K=n^d$ in the controlled
charts of the #am. Indeed for $i in I$
(5) gives
$
           s_i<=C ell^9+O(n^(d-2epsilon))<=K .              quad (6)
$
For omitted labels through depth $B$,
$s_i=o(D_i)$ uniformly by (5). With page
four here this proves $norm(H_P)<=e^(-0.9R)$
on the cap. In particular (6) only has to
hold on the retained list. No bound on the
other distances is needed above depth $B$.

The choice of a launch away from the vertex
on pages seven and eight there still works.
It uses the $o(tau)$ loss, the exceptions
and polynomial spatial margins.

#pagebreak()
= Closing the suppression estimate

On pages eight through eleven of the #am
use instead
$
 a=n^(d+epsilon), quad b_0=n^(d+2epsilon), \
                  T=n^(1+d+3epsilon) .
$
All bounds $J=exp(C a)$ there still apply.
Indeed the inverse row, position and
exterior roots now cost $exp(O(a))$ by
the choice of the region and (6). The
pole variable $w$ and its reciprocal cost
$exp(O(n^d+ell))$. The cap width and its
reciprocal have only polynomial costs.
Thus $s_j>=c' n^beta$ dominates the chart
log costs, and the #ng applies. For the
two comparisons of precision we have
$
                  n b_0=o(T), quad T=o(R).
$
The circle mean in (13) there costs
$O(n b_0)$ and the projected error is still
at most $e^(-0.7R)$.

Now $X=n^(2/3)ell+K=O(n^(2/3)ell)$.
From page twelve to the end of that
proof the sheet and area counts are
unchanged in order. The estimates there
use $log J=O(a)=o(b_0)$, a polynomial
upper bound on $T$ and $log J=O(X)$.
In particular all errors of the form
$J^C e^(-c b)$ are negligible for $b>=b_0$.
The number of bands is $O(ell)$. The final
test costs $O(n^(5/6)ell^5)$ in the logarithm
of either the list size or the reciprocal
launch value. Their sum is below
$n^(5/6+epsilon)$, contradicting the choice
of launch. This proves (4).

#pagebreak()
= The small model

Choose $d>0$ and $alpha$ as on page four
with $alpha<rho$. Take a regular level
$
       e^(n^alpha)<F<2e^(n^alpha), quad V={g>F} .
$
Call a component of $V$ large if its
spatial diameter is at least $e^(-n)$.
By (3) and (4), on its closure
$
           norm(H_S)<=2n exp(-n^d) .                         quad (7)
$
All weak charges have been removed here,
even those with very small distance roots.

At a mark on a large component put
$B=n^(d/2)$. If some $o in S$ has
$s_o>B$, omit that one label from the
model. There is at most one and $o!=1$.
Let $I$ be the remaining core, $I=S$
if there is no omission. For
$
                f=sum_(i in I) frac(q_i d_i,v_i^3)
$
take the list $U_0$ given by
$
   f quad "or with omission" quad
                   (G_o^2 f,d_o times f) .                  quad (8)
$
In the case of omission $abs(q_o)<=n^C e^(-B)$
by (3) at the mark. Everywhere on the closed
component the cross product in (8) kills
its term exactly. Multiplication by $G_o^2$
turns that term into $q_o v_o d_o$.
Consequently
$
 norm(U_0)<=cases(
 e^(-n^d/2) &"without omission",
 e^(-B/2) &"with omission" .)                              quad (9)
$
No omitted denominator enters these bounds.

#pagebreak()
= Charts and launch scales

Write $M=m+10$. A budget of the form
$M^C H_0$ will mean an upper bound with
fixed exponent, enlarged at finitely many
stages. Take
$
 H_0=cases(B &"without omission",
                C_0 ell &"with omission".)
$
Here $C_0$ is large enough that $s_i<=H_0$
at launch for every $i in I$, by page three.
We shall require
$
             M^C ell=o(B), quad M^C B=o(n^d)                quad (10)
$
for fixed powers chosen below. We can do so
by taking $delta$ small in (2). Powers will
be chosen independently of $delta$. Only
the first comparison is needed for the
omission model and only the second for
the model without omission.

Work on the graph of the retained nonzero
roots only. Choose $L=C_1 ell$ large so
$norm(z)<=e^L/100$ on the original domain
and $abs(G_i)<=e^(3L)$ whenever $norm(z)<=3e^L$.
We take $C_0>=10C_1$ and $n$ large.
Set
$
 P_0=10^6 M H_0, quad
       A_0=lr((e^(-L) z,(e^(-2P_0)/G_i)_(i in I))) .
$
Use the maximum across the indicated blocks.
Our actual family is the part of the closed
component with $s_i<=P_0$ on $I$. There
$norm(A_0)<=1/100$. On $norm(A_0)<=3$ the
graph is compact, and the chart radii for
the radicals are at least $exp(-C P_0)$.
We do not use any lower bound on the
retained strengths.

#pagebreak()
= A transverse plane at the mark

Put $a=4M$ and
$
 K_0=binom(2a+6,2), quad q=10^6 (K_0+2)^2, \
                     N_q=binom(q+2,2).
$
For a real orthonormal frame write $z=(y,t)$
with two coordinates $y$. Use the Taylor
matrix on two variables with columns the
coefficients through degree $q$ of
$
         w^nu U_(0,l)(y+w,t), quad abs(nu)<=q ,
$
for all entries in (8). Write $chi$ for
the vector of minors of size $N_q-K_0$.

Some frame has $norm(chi)>=exp(-M^C H_0)$
at the mark, by pages five and six of the
#dg. We spell out the scale in this use.
Take the interpolation on pages six and
seven of the #wj using every retained term.
The coefficient polynomial has degree
at most $2m+1$ and sum of coefficient
moduli at most $exp(C M L)$. It recovers
the anchor with modulus bounded below by
a constant. Thus some Taylor coefficient
through order $2m+1$ costs at most $C M L$
in negative log. The proof uses the real
point, the site margins and $abs(q_1)=1$.

For the rescaling and minor on pages eight
through ten there use $H_0$ for the log
distance bound. At the mark the upper
bounds follow from $s_i<=H_0$, the upper
strength bounds and the branch disks. In
the omitted case $G_o<e^(-B)$ satisfies
the required $exp(-C M^32 H_0)$ threshold
by (10). This gives precisely the extra
list in (8). No power of $n$ in place
of $M$ is needed in the log cost.

#pagebreak()
= A cutoff on the retained graph

Fix such a frame at this launch. Throughout
$norm(A_0)<=3$ we have
$
       norm(chi)+norm(grad chi)<=e^J, quad J=M^C H_0 ,
$
using Cauchy on the branch disks and the
matrix sizes. The log of the number of
minors is $O(N_q)$, by the column count.
Take $J>=P_0$ sufficiently large also for
the launch lower bound $e^(-J)$. On this
region use
$
 U=10^6 J, quad
 Gamma=e^(-J) norm(chi)
         lr((product_(i in I) e^(-3L) abs(G_i)))^(U/P_0) .  quad (11)
$
Then $0<=Gamma<=1$ and $log Gamma$ is
plurisubharmonic on the interior. Its
value may be $-infinity$. The cutoff itself
has local Lipschitz bound $exp(M^C H_0)$.
At launch
$
   -log Gamma<=2J+frac(U,P_0) m(3L+H_0)<=U/1000 .
$
At any actual point with some retained
$s_i=P_0$ it is at most $e^(-U)$.

Take the tested set of the #mt,
$
       cal(T)={norm(A_0)<=5/2, Gamma>=e^(-U/5)} .
$
It is compact, and each of its points has
a minor of size $N_q-K_0$ of modulus at
least $e^(-U)$ by (11). There is no cutoff
using the product of the weak squares.
Their number would cost too much in (10).

#pagebreak()
= Precision for the transverse pair

Use the #tp on $cal(T)$ with order $q$,
defect $K_0$ and parameter $p=q+6$.
All initial log costs fit $M^C H_0$.
Indeed the logarithm of a chart count
uses $O(P_0+m)$ by a mesh of radius
$exp(-C P_0)$ with all signs of $I$.
The functions in (8) have bounds
$exp(C P_0)$ there. Thus we have one pair
of polynomial combinations on these charts.

As on page eight of the #dg choose $K$
bounded by a power of $M$ covering the
transverse and single-coordinate degrees
and the exponent in the inverse estimate.
Take $A_1<=M^C H_0$ sufficiently large for
the remaining log costs, including the
cylinders, the prefactor in the inverse
estimate, $U+K+10$, chart bounds and the
log costs of derivatives of the equations
through order two. This uses the multiplier
degree $O(K_0+1)$ and its coefficient bound.
Choose the scales of the #mt
$
  P=K^C A_1, quad P_s=1000^s P, \
  J_*=ceil(frac(log(10K),log(1.005))), quad
                           T=1000 K P_(J_*) .                quad (12)
$
Then $T<=M^C H_0$.

Choose the fixed affine perturbation of
log precision $T$ as in the #pd. Use the
same perturbed pair at all scales. At every
actual point projecting into $cal(T)$ this
pair has norm at most $2 e^(-T)$ by (9),
(10) and the multiplier bounds. Thus (5)
of the #tp gives a root in the same fiber
within $e^(-40 P_(J_*))$, as required in
(2) of the #mt.

#pagebreak()
= The degree and area costs

Here are details for applying the #pd and
the #ps with (12). The number in the
*model* precision bounds is just $card I$
plus at most one omitted label in (8).
The $n$ distance functions used later for
signs do not enter either model equation.
The strong strength lower bound in the
#pd may be dropped for these uses.

More explicitly, on the graph at
$norm(A_0)<=3$ the branch, derivative
and logarithmic mesh estimates hold with
$O(P_0)$ by pages nine to twelve here.
The generic perturbation on page six of
the #pd uses only the affine coefficients.
The derivative probability estimate on
page seven there uses the preceding
bounds, the two-jet bound and at most
$2^m$ choices of sheets. Thus the same
choices give the derivative lower bound
with log cost $O(T)$.

After clearing denominators the degrees of
both equations are polynomial in $M$ besides
the at most $m-1$ radical quadratics.
The curve degree is at most $2^m M^C$.
Hence its disk and mark estimates from
pages eleven through sixteen of the #pd
apply with log costs bounded by $M^C H_0$,
as in (12). In particular the regular
disk count uses the degree bounds before
the choice of $T$. The terminal disk
matching uses the prepared rectangles
of the #tp and Cauchy on the branch charts.

There is no need to select signs for
the area bound. The integral of squared
gradients of $z,u$ on the portion of this
curve with $norm(z)<=3e^L$ is at most
$
                         exp(C(m+L)).
$
Project separately to each nonconstant
coordinate, counting at most twice the
curve degree over a generic value and
using disks of radius at most $C e^(2L)$.

#pagebreak()
= Sign transfer with arbitrarily small squares

Apply the #mt on the family from page nine,
using the roots on $I$ for the sheets.
Test all $n-card I$ other roots, including
$o$ if present. The model precision only
has to pay for $I$ in the chart bounds.
The output list and reciprocal lower bound
will each cost at most
$
            exp(C ell^C (M+sqrt(n M))) .                    quad (13)
$
We explain the changes needed in the sign
hypotheses there. In particular we have
not assumed $Gamma<=abs(G_i)$ for the
tested labels.

Use the *same* surfaces, attachments and
first analytic input as in the #mt and
pages two through eight of the #ps. With
the precision chosen in (12), the mass
and subharmonic comparison use only the
chart bounds, compact cutoff, model disks
and proximity established on pages nine
through thirteen here. Choose the initial
power in $P=K^C A_1$ large enough for the
root masses there. The small scale comparison
uses the same $K$ for the model and all
surfaces.

In the second input replace the relative
approximation of squares in (12) of the
#mt by the absolute estimate from page nine
of the #ps at scale $P'=P_s$,
$
          abs(hat(G)_i-G_i (Y))<=e^(-5.6 P')                 quad (14)
$
for every representing witness $Y$.
Use the smooth five-vector of (7) there.
Its polynomial sector count remains true.
For $delta_*=e^(-C_2 L)$, $C_2$ sufficiently
large, at most three $abs(hat(G)_i)$ can
be below $delta_*$, by (14) and the
four-column bound. We keep the upper
bound $e^(C_2 L)$ but allow zeros.

#pagebreak()
= The two integrals

Use (9) through (14) of the #ps.
In the estimate of unweighted area, replace
the bound on selected signs by the full
area on page thirteen here. Distinct used
blocks over the same disk still use distinct
branches. Their regular representatives stay
in $norm(A_0)<=2$ as there, and terminal
representatives are constant.

The integrated errors in (9) there use the
disk and fiber counts of the model and
the log bounds in (12). The counts on
pages ten and eleven there are absorbed
in $exp(P'/5)$ by the same choice of
initial precision. Formula (12) there uses
only the disk potentials and Green's
formula. In particular $P'$ can be chosen
independently of the number of signs off
the model, apart from the log margin $L$.

The weighted estimate uses only the range
$abs(hat(G)_i)>=delta_(*)/5$. The smoothed
positive part of the shifted logarithm is
zero on a neighborhood of zero, so (13)
there still holds. Take all roots of the
approximate squares. As on pages twenty-eight
and twenty-nine of the #am the direction
cutoff is independent of the sign where
$abs(hat(G)_i)<=delta_(*)/4$. Thus the band
penalty is defined even at a zero. For the
dominating nonnegative density $F_0$ of
page twelve of the #ps this gives
$
     integral F_0<=exp(C(M+L+log T)), \
                  integral g_q F_0<=C n L^2 .                quad (15)
$
Here $g_q$ denotes the Green function on
the surface domain with a single pole,
unrelated to the sum in (3). The integrals
sum the errors for all tested labels, with
$log n<=L$ in the unweighted bound.

#pagebreak()
= Getting the output list

At the upper Green level on page thirteen
of the #ps, use the argument of page
twenty-nine of the #am and the sign
construction on the next two pages there.
Start with matching angles for every label
with $abs(hat(G)_i)>=delta_*$ at the pole,
and allow both choices for all smaller
squares. Indeed their variation on the
upper region is at most $e^(-3P')$ in
(14) with the section argument of the
#ps. This preserves the large directions
up to $1/100$ in angle.

Use the levels and bands on page fourteen
of the #ps with area exponent
$
         B_1=C(M+L+log T), quad Q_*=1+log K, \
        b=max(2,ceil(L sqrt(frac(n Q_*,B_1)))) .
$
We have $log P_(J_*)<=B_1$ and the starting
height also has logarithm $O(B_1)$. Use
(15) for the summed penalty and the same
boundary payoff of expectation at least
$1/(100Q_*)$ there. This gives logarithmic
cost
$
              E=C(B_1+L sqrt(n Q_* B_1)) ell
$
for the sign list and reciprocal value.
The record count allows the three small
labels at either end and three input
exceptions. Their indices and individual
sectors cost polynomial factors per jump.
When a square vanishes use sector zero
for it. The maximum over histories uses
the smooth penalty with the direction
cutoff. The result is continuous on the
space of all root choices, locally
subharmonic when evaluating large signs
continuously and independent of the
choices at $abs(hat(G)_i)<=delta_(*)/4$,
as on page thirty of the #am.

#pagebreak()
= Pullback and the number of marks

At an attachment to the surface, (14) and
the displacement bound on page ten of the
#mt give absolute error below $delta_(*)/1000$
for the actual squares. Thus down to
$abs(hat(G)_i)=delta_(*)/5$ use the root
closest in angle to the actual one. It is
continuous with error below $1/100$ in
angle. Below that threshold either choice
can be used, by the preceding invariance.
This gives the local evaluations required
for the pullback on page thirteen of the
#mt. The boundary majorant is unchanged.

The remaining gluing there applies verbatim,
with at most $O(Q_*)$ bands. The resulting
log costs $O(Q_* E)$ fit (13). In particular
on the actual family the test is continuous,
nonnegative, subharmonic inside, supported
where $Gamma>=e^(-U/10)$ and, after division
by its upper bound, at most one with value
at the mark at least the reciprocal of
(13). Extend it by zero across the depth
walls $s_i=P_0$ on $I$, using page eleven.
This gives a test on the whole closed
component, subharmonic in its interior.

Its positive set is covered by at most
(13) packets, increasing $C$. Indeed add
the at most $m$ retained labels with four
choices of half-plane each, and fill any
free output signs. A window of angular
radius $pi/5$ fits in an open half-plane.
By submean at the mark some packet thus
has exit probability from $V$ at least
$
               exp(-C ell^C (M+sqrt(n M))) .                 quad (16)
$
The test can depend on the mark.

#pagebreak()
= Summing over all choices

All the output lists in the proof can use
the same initial window with positive
directions. One way to make the final
packet list independent of the mark is
to use the frame net on page six of the
#dg. It has polynomial size, since each
minor is polynomial in the frame entries
of degree at most $q N_q$ and the rotation
net loses at most a factor two in the
maximum. This loss is absorbed in $J$ on
page eleven. There are at most $n+1$ lists
$I$. For each frame and list the cutoff
and the model can be fixed once. The
#mt gives common output windows with
these data. Equivalently, take the union
of the actual families with the given
choice of list before applying it. Only
the launch lower bounds use the matching
frame. We lose at most another factor
(13) after increasing the absolute powers
of $ell$.

For a component of diameter below $e^(-n)$
meeting a mark, all its roots except at
most one stay in the right half-plane
by (3), separation at the mark and
continuity. This costs at most $4n+1$
additional packets for all such components.

By (1) of the #ee the sum of the exit
probabilities over all marks for a given
packet is at most $n^C (1+F)$. Thus for
the number $N$ of real equilibria,
$
             N<=(1+F) exp(C ell^C (M+sqrt(n M))) .            quad (17)
$
Choose $delta$ for (10) and small enough
also that $(1+delta)/2<alpha$. Since
$alpha<rho$, (17) gives (2).

#pagebreak()
= Complex strengths and the threshold

For complex charges choose
$5/6<beta'<beta$ with $11/6-beta'<rho$.
Project all charges to real numbers by
$q_i mapsto Re (eta q_i)$ with $abs(eta)=1$,
choosing the projection so the first
charge has modulus at least $1/2$ and
all projections are nonzero. Divide by
the largest projected magnitude and
relabel. Every real solution of (1)
remains a solution, and every strength
formerly at most $exp(-n^beta)$ now has
magnitude at most
$
                    2 exp(-n^beta)<exp(-n^(beta')) .
$
Apply (2) with $beta'$ and its choice of
$delta$. This proves the complex version,
reducing $delta$ in the statement if
necessary.

The threshold in (2) applies directly to
the normalized charges. It requires no
extra gap between adjacent magnitudes at
the cutoff, and the small group has no
direction or separation condition beyond
the original site margins. For instance
one can take $n^(o(1))$ charges above
$exp(-n^(0.90))$ with either sign, letting
the other charges be arbitrarily small
and of mixed signs.

The loss in (10) comes from the transverse
model size and its inverse exponent. Even
with the suppression (4) we cannot insert
a linear core in that estimate. Neither
the unrestricted subexponential count
nor a polynomial count follows here.
