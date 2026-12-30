#set document(title: "Jensen inequalities at the loss of a Coulomb contact")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball theorem]
#let pas = link("maxwell-pair-ascent.typ")[ascent argument]
#let cc = link("maxwell-cone-clearance.typ")[winding estimate]
#let cj = link("maxwell-contact-jets.typ")[contact estimates]
#let cp = link("maxwell-complex-planes.typ")[transverse plane theorem]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair theorem]
#let pd = link("maxwell-projection-disks.typ")[projection disks]
#let mt = link("maxwell-majority-transfer.typ")[majority transfer]
#let ps = link("maxwell-packet-surface.typ")[surface estimates]
#let mp = link("maxwell-marker-promotion.typ")[promotion theorem]
#let card = math.op("card")
#let diam = math.op("diam")
#let grad = math.nabla

= A restriction on simultaneous contacts

Consider the polar curve used for counting
real equilibria of signed point charges.
When two normalized squared distances
are small, follow the connected region
where both are small. We look at the
boundary where at least one ceases to
be small. We leave out exits through the
outer Green level alone.

We show that at a much higher Green level,
outside very small balls, this restricted
boundary supports approximate Jensen
inequalities for many functions at once.
The loss can be smaller than any inverse
power of the number of sites. The tests
include Laurent monomials in the two
roots, and polynomials involving *other*
roots and the complex position.

In particular the two log depths are
approximately in the convex hull of their
values at loss of contact for the basic
region on page three. This gives a
simplex bound. Near the maximum allowed
by the strength of one label, the other
has very little of its own range left.

These paper estimates use inverse polynomial
site margins. Strength ratios are arbitrary.
We give no bound here on the number of
returns to the region with two contacts.

#pagebreak()
= The surface and the levels

Take $n>=4$, $ell=log(n+2)$ and fixed $A>=1$.
Use the data on pages two and three of the
#ee with $L=A ell$. Thus the sites $p_l$
are in the real unit ball in three dimensions.
Each four distinct columns among
$
                     (1,p_l,norm(p_l)^2), quad (0,0,1)
$
have least singular value at least $e^(-L)$.
The last column has zero middle block.
Use complex strengths with
$0<abs(q_l)<=abs(q_1)=1$, $D_l=-log abs(q_l)$.
For $z in CC^3$ write
$
 u=z dot z, quad b_l=p_l-p_1, \
 G_l=1-2 b_l dot z+norm(b_l)^2 u=v_l^2!=0, quad v_1=1, \
 s_l=-log abs(G_l), quad C_l=(z-u b_l,z times b_l), \
 W_l=q_l C_l/v_l^3, quad H_I=sum_(l in I) W_l .
$
Products are bilinear, norms Hermitian.
Use $H$ for the full sum.

On the normalized polar curve of the #pa
use $Omega={norm(H)<r}$ for regular $1<r<2$.
Mark one point per off-site real equilibrium
with the positive choices of all roots.
Let $g$ be the sum of the positive Green
functions in $Omega$ with those poles.
Use the lower region $V={g>F}$ at a regular
level, with a second level $F'>F$.
We work on the closure in $Omega$.

#pagebreak()
= Test regions

Fix
$
 0<theta<1/4, quad 3/4+theta<rho<1, \
        B=ceil(exp(n^theta)), quad K=C_0 ell^9 .
$
Take $C_0$ sufficiently large after $A$ and
assume
$
          F>=exp(n^(2/3)), quad
            frac(F'-F,1+F)>=exp(n^rho) .                     quad (1)
$
All assertions are for sufficiently large
$n$ in terms of these fixed parameters.
Use $C$ for constants that may increase.

Choose any distinct $i,j$ other than one.
Take an open set $U subset.eq V$ with
$
      K<s_i<2B, quad K<s_j<2B .                             quad (2)
$
Use a connected component if desired.
Call
$
                    Z=partial U inter V
$
the internal boundary. It can be irregular.
Our basic example is a component of
$ {s_i>K,s_j>K}$ in $V$ with $D_i,D_j<=B$.
In that example (2) holds by page six,
and on $Z$ at least one depth is exactly $K$.

For tests use the variables
$
                z, quad (v_l,v_l^(-1))_(l in I), \
          I={l:D_l<=B} union {i,j}.
$
Allow the two distinguished labels even
when their strengths are much smaller.
Use total degree treating all variables
as separate, and coefficient norm equal to
the sum of absolute values.

#pagebreak()
= Simultaneous inequalities

*Theorem.* There is a collection of balls
in $z$ of total radii at most
$
                    exp(-exp(n^rho/2))                      quad (3)
$
working for all choices on page three.
Take any $Q in U$ with $g(Q)>=F'$ outside
these balls in projection.

Then $Z$ is nonempty. For any $1<=d<=B$
polynomials $P_a$ in the test variables
of degree at most $B$ and coefficient norm
at most $e^B$, set
$
          h_a=max(-B,log abs(P_a)) quad (1<=a<=d) .
$
Take $log 0=-infinity$. There is one
probability measure $mu$ on at most $d+1$
points of $Z$ with
$
                h_a (Q)<=integral h_a dif mu+1/B             quad (4)
$
for every $a$.

We use an actual finite set of internal
boundary points. The measure is allowed
to depend on the tests. It need not be
the exit measure in $U$. In particular
(4) does not assert small probability of
an ordinary exit through $partial V$.

The range of $B$ allows high degree on
a logarithmic precision scale. In the
proof the degree affects derivatives on
one chart. It will not enter the exponent
of the transverse jet order.

#pagebreak()
= Two consequences

Take any list of at most $floor(B/2)$
nonvanishing polynomials as on page four
with moduli between $e^(-B)$ and $e^B$ on
$U$ and reciprocals also given there by
polynomials meeting the same size and
degree bounds. Using each function and
its reciprocal gives
$
 abs(log abs(P(Q))-integral log abs(P) dif mu)<=1/B           quad (5)
$
for all of them. In particular one can
take all the roots on $I$ by (2) and
page six.

Take next the basic example of page three.
Put $X_i,X_j>=K+1$ equal to any upper
bounds on $s_i,s_j$ on $Z$, respectively.
Then
$
  frac(s_i (Q)-K,X_i-K)+frac(s_j (Q)-K,X_j-K)
        <=1+frac(2,B) lr((frac(1,X_i-K)+frac(1,X_j-K))).    quad (6)
$
Indeed this sum without the error is at
most one on $Z$. Integrate using (5) and
$s_l=-2 log abs(v_l)$.

In particular we may take
$
            X_l=max(K+1,2 D_l/3+C_1 ell)
                                   quad (l=i,j)
$
for sufficiently large fixed $C_1$.
The same proof allows smaller bounds from
the component. For example the bound on
$s_i$ need only be checked where $s_j=K$
on the internal boundary.

#pagebreak()
= Geometry and exceptional launches

On $overline(V)$ we have
$
    norm(H)<=2 e^(-F), quad
    norm(z)+max_l (abs(G_l)+norm(W_l))<=n^C, \
                   -C ell<=s_l<=D_l+C ell .                 quad (7)
$
At most three $s_l$ exceed $C_2 ell$ for
fixed large $C_2$. At two such contacts
the two $C_l$ are independent with a
polynomial inverse bound. These are the
estimates of the #pa as on pages five
and six of the #mp. Thus at both contacts
$s_l<=2 D_l/3+C_1 ell$ by the bound on
$W_l$. This verifies the choice in (6).
Also $s_l<=2B$ on $overline(U)$ for $l in I$.

A packet prescribes an open half-plane
through zero for each root. A window
prescribes angular distance at most $pi/5$
from a given direction for each root.

Use Theorem 1 of the #ee with
$
                     p=exp(-n^rho/4) .
$
All points $Q$ of $g>=F'$ in $V$ where
*some* packet has exit probability from
$V$ at least $p$ lie in balls as in (3)
in projection. In fact the exponent in
its (5) has magnitude at least
$exp(3 n^rho/4)/n^C$ before the prefactor.
Use these balls in our theorem.

It remains to force such an exit if the
internal boundary fails the tests.

#pagebreak()
= A single polynomial

Suppose (4) fails or $Z$ is empty.
In the former case the closed convex
hull of the vectors $(h_a (P))_a$ for
$P in Z$ is compact. It misses the closed
orthant above
$
                        (h_a (Q)-1/(2 B))_a .
$
Otherwise approximate such a point of
the hull by a convex combination within
$1/(3B)$ per coordinate and apply
Carathéodory's theorem in $RR^d$.
Separation therefore gives weights
$lambda_a>=0$ of sum one such that
$
   sum_a lambda_a (h_a (P)-h_a (Q))<=-1/(2 B)
                                          quad (P in Z) .
$
Nonnegativity follows from the directions
of recession of the orthant.

On $overline(U)$ we have $abs(h_a)<=B^3$
by (7), the coefficient bounds and the
size of the test variables. Put
$
 k_a=floor(B^7 lambda_a), quad
     Phi=product_(a:h_a (Q)>-B) P_a^(k_a), \
               x=log abs(Phi)-log abs(Phi(Q)).
$
Omitted terms have nonnegative difference
in the last inequality. The others have
their true logarithms at $Q$. Rounding
costs at most $2 B^4$ in the weighted sum
after scaling by $B^7$. Thus
$
       x(Q)=0, quad x<=-B^5 " on " Z, quad
                         x<=2 B^10 " on " overline(U).       quad (8)
$
Use $Phi=1$ if $Z$ is empty. In both cases
$Phi$ has degree at most $B^8$, coefficient
norm at most $exp(B^8)$ and
$log abs(Phi(Q))>=-B^8$.

#pagebreak()
= A third contact at launch

Fix a window containing $Q$. First arrange
to start the main comparison with
$
           x>=-B^4/4, quad max_l s_l<=B^2 .                   quad (9)
$
If this fails at $Q$, a single $p$ other
than $i,j$ has $s_p>B^2$ by (2), (7).
Use the component in $U$ through $Q$ of
$s_p>B^2$. The function
$
                   w=(x+B^4/4)_+ / B^11
$
is continuous up to its boundary, taking
the value zero near zeros of $Phi$.
It is subharmonic in the interior, bounded
by one, and has launch value $1/(4 B^7)$.

On the whole closed component, $z$ varies
by at most $n^C e^(-K)$. Indeed by page
ten of the #cj the differentials of
$G_i,G_j,G_p$ at $Q$ have a polynomial
inverse bound. On an inverse polynomial
ball about $z(Q)$ the Taylor error costs
at most half the linear lower bound.
Connectedness prevents leaving that ball
and gives the claimed estimate inside.
All other squares have inverse polynomial
lower bounds, so their roots change by
less than $1/100$ in angle.

Positive boundary points are at exit
from $V$ or satisfy (9) in $U$, by (8)
and (7). In this argument ties always
count as exit from $V$. All endpoint roots
lie in at most $n^C$ new windows, common
given the input window. We justify the
subdivision on the next page.

#pagebreak()
= The score and its stops

For points in any input window the root
angles can be subdivided to length $1/100$
in only polynomially many joint ways.
Indeed the directions of the squares are
given by bounded degree real polynomial
sign tests in $z$, using fixed rays.
Count faces after lifting to the finite
list of monomials. The original window
selects the root from its square. Thus
the angular changes on page eight still
fit in windows. Record the at most three
exceptions individually, allowing all
choices of their indices.

Choose $C_3,C_4$ large and fixed, so
$
    norm(z)<=e^(C_3 L)/100 " on " overline(V), \
    s_l+C_4 L>=1 quad (norm(z)<=4 e^(C_3 L)).
$
Put
$
     Lambda=sum_l (s_l+C_4 L), quad y=B^4+x-Lambda .
$
At a start in (9) we have $y>B^4/2$.
Take a current start $P$ with $y_0=y(P)>=B^4/2$.
Use the component in $U$ through $P$ of
$
     y<m=(1+10^(-6)) y_0, quad max_l s_l<B^16 .               quad (10)
$
The start meets these strict inequalities,
since at $y>=0$ we have
$
             max_l s_l<=Lambda<=B^4+2 B^10<B^12 .
$
Let $cal(X)$ be the closure of that
component in $overline(V)$. Zeros of
$Phi$ are allowed, with $y=-infinity$.

#pagebreak()
= The step to be proved

There is a continuous weight $w$ in
$[0,1]$ on $cal(X)$, subharmonic in its
interior component, such that
$
 w(P)>=e^(-E), quad w>0 ==> y>=0.8 y_0, \
                 E=C n^(3/4) ell^5 .                        quad (11)
$
The positive set lies in a list of at
most $e^E$ windows, common for the input
window containing $P$.

Consequently every positive boundary point
in $V$ is in $U$ and has $y=m$. Indeed (8)
excludes $Z$, and page nine excludes the
upper distance wall. We can start another
step there with a gain in $y$ by a fixed
factor. Since $y<=B^12$, at most
$
                         J_0=ceil(C' log B)
$
steps are possible along any such chain,
even including the comparison of page
eight. In particular
$
                         J_0 E=o(n^rho) .                   quad (12)
$
This is the reason for the range of
$theta$ in the theorem.

We give details of (11) using pages four
to twenty of the #pas. The two lower
depths can now be as small as $K$. We
drop the requirement on switches for
moderate labels. Instead we need to
allow the large powers in $Phi$ and to
improve the cost per step so we can use
(12). There is no bound needed on $D_i$
or $D_j$ in the comparison.

#pagebreak()
= Retaining the tested roots

Take a sufficiently large fixed integer
$c$, chosen after the other polynomial
powers. Among the $ceil(sqrt(n))$ bins
$
      [R,n^c R), quad R=B^100 n^(c r'),
                quad r'=0,...,ceil(sqrt(n))-1
$
choose one with at most $sqrt(n)$ depths
$D_l$, by the disjointness. Here
$
        log R<=C sqrt(n) ell, quad F>=n^c R                 quad (13)
$
for all large $n$ by (1). Take
$R<=D<=2R$ with no $D_l$ in
$[D,D+B^30]$. The $n+1$ disjoint intervals
needed for this fit in $[R,2R]$.

Use lists
$
    P_0={l:D_l<n^c R} union {i,j}, \
    V_0={l:D_l<=D} union {i,j}, \
    J=P_0 without V_0, quad N={1,...,n} without P_0 .
$
They are fixed for the comparisons.
In particular $I subset.eq V_0$,
$card J<=sqrt(n)$ and $D_l>=n^c R$
on $N$. We distinguish these label lists
from the point $P$ and the region $V$.

On the graph with only the roots on $P_0$
specified, keeping *all* squares nonzero,
use the holomorphic coordinate
$
       Y=exp(B^4-m-8) frac(Phi,Phi(Q))
                                 product_l (e^(-C_4 L) G_l).
$
Thus $abs(Y)=exp(y-m-8)$. The normalization
uses the original $Q$ throughout, even when
the current launch is a different point.

#pagebreak()
= Auxiliary functions

With maximum norm between blocks take
$
 A_0=lr((
      e^(-C_3 L) z,(e^(-B^16-8)/G_l)_l,
                          e^(K/2) G_i,e^(K/2) G_j,
                                  e^(D+B^24) H_(P_0),Y )) .
$
Use Euclidean norms inside vector blocks.
On $cal(X)$ we have $norm(A_0)<=1/100$.
In fact
$
 norm(H_(P_0))<=2 e^(-F)+exp(-n^c R+2 B^16)
$
by (7), (10) and the choice of $N$.
All other blocks have the required slack.

On the open set $norm(A_0)<4$ on this
retained graph, take any signs on $N$.
We have at each lift
$
  max_l s_l<=B^16+10, quad
           s_i,s_j>=K/2-log 4, \
  norm(H)<=4 exp(-D-B^24)+exp(-n^c R+2 B^16).
$
Use the #cc with its parameter $M=n+2$,
failure exponent ten and cutoff $D$ here.
Our $C_0$ can be taken sufficiently large
that the two lower bounds exceed its
threshold, of order $ell^9$. Its gap and
field requirements then hold on these
lifts. The two specified strengths are
unrestricted in that result.

Apply its plurisubharmonic test on this
open set upstairs, prescribing the input
window enlarged to half-planes on
$V_0 without {1,i,j}$. Its maximum over
the lifts is plurisubharmonic on the
retained graph by local continuation
and finite maxima.

#pagebreak()
= Smoothing and a jet minor

On $norm(A_0)<=3$ the roots continue on
balls of radius $exp(-C R)$ in $z$, with
small relative changes. Use the bounds on
all the squares on page twelve. On smaller
balls $A_0$ and its first two derivatives
cost at most $exp(n^C R)$. For the new block
$Y$ use (8), $m<=2 B^12$, and the degree
and coefficient bounds of page seven.
The reciprocal roots cost at most
$exp(B^16+10)$ each. Thus even after the
powers in $Phi$ the log cost of this block
is less than $B^26$ for large $n$.

Smooth the preceding maximum as on page
seven of the #pas, using a radial kernel
in $z$ of radius $exp(-n^C R)$ on
$norm(A_0)<3$. This gives a smooth
plurisubharmonic $0<=h<=1$ with derivative
bound $exp(n^C R)$ and $h(P)>=1-n^(-10)$.
Where $h>0$, the visible roots on $V_0$
are in a common list of $exp(C ell^3)$
windows. The angular slack between $pi/6$
and $pi/5$ allows smoothing. Use finitely
many sectors each for $1,i,j$.

Apply the #cp to $H_(P_0)$ at $P$ with
log bound $C R$, valid by the site margins,
(7), (10) and $abs(q_1)=1$. The order and
defect in the jet test are polynomial in
$n$ independently of $R$. In the resulting
frame write $z=(a,t)$, $a in CC^2$. Use
the vector $chi$ of transverse minors of
page nine of the #pas.

#pagebreak()
= A cutoff

As there one may take $P_*=n^C R$ with
$
    Z_0=e^(-P_*) norm(chi)<=1, quad Z_(0)(P)>=e^(-2P_*) .
$
Indeed use the order $q=k(k+6)$ for the
jet defect $k$, with minors of size
$binom(q+2,2)-k$. Cauchy estimates on the
branch charts cost $exp(n^C R)$ even for
first derivatives of the minors.

For a parameter $U_*=n^C R$ with a large
enough power put on $norm(A_0)<3$
$
   Gamma=Z_0 e^(U_* (h-1)) e^(-Lambda)
                    (e^(-4) abs(Y))^(U_(*)/y_0) .              quad (14)
$
Each factor is in $[0,1]$ and has
plurisubharmonic log. The last power
is at least one. Hence the cutoff has
Lipschitz bound $exp(n^C R)$ in charts
on $norm(A_0)<=5/2$. At the start
$
 -log Gamma(P)<=2 P_*+U_* n^(-10)+B^12
                  +U_* (10^(-6)+12/y_0)<=U_(*)/1000
$
using page nine, with $U_*$ large enough.

On the compact region
$
          cal(T)={norm(A_0)<=5/2, Gamma>=e^(-U_(*)/5)}
$
a transverse minor has modulus at least
$exp(-n^C R)$ and $h>=4/5$. We also have
$abs(G_l)>=Gamma$ for every $l$, by the
third factor in (14). On its part with
$Gamma>=e^(-U_(*)/10)$ the last factor gives
$
                        y>=m-y_0/10+12>=0.8 y_0 .
$

#pagebreak()
= A perturbed model

Use pages eleven and twelve of the #pas
on $cal(T)$, with (14) for the cutoff.
The #tp supplies one pair of polynomial
combinations of $H_(P_0)$ using polynomials
of degree $n^C$ with coefficients bounded
by one. Take an integer $2<=k'<=n^C$
bounding the local degrees with multiplicity,
the one variable counts and the exponent
in the inverse estimate there. These bounds
depend polynomially on the jet order.
The common log precision bound for the
local charts, transverse cylinders and
their boundary and inverse estimates can
be taken to be
$
           U_*+k'+n+10<=A_*<=n^C R .
$
For the chart count a mesh $exp(-n^C R)$
and all signs fit within $exp(n^C R)$
charts after increasing the power.

Set
$
   Q_*=1+log k', quad J_*=ceil(frac(log(10 k'),log(1.005))), \
   P_s=1000^s (k')^C A_* quad (0<=s<=J_*), quad
                        T'=1000 k' P_(J_*) .
$
Take the power large as in (6) of the
ascent argument. In particular $T'<=n^C R$,
with fixed power independent of $c$ before
choosing $c$. Use the #pd there at precision
$T'$ for one affine perturbation $g'$ of
the two combinations. We have a smooth
model curve $cal(C)$ on the retained graph
with no vertical component and
$
    norm(dif g'_1 and dif g'_2)>=e^(-C T')
           quad "on " cal(C) inter {norm(A_0)<=2}.           quad (15)
$

#pagebreak()
= Uniformity in the bin

In (15) the net needed for the affine
perturbation at scale $eta e^(-C T')$
has size at most $eta^(-6) exp(C T')$ for
$0<eta<1$, including all retained signs.
The probability bound for two small values
and a small derivative wedge uses
$eta^8 exp(C T')$, as on page twelve of
the #pas. This uses the branch charts of
page thirteen, with log bounds $n^C R$
included in $A_*$.

The degrees in the model equations after
clearing and adjoining the quadratics are
polynomial in $n$. We may use a variable
for the reciprocal of the product of all
$G_l$ to keep the model on the open graph.
The large degree in $Y$ is absent from
these equations. The same applies to all
cylinder and local valence arguments
for the model.

Now choose $c$ so that $n^c R$ dominates
the required multiples of $T'$ and the
costs $n^C R$ above. These powers do not
require the depth of any retained charge,
by the jet test with just the anchor and
the upper bounds in the charts. By page
twelve, throughout $cal(X)$ we have
$
                        norm(g')<=2e^(-T') .
$
Here the perturbation has size at most
$e^(-T')$ including on the spatial range
in use. At points of $cal(T)$ in this
actual family the inverse estimate gives
a model root over the same $t$ within
$
            (2 e^(A_*-T'))^(1/k')<=e^(-40 P_(J_*)).
$
This gives the proximity input even at
multiple roots.

#pagebreak()
= Cost of projection

Put
$
   B_1=sqrt(n) ell, quad Z'=(z,(v_l)_(l in P_0)), \
   cal(R)=cal(C) inter cal(T) inter {norm(A_0)<=2}.
$
We claim
$
 integral_(cal(R)) lr(( norm(grad Z')^2+norm(grad A_0)^2
                +sum_l norm(grad G_l)^2 ))<=exp(C B_1) .     quad (16)
$
Use the area argument on pages thirteen
to sixteen of the #pas. By (13) we have
$log T'=O(B_1)$. Polynomially many spatial
boxes of inverse polynomial size suffice.
In each keep up to three exceptional
retained roots as separate variables.
All other retained squares continue with
small relative changes and polynomial
inverse bounds in an enlargement. Indeed
at a chosen point of the box use the
four-column estimate for the small squares
as on page six. That part uses only a
polynomial bound on $z$.

The list from page thirteen applies by
$h>=4/5$. Each of its windows prescribes
at most one branch per ordinary visible
root on the box by the angular lengths.
The $J$ signs cost at most $2^(sqrt(n))$
choices. Hence each box uses at most
$exp(C B_1)$ ordinary branch choices.

For the coordinate projections of (16)
assign each point to a coordinate of
largest absolute derivative on a unit
tangent in the $z$ metric. That derivative
has modulus at least $1/sqrt(3)$ since $z$
itself is included. In that coordinate
fiber the system formed with $g'$ has
Jacobian determinant of modulus at least
$e^(-C T')$ by (15).

#pagebreak()
= The new coordinate in a fiber

Adjoin the equations $v_l^2=G_l$ for
the separate roots. Each contributes a
factor $2v_l$ to the Jacobian determinant
before clearing poles. At an assigned
point all $s_l<=B^16+10$ by page twelve.

As on page fifteen of the #pas, clear
the separate denominators in $g'$ and
the selected coordinate equation. For
$Y$ use powers at most $B^8$ of each
separate root, by the degree of $Phi$.
In a reciprocal block clear one $G_l$
even if the root was not retained.
At a zero, clearing multiplies a row
of the derivative by the clearing factor.
The additional log losses are at most
$C B^24$ including all separate roots.
Thus the lower bound $e^(-C T')$ still
holds with an enlarged constant.

The cleared equations are holomorphic
on the enlarged spatial box times a
polydisk of polynomial radius in the
separate variables. Use radius large
enough that the counted values are in
the inner quarter. All equations have
modulus at most $exp(C T')$. Indeed the
ordinary roots and their reciprocals
have polynomial bounds, the powers of
the separate variables are at most
$2 B^8+O(1)$ per root after clearing, and
the coefficient costs of $Y$ are bounded
using pages seven and eleven. The fiber
value of $Y$ costs at most two. The
remaining coefficients are controlled
by $D+B^24<=3R$ and the polynomial degrees
and coefficient bounds for the model.
No lower bound on $Phi$ at a model point
is needed.

#pagebreak()
= Finite counts and comparison surfaces

We can therefore use page sixteen of the
#pas. The inverse derivatives and second
derivatives at the assigned points cost
$exp(C T')$, using Cauchy estimates on
the enlarged boxes. Disjoint balls of
radius $e^(-C' T')$ then retain a regular
root apiece in one Taylor approximation
of degree $ceil(C'' T')$ per fiber, box
and ordinary branch choice. Here take
$C'$ large, then $C''$ large enough for
first derivative approximation and
contraction on the smaller balls.
Bézout in at most six variables bounds
the number per such choice by $(C T')^6$.
The points have distinct tuples of these
variables. All projected ranges have
polynomial radii. The area formula and
page seventeen now give (16).

Apply the #mt with the #ps as on pages
seventeen to nineteen of the #pas. Use
$cal(X)$ as actual compact family and
project away the $N$ roots. Use all
interior disks in (10) on the normalization.
The scale and mass hypotheses there use
the chart estimates, proximity and small
transverse cylinders verified on pages
thirteen to sixteen here. In particular
the matching of nearby roots uses the
same fixed $k'$ bound at all scales.
Take buffer $10^4 A_*^2 P_s$ for the
terminal disks as there. The model degree
and number of marks from ends and critical
points are at most $exp(C A_*)$. The model
has no extra equation for $Y$ and the
zero squares on $N$ are excluded by the
same open graph condition.

#pagebreak()
= Signs on the omitted list

We spell out which area bound this uses.
Each representative for the mass and area
comparisons on page eighteen of the #pas
is within $e^(-6 P_s)$ in $Z'$ of a
witness with $norm(A_0)<=1.5$ and
$Gamma>=e^(-U_(*)/15)$. The chart and
Lipschitz bounds give $norm(A_0)<=2$
and $Gamma>=e^(-U_(*)/5)$ at the
representative. Distinct retained root
choices cannot collide within that
distance by the reciprocal block.
Thus regular representatives use (16)
with bounded overlap as there, and terminal
representatives are constant in the area
calculation. This is the replacement for
the strong product in the surface proof.

For all labels of $N$ use $abs(G_l)>=Gamma$
on $cal(T)$. The estimates for the squares
in the surface proof use the spatial bound
and the same four-column estimates, with
threshold parameter $C L$. Their sectors
on the common five-vector $(1,z,u)$ cost
only polynomially many words. The mass
comparison and sign tests hence give the
analytic inputs (10), (12), (13) of the
majority argument as on page nineteen of
the ascent argument.

Take the parameter $B_1$ in (2) on page
three of the surface proof to be a large
constant times ours, covering (16) and
$log T'$. With $Q_*=O(ell)$, the cost
in the exponent after the majority
transfer is at most
$
             C(B_1+L sqrt(n Q_* B_1)) ell Q_*
                                   <= C n^(3/4) ell^4 .
$
This uses the integer choice following
(2) there and $log P_(J_*)<=log T'$.

#pagebreak()
= Finishing the step

The transfer gives a continuous subharmonic
weight with launch value at least one,
supported on $Gamma>=e^(-U_(*)/10)$.
Its upper bound and the number of windows
needed on $N$ cost at most the exponential
on page twenty. The output list there can
be common to all starts in the input
window. Indeed only the input window,
the sector list and common numerical bounds
are used for the list, as on page twenty
of the #pas. Take the same upper bounds
for all choices of frame and model.
Any exceptions on up to three labels in
a packet can be filled by subdivision
at polynomial cost over all their choices.

Include the visible list on $V_0$ and
allow all directions by fixed subdivisions
on $J$. This fits (11). Divide by the
upper bound for the weight. The lower
bound on $y$ follows from page fourteen.
When $N$ is empty one can simply use
$
                (1+10 (log Gamma)/U_*)_+
$
with value zero when $Gamma=0$.
This has launch value at least $0.99$
and uses only the lists on $V_0,J$.
In either case we have proved (11).

The improvement in (12) uses both parts
of the bin choice. A single comparison
costs the square root of $n$ up to logs
in the exponent of the area, even though
the *logarithm* of the precision needed
for the omitted terms may have this same
size. Using the much larger allowance in
the original ascent argument at each step
would not give (12).

#pagebreak()
= Boundary comparison

Form a finite list of windows by starting
with the one at $Q$ and including all
outputs through $J_0$ steps, allowing also
page eight. That preliminary step costs
at most $e^E$ in both windows and reciprocal
launch value. Enlarge the windows to open
packets. There are at most $exp(2 J_0 E)$
of them. Let $h_*$ be the harmonic extension
in $V$ of the indicator of their union on
$partial V$. Its lower limit at every point
of this open union is one, by regularity
of the boundary of $V$.

At starts with at most $k$ steps left in
the list, including the current step, we
have
$
                          h_*>=e^(-k E).
$
Here take $J_0$ large enough on page ten
that every history terminates within the
list. Indeed at the final step all positive
boundary points are exits covered by the
union. Compare $h_*$ with the continuous
subharmonic weight $w$. For the induction,
at any other step every positive boundary
point inside $V$ permits the next launch in
the corresponding window and has
$h_*>=e^(-(k-1) E)$. Hence
$h_*>=e^(-(k-1) E) w$ by the boundary
minimum principle. This argument needs
no regularity of any internal stops.
The list includes all choices of next
windows and the bounds are uniform in
the launch. No selection of a conditional
law is required.

Thus one of these packets has probability
at least $exp(-3 J_0 E)>p$ at $Q$ by (12).
This contradicts page six, proving (4).

#pagebreak()
= All the moderate labels

Here is a cumulative consequence of (4).
Keep the same fixed parameters and $F$ as
above. Take a higher level $F''$ with
$
            frac(F''-F,1+F)>=exp(4 n^rho).
$
On any connected subset $S$ of
$ {g>=F''}$ with
$
                       diam z(S)>=e^(-B^2)
$
we have *everywhere*
$
 sum_(l:D_l<=B) frac((tau_l-K)_+,X_l-K)<=1+20/B ,              quad (17)
$
where
$
           X_l=max(K+1,2 D_l/3+C_1 ell), quad
                   tau_l=min(s_l,X_l) .
$
The truncation allows a single contact
near the vertex of its cone, where the
column can be small. If at least two
moderate depths exceed $K$ there is *no*
truncation of either, or of any others,
by page six. With at most one such depth
the estimate holds directly.

We prove the bound when two or three of
the moderate depths exceed $K$. The labels
can vary throughout $S$. Choose a regular
level $F'$ intermediate so that both
successive comparisons satisfy (1), for
example with $F'/(1+F)$ between
$exp(2 n^rho)$ and $2 exp(2 n^rho)$.
Use the connected component $U'$ of
$ {g>F'}$ containing $S$.

#pagebreak()
= Removing the exceptional balls

For either collection (3), every point of
$U'$ can be approached within $e^(-2B^2)$
in position by a point of $U'$ outside
the balls. Indeed distances in projection
from the given point cover an interval
from zero to at least $e^(-B^2)/3$ by
connectedness and the diameter bound.
The excluded intervals have total length
at most twice (3). For points of $S$ the
same assertion holds within $S$ itself.

Each $s_l$ for $D_l<=B$ changes by at most
$B^(-2)$ at this proximity, by (7), the
polynomial Lipschitz bounds for $G_l$ and
$abs(G_l)>=e^(-2 B)$. This estimate compares
values even on different sheets. First
use (1) for $F,F'$. For any two moderate
labels on $U'$ with both depths exceeding
$K$, we get
$
       frac(s_i-K,X_i-K)+frac(s_j-K,X_j-K)<=1+5/B .          quad (18)
$
If both exceed $K+B^(-2)$, apply (6) at
the nearby point in the basic region for
this pair and return. Otherwise the smaller
numerator costs at most $B^(-2)$ and the
other term is at most one by page six.

This is (17) on $S$ when just two labels
contribute. It also bounds the two terms
where a third label is to be released.
The same bound for those terms holds when
one or both depths equal $K$ and both
are at least $K$, by the column estimates.

#pagebreak()
= Three labels and a consequence

Suppose three moderate labels have depths
above $K$ at a point in $S$. If the smallest
excess is at most $B^(-2)$, (18) suffices.
Otherwise take a nearby point in $S$
outside (3) for $F',F''$ as on page
twenty-four. Use the region in $U'$ where
all three depths exceed $K$. This satisfies
(2) for any two of them. On its internal
boundary relative to $ {g>F'}$ all three
depths are at least $K$, one equals $K$,
and (18) applies as on the preceding page.
Use (5) for the three roots at the nearby
point. All three are in $I$ and the
absolute log errors for the depths are
at most $2/B$. Integrating (18) on the
boundary and returning to the original
point gives (17). No fourth term occurs
by (7).

In particular take $D_j>=3K$, $D_j<=B$
and $s_j>K$ at a point of $S$, and suppose
$
                     norm(W_j)>=exp(-a), quad a>=0 .
$
For every other $D_i<=B$ we obtain
$
 (s_i-K)_+<= C (1+D_i)
                    lr((frac(a+ell,D_j)+1/B)) .              quad (19)
$
Indeed when the left side is positive,
$X_j-s_j<=C(a+ell)$ by the definition of
$W_j$ and the polynomial upper bound for
$C_j$. Also $X_j-K>=D_j/3$. Now use (17).
For example if $D_i<=D_j$, the excess in
(19) costs only $O(1+a+ell)$.

The estimate does not force the loss of
a contact far below its allowed maximum.
Two inactive charges can still have large
depths, even with (17).
