#set document(title: "A folded sign test by deleting low Taylor orders")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let am = link("maxwell-active-minors.typ")[active pole proof]
#let dp = link("maxwell-distance-priority.typ")[distance priority argument]
#let gl = link("maxwell-green-levels.typ")[Green level construction]
#let card = math.op("card")
#let intt = math.op("int")
#let ii = math.upright("i")
#let grad = math.nabla

= A sign test with changing sets of roots

Consider a family of analytic expressions in
two complex variables with square roots. Some
expressions omit one or two roots and extend
well across their branch loci. In estimating
the family near a maximum of a logarithmic
score we would like to use *different* omissions
on different charts.

There is a difficulty with surface arguments.
If two choices of a sign can be identified
while a root is small, how do we separate them
again when it grows? The quotient can fail to
be Hausdorff.

We give a test under explicit local comparison
hypotheses. It keeps the signs of one fixed
sublist on an auxiliary surface. The remaining
terms can be larger than the tolerance in the
score. We suppress their effect by removing
a small initial segment of the Taylor series.
A high logarithmic growth rate makes the same
deletion cheap on the desired terms.

We also treat finer scales at which all the
input signs can be retained from the start.
Our results are conditional paper estimates.
In particular we specify the local hypotheses
required of any differential operators used
to remove poles.

#pagebreak()
= Data for one band

Let $n$ be large. Put
$
 ell=log(n+2), quad K=n^(0.002), quad T=n^(1.01), \
 Lambda=T/(100 ell), quad X=n^(0.95)+n^(2/3)ell, \
 gamma=10^(-10), quad kappa=10^(-7), quad
 sigma=10^(-4), quad eta=10^(-5) .
$
Use a precision $n^(0.006)<=b<=n^(0.97)$.
All polynomial bounds have fixed exponents.
Constants $C$ can increase, depending only
on these and the other fixed data bounds.

On a compact metrizable space use continuous
$Y=(y,t) in CC^2$, $norm(Y)<=n^C$, and up to
$n$ continuous nonzero actual roots $u_i$.
A test disk is
a continuous map of the open unit disk into this
space with $Y$ holomorphic. Use polynomial
squares $G_(i)(Y)$ of fixed degree and polynomially
bounded coefficients. For some fixed sufficiently
large $C_0$ put $delta=n^(-C_0)$. Require
$
          abs(u_i^2-G_(i)(Y))<delta/10^5
$
and at every point in the coordinate range,
also within a fixed inverse polynomial
neighborhood, at most three $abs(G_i)<=10delta$.
It suffices to have the latter on the whole
bounded coordinate box after enlargement by one.

On a set $I$ of the labels use additional
continuous determinations
$
     v_i^2=G_(i)(Y), quad abs(G_(i)(Y))>=e^(-n^(0.95)), \
       abs(arg(v_i/u_i))<=1/100 quad "if" abs(G_i)>10delta .
$
Here and below angles use circular distance.
The $v_i$ are automatically holomorphic on
test disks. Assume at most two $abs(G_i)<=e^(-K/3)$
on $I$ throughout the coordinate range.

#pagebreak()
= Probes

Fix $D_i>=0$ for $i in I$. Use polynomially
many recipes $a$, each deleting a set
$S_a subset.eq I$ of at most two labels.
It is legal when
$
           abs(G_i)>e^(-K) quad (i in I without S_a).
$
The associated probe is a scalar or a vector
of polynomially many components of the form
$
 A_a=A_(a,0)(Y)+sum_(i in I without S_a)
                         e^(-D_i) A_(a,i)(Y,v_i).             quad (1)
$
Use maximum norm on components. Each summand
before its exponential weight is holomorphic
on these sheets, extending with upper bound
$exp(C K)$ when the indicated square has modulus
above $e^(-2K)$. Use the same bound on the
term with index zero. Thus all the probes legal
at a point extend to a bidisk of radius $e^(-C K)$
there with the same kind of bound. The signs of
deleted labels are irrelevant.

For $d$ equal to $b,0.99 b,1.01 b$ use
$
 M_(a)(d)=max_(abs(w)<=e^(-d)) norm(A_(a)(y+w,t)) .
$
We also use such notation at intermediate
precisions. Work with the given local sheets.
A constant $H$ on this band satisfies
$abs(H)<=C T$. Define
$
 q_(a)(d)=H+log M_(a)(d)+w_(a)(d)+psi, quad
                     Q(d)=max_(a " legal") q_(a)(d) .         quad (2)
$
Here $log 0=-infinity$ and an empty maximum
also gives $-infinity$. The weights in (2)
are specified next.

#pagebreak()
= Weights and upper bounds

At each precision use weights plurisubharmonic
on the local model charts. Assume
$
  abs(w_(a)(d))=o(gamma Lambda), quad
                        abs(psi)<=10^(-6) Lambda              quad (3)
$
on the actual space for legal recipes.
The first bound includes the subtraction of
a fixed derivative order times $d$ or a fixed
multiple of the sum of $log abs(G_i)$ over
undeleted labels. The latter sum costs
$O(n ell+n^(0.95))=o(gamma Lambda)$ on page two.

For precision $b$ the weights should be readable
on just the signs retained on page five.
Specifically use fixed functions of $Y$ and
these signed roots, extending near the actual
points where needed. On bidisks of radius
$e^(-(1+kappa)b)$ in $(y,t)$ on the same sheet
at such a point assume Lipschitz bound
$e^(b+C K)$ in these coordinates for the common
$psi$ and the legal $w_(a)(b)$. We always mean
the indicated extension from that center,
even up to the edge of legality. The extensions
need only be taken around near points as on
page five. They agree on overlaps on the same
sheet and give the prescribed weights wherever
legal at actual points on that sheet. The common
weight can be zero.

Require the three bounds
$
          Q(d)<=2gamma Lambda-Lambda log(d/b).               quad (4)
$
They are the comparisons available just below
an upper priority threshold when maximizing
the raw log score plus $Lambda log d$.
The constant $H$ centers the threshold. Only
these three comparisons are used here.

#pagebreak()
= Local hypotheses

Retain throughout this band and precision
$
                    P={i in I:D_i<H-sigma Lambda}.
$
Call an actual point near if $Q(b)>=-40gamma Lambda$.
At every near point assume the following.

+ *Guard.* In every legal recipe within one
  of the maximum in (2) at $b$, all undeleted
  squares on $I$ have modulus at least
  $e^(-K+10ell)$.
+ *Clearance.* Every $i in P$ has
  $abs(G_i)>=e^(-(1-eta)b)$.
+ *Comparison.* For every $S$ with
  $
    {i in I:abs(G_i)<=e^(-K+ell)} subset.eq S \
                    subset.eq {i in I:abs(G_i)<=e^(-K/2)}
  $
  take all recipes with $S_a=S$. For some such
  recipe and a fixed $C_1>=0$ we have
  $
        log M_(a)(b-C_1)>=-H-psi-100gamma Lambda.              quad (5)
  $
  The choice of recipe in this group may vary
  with the point. Every member is legal.

Clearance is equivalently an implication from
one very small square to a lower bound for its
charge depth. In a Coulomb application this can
require recovering that charge from a projected
vector of field components.

We also use a cyclic order on $I$ with at most
$C n^(2/3)$ crossings of every modulus threshold
for $abs(G_i)$ at every $Y$ in range. One can
instead assume the same bound for the order
restricted to $P$. It follows there by shortcutting.

#pagebreak()
= The band test

A window prescribes a direction for every
$u_i$, with angular tolerance $pi/5$. Put
$
                   E=C (X+sqrt(n X) ell) ell .
$
*Theorem.* For any input window there is a
continuous function with values in $[0,1]$,
subharmonic on all test disks, with value at
least $e^(-E)$ in that window where $Q(b)>=0$.
Its positive set lies in
$
                   Q(b)>-20gamma Lambda                      quad (6)
$
and is covered by $e^E$ output windows.

One can use an open subset of a compact space
as the actual space, keeping all the uniform
bounds. Limit points used for constructing
the auxiliary surface below need not themselves
be actual points. All continuity and pullback
assertions in this version are relative to the
open subset.

In the proof we use the surface argument of
pages nineteen through thirty-one of the #am.
We will check in particular the scale of the
chart count, the use of local representatives
when *different* recipes are used on overlapping
charts, and the sheet condition in passing from
an actual point to this surface.

The first part of the proof prepares one
logarithmic score on the retained signs, then a
scalar analytic function per chart for locating
groups of nearby zeros. The score and the
scalar function will serve different purposes.
This separation lets us use vector probes without
choosing a winning component continuously.

#pagebreak()
= Deleting low Taylor orders

Set
$
           mu=Lambda/b, quad k=ceil(110 sigma mu), quad
                         r=e^(-b) .
$
Thus $mu$ tends to infinity even at the largest
permitted $b$, and $b ell^C=o(gamma Lambda)$
for every fixed $C$. Write $A_a^P$ for (1)
restricted to $P$, keeping the term indexed by
zero. For a function $A$ denote its Taylor
tail in $y$ by
$
 B_(k)(A,Y,w)=A(y+w,t)-
       sum_(h<k) frac(partial_y^h A(Y),h!) w^h ,
$
starting at $h=0$. Write $M_a^*$ for the
supremum of $norm(B_(k)(A_a^P,Y,w))$ on
$abs(w)<=r$. Wherever a recipe is legal,
$
 max_(abs(w)<=r) norm(B_(k)(A_a-A_a^P,Y,w))
                         <= exp(-H-8sigma Lambda) .          quad (7)
$
Indeed each omitted, undeleted term has the
bound $exp(-H+sigma Lambda+C K)$ on the disk
of radius $e^(-C K)$. The geometric series
from order $k$ gains $exp(-k(b-C K))$ up to
a fixed factor. This proves (7) also in a
neighborhood where those terms still have
squares of modulus above $e^(-2K)$ with the
same chart bounds.

Deleting the terms without taking the tail
could lose the precision $sigma Lambda$. The
opposite cost of taking the tail will be small
by the upper bound at $1.01 b$.

#pagebreak()
= Reading the score without omitted signs

By (2) through (4), for every legal recipe
the deleted Taylor polynomial of the *full*
$A_a$ has norm at most
$
       k M_(a)(1.01 b) e^(0.01 b k)<=exp(-H-0.009 Lambda)
$
throughout $abs(w)<=r$. Here
$log(1.01)>0.0099$ and $k b<=0.0111 Lambda$.
Consequently
$
                      abs(M_a^*-M_(a)(b))
                       <=exp(-H-7sigma Lambda) .             quad (8)
$
Near points have a winning $M_(a)(b)$ at least
$exp(-H-2 dot 10^(-6) Lambda)$ by (3).
Thus the maximum in (2) at $b$ is preserved
up to $o(1)$ in log by the tails, using just the
same legal recipes. Conversely the presence of
even one such high tail certifies a corresponding
lower bound at an actual point, independently of
its omitted signs.

We will use this also locally in the retained
graph with equations $v_i^2=G_i$ for $i in P$.
At a near point these roots persist holomorphically
in a bidisk of radius $e^(-(1-eta/2)b)$ by
clearance. The model terms of a legal recipe
only use the undeleted retained roots and are
holomorphic on a much larger bidisk of radius
$e^(-C K)$ in the coordinates. Even when some
deleted signed coordinates get very small, the
terms have the same extensions over their
branch loci.

Write $J$ for a changing bound $e^(C K)$ in
the coarse regime. In particular $log J=o(b)$.

#pagebreak()
= A common germ near the centers

At the retained projection of any near point
form on the neighborhood (10) of page ten
$
 U=max_a (H+log M_a^*+w_(a)(b)+psi),                          quad (9)
$
using just the recipes legal at the original
point. This is plurisubharmonic by taking
logarithmic suprema of holomorphic functions
of the center and using the weights. It is
finite, continuous and varies by $o(1)$ in
this neighborhood. Here are details for the size
and the agreement of these germs.

For a *relative* bound at
the relevant values, take as reference for each
recipe the greater of its central $M_(a)(b)$ and
$
                  exp(-H-psi-w_(a)(b)-50gamma Lambda).
$
On the $w$ disk of radius $(1+n^(-C))r$ the
full probe is at most twice this reference.
Indeed interpolate the logarithmic suprema on
$r$ and $2r$ by the three circles inequality.
Their respective upper log bounds differ by
at most $O(T)$ with the reference used at $r$,
so a large fixed power suffices. This estimate
persists for $t$ displacements $e^(-V)$ with
$V=n^C$ sufficiently large using the absolute
Cauchy bounds on the original chart. This defines the smaller thickness
used in $t$ below.

#pagebreak()
= Thickness in the two coordinates

In (9) and the regularity
assertion on page nine use neighborhoods
$
          abs(Delta y)<e^(-(1+kappa)b), quad
                              abs(Delta t)<e^(-V).           quad (10)
$
For $y$ displacement use Cauchy on the slightly
larger $w$ disk of page nine and differentiate
the tail. Its derivative in sup norm costs at
most $n^C e^b$ times the reference. Indeed this
holds for the full function and each of the
$k$ Taylor terms by Cauchy on circles within
that disk, and the omitted tail has an
exponentially smaller bound by (7) also after
this derivative up to a polynomial factor times
$e^b$. For $t$ use the absolute Cauchy estimate
on the larger chart, increasing $V$ so even
after division by the reference the change is
at most $e^(-10b)$. Thus winners remain within
$o(1)$ in log of winning at the center, by (8)
and the weight bounds. The clipped low terms
in the reference choice cannot compete.

By the guard every possible winner in (10)
is also legal at any other near center whose
neighborhood overlaps there. On the same
retained sheet its score is identical there,
since the remaining roots on $P$ are the same
and the probe extensions agree by continuation.
Thus the germs agree. We have throughout them
the Lipschitz bound $J e^b$ in $y$ for (9)
and the comparison with the central score
$Q(b)$ to within $o(1)$.

In particular a near point where some recipe
is just about to become legal provides no
obligation to evaluate that new recipe.

#pagebreak()
= Restricting the number of charts

Take a cyclic product on $P$ with unit phases
$alpha_i$,
$
 W=product_(i arrow.r l)
             lr(( abs(frac(1+alpha_i v_i/(alpha_l v_l),2))^2
                                        +n^(-4)))^(1/2) .
$
Use one on an empty list. Its logarithm is
plurisubharmonic and Lipschitz with bound $J e^b$
in (10), by clearance. For the latter estimate
differentiate each squared regularized factor
in log. Large ratios give bounded derivatives
in relative changes of the two roots, and the
regularization costs at most a polynomial
otherwise. Each relative derivative costs
$n^C/abs(G_i)<=n^C e^b$.

At near centers we have $log W<=C_2 X$, and
$log W>=-C_3 X$ restricts the retained choices
to $exp(O(X))$ windows for every fixed $C_3$.
This is page twelve of the #am. Indeed the
variation of $log abs(v_i)$ on the cycle is
$O(n^(2/3) ell+n^(0.95))$ by threshold crossings,
then the at most three small values. Divide
the squared factors by the corresponding
arithmetic means of the squared moduli after
normalization. The remaining factors have
the form
$
  (1+epsilon_i epsilon_l d_(i l))/2+O(n^(-4)), quad
                        abs(d_(i l))<=1
$
for signs from reference half-planes. Rounding
$d_(i l)$ upwards in the bound at mesh $1/n$
costs a constant in the sum over signs by the
cycle expansion there. Only polynomially many
rounded lists and reference sector words occur
by fixed-degree sign conditions on $Y$.

#pagebreak()
= A localized score

For one input window on the $u_i$ take
polynomially many choices of phases to ensure
that at each matching near point some choice
rotates every retained root to within $1/n$
of positive real. Indeed all but at most three
of those roots match the input directions to
within $pi/5+1/100$. Their squared angles on
a mesh of size $1/(10n)$ are given by
polynomially many joint sector words since
the squares are polynomials of fixed degree.
The angle restriction then fixes the lift of
each small arc that can be used. Record the
other labels and their signs separately.
By the geometric mean the corresponding
$log W$ is at least $-C/n$.

For each of these phase choices put
$
        h=1+frac(U,Lambda)
           +frac(gamma,100 C_2 X) (log W-C_2 X) .            quad (11)
$
Enlarge $C_2$ if necessary. We prove the
assertion for matching starts with the above
phase accuracy, then take the maximum.
Call such starts with $Q(b)>=0$ launches.
Thus at a launch $h>=1-0.02gamma$ for large
$n$. At every near projection $h<=1+3gamma$.
Use as centers for the surface all near points
with
$
                         h>=1-12gamma .                     quad (12)
$
They satisfy $log W>=-C_3 X$ for a fixed $C_3$
by (4) and the comparison on page ten.
In particular they have the retained window
bound of page eleven.

On the neighborhoods (10) the function (11)
is continuous plurisubharmonic and its changes
in $y$ are bounded by $J e^b$ times displacement.

#pagebreak()
= Coarse boxes

We next give a collection of charts in the
$(y,t)$ plane. Keep coarse information on signs
in a chart, even though the witness surface
below will continue *all* the retained signs.
For a retained projection use one auxiliary
complex coordinate per retained label
$
                B_i=chi(e^K abs(G_i)) v_i
$
with a smooth real cutoff zero up to one and
one from two on. For now we use this vector
only for a net. Use Euclidean distance in
$(y,t,B_i)$. This can forget small-root signs.

Take a maximal $d_0$ separated set of centers
in these coordinates with $d_0=e^(-C_4 K)$.
We choose $C_4$ sufficiently large after the
fixed chart and cutoff estimates, hence
$1/d_0<=J$ in the changing notation.
There are at most $exp(C X)$ net points.
Indeed in one retained window the coordinates
$B_i$ are Lipschitz in $Y$ with bound $e^(C K)$
by factoring differences of squares above
the cutoff and using the cutoff at its edge.
Use a mesh in the four real coordinates of $Y$
and pages eleven and twelve.

Any ball of radius $100d_0$ meets at most $J$
net points. Indeed cluster their base points
in one chart. Above twice the cutoff the signs
are fixed by the auxiliary vector within this
ball, apart from at most two labels by page two.
For those choose both local signs when needed,
since only values of $abs(G_i)>=e^(-K)$ can
contribute to the auxiliary vector. Then use
the same Lipschitz mesh. All statements apply
also to the closures of the sets of centers.

#pagebreak()
= One vector per box

Use the chart of a net point within embedded
distance $10d_0$ and call points within
$50d_0$ neighbors. At the net point take
$
            S={i in I:abs(G_i)<=e^(-3K/4)} .
$
This choice satisfies both inclusions on
page five everywhere in range. All undeleted
retained signs agree between points in range
in the local branch charts. Write $A$ for the
vector of *all* the probes deleting exactly $S$,
using just their retained terms. It is a single
analytic function on the chart extending to a
bidisk of radius $e^(-C_5 K)$ about the net point
with upper bound $J$. Here $C_5$ is chosen before
$C_4$, so the bidisk has room for large fixed
enlargements of the working box.

For grouping near zeros use the vector
$
                     B=frac(e^(-k b),k!) partial_y^k A .
$
It is holomorphic on half this bidisk with
norm at most $e^(C T)$ by Cauchy. For scalar
or vector $B$ let $L_(B)(d)$ denote the log
supremum at precision $d$ as on page three.
At each center in range the following bounds
hold with $epsilon=0.00014$.
$
         L_(B)(b-C_1)>=-H-epsilon Lambda,                     quad (13) \
 L_(B)(d)<=-H-Lambda log(d/b)+epsilon Lambda
            quad (d=0.99b,1.01b).                            quad (14)
$
Only the lower bound at the central precision
will be used.

#pagebreak()
= Checking derivative sizes

For (13) use (5) at each center. The deleted
Taylor polynomial of the corresponding full
probe is still bounded by $e^(-H-0.008 Lambda)$
on the disk of radius $e^(-b+C_1)$ by page eight,
since $C_1 k=o(gamma Lambda)$. The omitted tail
estimate (7) still holds with $7sigma$ in place
of $8sigma$. At some point the retained tail
therefore has norm at least
$exp(-H-2 dot 10^(-6)Lambda)$ by (3).
The integral remainder formula along the
segment from the center bounds this tail by
$e^(C_1 k)$ times the supremum of $norm(B)$,
proving the lower bound with room.

For (14) apply Cauchy to the *full* probe,
using the disk of radius $2e^(-d)$ about the
center. Its log supremum has the upper bound
from (2) through (4) at $d$, with extra cost
$o(gamma Lambda)$ for this enlargement.
Indeed interpolate in log radius between
$e^(-d)$ and the chart radius $e^(-C K)$ with
upper log bound $C K$. The extra cost is
$O(T/b)=o(gamma Lambda)$ since $b$ dominates
every fixed power of $ell$. Differentiating
with the normalization on page fourteen costs
at most $0.01 b k<=0.000111 Lambda$ in log.
For the omitted terms differentiate directly on
the larger chart as in (7), gaining
$exp(-k(b-C K))$ up to a polynomial factor.
Since $k b>=0.011 Lambda$, these terms have
log norm at most $-H-0.0108 Lambda$, smaller
even than the inner target in (14).

Thus one can take $epsilon/2$ in (13) and
$0.9epsilon$ in (14). No single component
needs to win at two centers.

#pagebreak()
= Replacing a vector by a scalar

There is one scalar analytic $f$ per chart
obeying (13) with $b-C_1$ replaced by $b-C_1-2$
and (14), at all centers in range. Its log
supremum on half the original bidisk is
polynomially bounded above.

Indeed use
$
                f=sum_(l,h) c_(l h) y^h B_l ,
                   quad 0<=h<=d'=ceil(ell^2),
$
where $l$ runs over the components and the
coefficients are independent uniform unit-disk
variables. The upper bounds are immediate
since $O(d' ell)=o(gamma Lambda)$. At one center
choose a component $B_l$ giving (13) with
$epsilon/2$. Condition on all other components'
coefficients. For the resulting scalar to have
log supremum below $-H-0.9 epsilon Lambda$ on
the disk of radius $e^(-b+C_1+2)$ the admissible
coefficient vectors for this component must
have diameter at most
$
                  exp(-0.3 epsilon Lambda)
$
in maximum norm. To see this, take two such
vectors and let $P'$ be their difference
polynomial. On some circle with radius between
twice and three times $e^(-b+C_1)$ about the
center, $abs(P')$ is at least its coefficient
norm times $exp(-C d'(b+ell))$.

Indeed factor $P'$ into linear factors, dividing
each finite root factor by one plus the modulus
of its root. The overall constant is then at
least the coefficient norm by multiplication.
Choose the radius avoiding the distances of
all its roots by $c e^(-b+C_1)/(1+d')$ for
a fixed small $c$. Very distant normalized
factors are bounded below by a constant.

#pagebreak()
= Uniformity in the centers

Apply the maximum principle to $B_l$ inside
this circle and use (13) and
$d'(b+ell)=o(gamma Lambda)$. The smallness
of $P' B_l$ gives the claimed diameter.
The conditional probability is therefore
at most $exp(-c' d' epsilon Lambda)$ with
fixed $c'>0$.

Use an $e^(-C T)$ net of the centers in the
four real base coordinates, with at most
$exp(C' T)$ members for fixed $C,C'$. The
probability estimate pays for this net since
$d' Lambda/T$ tends to infinity. The central
log bound transfers to every center with the
stated slack by Cauchy's estimate on the larger
bidisk and $abs(H)<=C T$, choosing the mesh
constant sufficiently large. The same base
point needs only one comparison in a chart
since the analytic vector there is fixed.
This proves existence separately in each of
the finitely many charts.

In particular the analytic functions $f$ have
a local lower bound on each relevant fiber.
For any center in range and its fixed $t$, a
point within $e^(-b+C_1+2)$ of $y$ has
$abs(f)>=e^(-C T)$. The same assertion with
an enlarged constant, and the size comparisons
with arbitrarily small additional $o(gamma
Lambda)$ log slack, persist if $t$ changes by
at most $10e^(-V)$ for a sufficiently large
polynomial $V$. These assertions follow by
Cauchy in $t$ and the absolute bound on page
sixteen. All choices of $V$ in this proof can
be increased finitely many times.

#pagebreak()
= Counts on both sides of the precision

Put $R_l=e^(-(1+l kappa)b)$. For a center in
range the chosen scalar has
$
      "more than" 0.95 mu " zeros within " R_(10), \
      "fewer than" 1.05 mu " zeros within " R_(-10),         quad (15)
$
in the same $t$ fiber, counting multiplicities.
We can use strict radii for the first, closed
radii for the second.

Indeed put $d_0'=(1-4kappa)b$ and let $J_(f)(d)$
denote the circular mean of $log abs(f)$ at
radius $e^(-d)$ about $y$. By (13) as modified
on page sixteen and the Poisson upper bound
applied after subtracting $C T$,
$
             J_(f)(d_0')>=-H-2 epsilon Lambda .
$
The ratio of radii is at most
$exp(C_1+2-4kappa b)$ so this loss suffices.
At $d=(1 plus.minus 0.01)b$, (14) gives the
same upper bounds for $J_(f)(d)$ as for $L_(B)(d)$.
Subtract means using Jensen's formula.
Since the root count is nonincreasing with
precision, the outer count divided by $mu$ is
at most
$
                 frac(-log(0.99)+3 epsilon,0.01-10kappa)
                                                  <1.05 .
$
Between $d_0'$ and $(1+10kappa)b$ use this
upper count. The inner count divided by $mu$
is therefore at least
$
     frac(log(1.01)-3 epsilon-1.05 dot 14kappa,
                            0.01-10kappa)>0.95 .
$
These comparisons have fixed slack.

#pagebreak()
= Witness neighborhoods

Take $V=n^C$ sufficiently large. In the graph
of the retained roots use as witnesses the open
bidisks of radii $4e^(-V)$ in $Y$ on the local
sheets about the projected centers of (12).
Use their union. All witnesses have
$
              abs(G_i)>e^(-(1-eta/2)b) quad (i in P) .       quad (16)
$
Use (10) with tenfold $t$ thickness by
increasing $V$ in the same Cauchy estimates.
This covers all witnesses. The common
germ comparison on page ten applies whenever
the retained branches are matched. Values of
$h$ at witnesses differ from their central values
by $o(1)$ after increasing $V$. The same germ
works also at limits of centers. To see this,
take one actual center arbitrarily close and
use the overlap agreement on the smaller open
neighborhood of the limit.

Throughout these neighborhoods, for any chart
in range, the first count of (15) is still above
$0.90 mu$ at radius $R_8$, and the second is
below $1.10 mu$ at $R_(-8)$. Use the same
comparison at a nearby center, allowing an
extra $d_0$ in chart range when constructing
pages fourteen to eighteen. One may increase
all working ranges from $10d_0$ to $12d_0$
there with no change in estimates. To justify
stability we give the local matching explicitly
on the next page. The cutoff map $B_i$ of page
thirteen varies by at most $J$ times the base
movement on these neighborhoods by its formula.

#pagebreak()
= Analytic matching

Around any center in a chart our scalar is
bounded by $exp(C T)$ in a bidisk of radius
$20r'$ with $r'=e^(-C_6 K)$ much larger than
$d_0$. Choose $C_6$ before the net constant
$C_4$. In this fiber $abs(f)>=e^(-C T)$ at a
point within $e^(-b+C_1+2)$ of the center.
By Jensen there are $O(T)$ roots in the disk
of radius $8r'$. Use the construction on pages
seventeen and eighteen of the #am.

In detail take a circle of radius between
$3r'$ and $4r'$ avoiding these roots by
$c r'/T$ with fixed small $c>0$. Factor out
the zeros by Blaschke factors in a disk of
radius between $6r'$ and $7r'$ with zero-free
boundary. Harnack at the known large value
gives lower bound $e^(-C T)$ for the remaining
unit out to $5r'$. Hence except within
$e^(-100 T)$ of a zero we have lower bound
$e^(-n^C)$ out to $4r'$. Increase $V$ so that
a change in $t$ of at most $100 e^(-V)$,
even combined with a uniform error at most
$e^(-V)$ in the function, is negligible relative
to this lower bound. Rouché on the chosen circle
and on the groups of overlapping zero disks
of radius $e^(-100T)$ gives matching of the
roots inside the circle, to within $e^(-50 T)$.
The groups have this diameter and the disks
can be slightly enlarged to avoid tangencies.
This proves in particular the required stability.

#pagebreak()
= The quotient

For two witnesses of equal $t$ require
$
 abs(Delta y)<=R_(-3), quad
   "matching determinations of all retained roots".           quad (17)
$
The second condition means continuation on
the short segment in $y$, always available
even at five times the distance by (16) and
$eta/2>10kappa$. The squares vary by $o(1)$
in relative value. These comparisons agree
on short triangles by a common branch disk.

Even five times the distance cutoff in (17),
with this matching, implies $abs(Delta y)<2R_8$.
Indeed the auxiliary coordinates on page thirteen
are then close to within $J R_(-3)$, since
only signs above the coarse cutoff affect them.
Thus one chart works for both. The two inner
lists on page nineteen intersect, since their
total count exceeds the outer count of one
containing both. This proves the gain and
transitivity. In particular we never have to
identify two arbitrary signs to separate them
again at a threshold.

The quotient is a Riemann surface with local
coordinate $t$. As on page sixteen of the #am
saturations of open sets are open by moving
one witness with fixed $y$, using strict slack
and continuation of the retained roots.
Small bidisks on one sheet project to base disks
in these coordinates, giving second countability.
Two classes over one $t$ have disjoint small
neighborhoods since limits in the witness space
preserve the matching and the strict distance
gain. Thus the surface is Hausdorff.

#pagebreak()
= Compact parts

Each $t$ has at most $exp(C X)$ surface points.
In a chart with witnesses over $t$, choose one
such witness and a corresponding center. The
local matching on page twenty gives $O(T)$
roots containing all the inner lists there.
Two witnesses sharing an inner root are within
$2R_8$ in $y$. The undeleted signs of the
chart agree by its construction, so there are
at most four classes per such root by the two
possible deletions. Use also page thirteen.

Take as $K_0$ on the surface the image of
the closed bidisks of radius $2e^(-V)$ about
all centers *including their limits*, on their
retained sheets. Use radius $e^(-V)$ for $K_1$.
These are compact since all coordinates are
bounded, retained signs continue on the larger
bidisks, and the closed bidisks still lie in the
open witness set. We have $K_1 subset intt K_0$.
Every point of $K_0$ has a section over a disk
of radius $e^(-V)$ with $y$ fixed. Choose a
relatively compact domain $O$, possibly
disconnected, with analytic boundary, containing
$K_1$ and with closure in $intt K_0$, as on page
seventeen of the #am. The empty case gives a
zero function when there are no launches.

All centers here are actual projections or
limits of those projections. No closedness of
the legal sets of (1), or extension of all
actual data to their limit points, was used.
The fixed-size bidisks are useful even when
the set of centers is not a neighborhood.

#pagebreak()
= Projection disks

Here we check the passage to the surface
test of pages nineteen through thirty-one of
the #am. In each chart approximate the scalar
$f$ on the working bidisk by a polynomial of
polynomial degree to error $e^(-V)$, by Taylor
on the larger bidisk. Add a still smaller
term of strictly higher $y$ degree with a
constant nonzero coefficient, budgeting for
it in the error. Use this polynomial only to
choose representatives. All comparisons on
page twenty apply.

The projection disks of pages twenty and
twenty-one there work with these polynomials
and $d_0$ in place of the net spacing there.
We recall the bounds. Cover the required
$t$ disk of radius $12d_0$ by concentric thirds
of disks $D$ of radii $r_D$ between $e^(-2V)$
and $e^(-C_7 K)$, with bounded overlap of doubles
per chart. Each chart uses at most $J$ disks.
On regular disks the polynomial roots split
on $4D$. On $2D$ each relevant branch has
oscillation at most $e^(-C_7 K)$, and differences
of two branches divided by $R_l$, $l=3,4,5$,
have oscillation at most $1/2$ if of modulus
at most one somewhere. Include all neighboring
charts. Terminal disks have $r_D<=e^(-V)/100$.

These are exactly the polynomial costs there,
including grid sizes for the stated tolerance.
We can prescribe $C_7$ arbitrarily large after
the net and coarse cutoff constants. The number
of comparison polynomials per chart is bounded
by $J$ by page thirteen.

#pagebreak()
= Representatives

As on pages twenty-one and twenty-two of that
proof, assign a witness in chart range above $D$
to a block at the center of $D$. Transport an
inner root from page nineteen using its polynomial
match, following a branch on a regular disk or
the matching of page twenty on a terminal disk.
The blocks use edges of length at most $R_5$.
Equivalent witnesses and all choices give the
same block, by page twenty-one here and the
oscillation at scale $R_5$. This assignment is
locally constant by moving the witness at fixed
$y$ with its retained signs and using the strict
inner radius. The same comparison works for
limits of the compact witnesses giving $K_0$.

Choose one branch per used block, constant in
$y$ on terminal disks, to obtain a holomorphic
representative $Y_D=(y_(D)(t),t)$ on $2D$. At
every assigned point
$
                 abs(y_(D)(t)-y)<=R_4                          quad (18)
$
for every witness of its class. Indeed the
polynomial chain has polynomial length with
edges still at most $2R_5$, and the matching
errors are much smaller. For two assignments
on an overlap we have
$
   abs(partial_t y_D-partial_t y_(D'))<=C R_3/min(r_D,r_(D'))                  quad (19)
$
This is the argument on page twenty-three of
the #am applied just to the base positions.
It uses the cross-chart oscillation at $R_3$
on the smaller regular disk, or the small root
groups on page twenty here if a terminal disk
is present. No agreement between the two
scalar functions on the overlap is required.

#pagebreak()
= Coarse cutoffs on representatives

At an assigned point $Y_D$ can be given all
the retained roots by (16) and (18), matched
to any witness on the short segment in $y$.
This prescription is locally holomorphic since
the signs agree under (17). We need no such
prescription on the whole double disk.

Use the enlarged graph vector $(Y_D,B_i)$ of
page thirteen to form the cutoffs on page
twenty-four of the #am. Here the $B_i$ are
evaluated at the assigned representative.
The first two derivatives of this vector
are bounded by $J/r_D,J/r_D^2$ since only
branches with $abs(G_i)>=e^(-K)$ can contribute
to derivatives of the additional coordinates.
The vector differs from that of the witness by
at most $J R_4$ since the cutoffs ignore all
tinier signs.

Use bumps supported on $2D/3$ and within
$4d_0$ of the chart center in this vector,
one on $D/3$ within $2d_0$. Use enlarged cutoffs
$xi_D$ supported on $D$ within $7d_0$, one
on $(5/6)D$ within $5d_0$. The assignments
are available within $10d_0$, so extension of
the cutoffs by zero is smooth on $intt K_0$
by the distance slack and compact witnesses.
At least one original bump is one by the net
and (18). At most $J$ cutoffs contribute by
the local packing on page thirteen.

Normalize the original bumps to weights $p_D$
and put
$
          Y_*=sum_D p_D Y_D, quad
                cal(R)=sum_D xi_D/r_D^2 .
$
Only the base positions are averaged here.

#pagebreak()
= Cost of visiting the charts

Write $g_q$ for the positive Green function
in $O$ with pole $q$. We have
$
   norm(partial_(overline(t)) Y_*)^2+norm(Delta Y_*)
                    <=e^(-b/2)cal(R), quad
          norm(grad Y_*)^2<=J cal(R), \
   integral_O cal(R)<=exp(C X), quad
                        integral_O g_q cal(R)<=J .           quad (20)
$
Indeed the derivative estimates follow exactly
as in (21) of the #am, by (18), (19) and the
cutoff bounds. For area use the disk and fiber
counts. For Green occupation use pages
twenty-five and twenty-six there with the
following detail.

Stop flat Brownian motion in $t$ at each
displacement $e^(-C_8 K)$ of $Y_*$ or on exit,
choosing $C_8$ sufficiently large. During one
interval all witness vectors $(Y,B_i)$ remain
within $d_0$ of the initial one, up to a fixed
factor. Indeed their base displacement is at
most $e^(-C_8 K)+O(R_4)$. A square which reaches
the coarse cutoff anywhere is always above
half its threshold and admits a single local
pair of branches on this ball. The choice
cannot change on the path by (17) and local
sections, so the cutoff change is bounded by
$J$ times this displacement, with constant
chosen before $C_8$. Thus there are at most
$J$ possible contributing disks fixed at the
start of an interval.

#pagebreak()
= Applying the surface argument

Consequently each interval costs $J$ in
conditional expected occupation of $cal(R)$
by the logarithmic disk potentials there.
The squared displacement argument there uses
only $Y_*$, the first line of (20), boundedness
and inverse stopping radius $<=J$. It absorbs
$J e^(-b/2)$, proving the Green bound.

At assigned points use $h$ of (11) at the
representative with the continued signs of
page twenty-five. By (10), (18) this is a
continuous subharmonic evaluation locally.
It differs from the value at any witness by
at most $e^(-3kappa b)$. For the successive
choices on page twenty-seven of the #am the
assignment continues with $xi_D=1$ until the
$t$ movement reaches $r_D/2$ or the boundary.
Indeed $Y_D$ varies by at most $C e^(-C_7 K)$
and (18) controls each witness. Thus as on
page twenty-six here the coarse cutoff vector
moves by less than $d_0$, and one passes to
compact first-row witnesses at a potential
first loss. This proves continuation by local
constancy and the range slack.

Use the resulting bump average $U_*$ of the
representative scores and continuous boundary
data $0<=F<=1$, one at $U_*>=1-3gamma$ and
zero at $U_*<=1-5gamma$. At launches $h$ is
at least $1-0.02gamma$, and everywhere on
$overline(O)$ we have $U_*<=1.5$. Page
twenty-seven there gives
$
                     integral F dif omega_q>=gamma           quad (21)
$
at every launch class, since the loss
$J e^(-3kappa b)$ is negligible.

#pagebreak()
= A test for all the actual roots

For the sign test use all squares
$hat(G)_i=G_(i)(Y_*)$. They are polynomially
bounded, with at most three below $delta$
by page two and (18). The 32-sector words
have polynomial count by sign conditions
in the real coordinates of $Y_*$, including
the convention at zero of the #dp.

Apply pages twenty-eight through thirty-one
of the #am. We spell out the costs. The
holomorphic polynomials composed with $Y_*$
satisfy (25) there by (20) here, with error
$e^(-b/5) cal(R)$. Indeed the mixed derivative
in the Laplacian costs at most
$n^C sqrt(J) e^(-b/4) cal(R)$ and $log J=o(b)$.
Use (26) there above $delta/5$, absorbing
polynomial factors times $J e^(-b/5)$. The
nonnegative majorant $F_0$ for the Laplacian
of squared changes of cutoff directions then
satisfies
$
       integral_O F_0<=exp(C X), quad
                 integral_O g_q F_0<=C n ell^2 .
$
These are exactly (27) there.

For each launch pole the upper Green level
$2V+O(1)$ lies in the section of page twenty-two
by comparison with $log(frac(n^C,abs(t-t(q))))$.
On that section use (18) and fixed witness
$y$ to give variation below $delta/100$ of the
squares. With boundary mean (21) this gives
the hypotheses of the #gl in the version of
the #am. It uses $O(l X)$ levels with
$l=ceil(ell sqrt(n/X))$, and history budget
$O(1+n ell^2/l)$, paying a factor $O(ell)$
in the logarithm for recording.

#pagebreak()
= Attaching actual points

We obtain a continuous function between zero
and one on all square root choices above
$overline(O)$, subharmonic in local evaluations,
invariant below $delta/4$ in squared modulus,
and at most $F$ on the boundary. Its value
is at least $e^(-E)$ at launches matching the
input to within $pi/4$ where $abs(hat(G)_i)>delta$.
Its positive set uses at most $e^E$ lists of
directions at tolerance $pi/8$ there. These
statements include a common choice for launches,
as on page thirty-one of the #am.

Attach an actual point to a surface class in
$overline(O)$ with the same $t$ if
$
                abs(y-y_"witness")<=R_2                       quad (22)
$
for some witness there and its retained signs
match by continuation along the short segment.
Even twice the tolerance gives well-defined
sign matching by (16). The attachment is
unique by (17).

We verify the strict distance gain for (22).
There is a projected center (12) within
$4 e^(-V)$ of the witness in base coordinates
with the same retained branches. One may work
with a center in the original open union.
In the notation of (9), a winning recipe at
this center is also legal at the attached
actual point by the guard. Its retained tail
gives there a value of (9) up to $o(1)$ by
page ten, since $2R_2+4e^(-V)$ is within the
$y$ tolerance in (10). For the $t$ tolerance
we use (10) also with ten times its indicated
thickness, as allowed by the same Cauchy
bounds and adjustment of $V$.

#pagebreak()
= Gaining strict slack

At the attached actual point use (8) with
its *own* omitted signs. Since the displayed
candidate score of page twenty-nine is still
high, (3), (8) show
$
        Q(b)>=Q_("center")(b)-o(1) .
$
The cyclic term of (11) varies by $o(1)$
there. Thus $Q(b)>=-13gamma Lambda$, and
the attached point is near. Its own scores
and the centered ones in (9) now agree up
to $o(1)$ by page ten. In particular the
positive set will satisfy (6).

To gain slack in (22) we need (15) for
this near point. In constructing (13) through
(15) use *all near points* within each chart
range, even when they fail (12). The same
proof applies. The scalarization on page
seventeen uses the four base coordinates
in a fixed chart, with all undeleted retained
signs fixed there. Only centers satisfying
(12) were needed to choose and count the
charts. The near point here is in range of
a common chart with the witness by the
coarse Lipschitz bound and (22).

The inner lists at this point and the witness
must then intersect by (15) and page nineteen,
since even with twice the tolerance in (22)
both are inside the outer list of the witness.
Thus the distance is less than $2R_8$ and
likewise the comparison works with any other
witness of its class. The relation is closed
relative to the actual space times
$overline(O)$ by this slack and the compact
first-row witnesses of page twenty-two.

#pagebreak()
= Boundary and pullback

Interior attachment persists locally, by
fixing a witness $y$ and varying $t$. The
attachment is holomorphic on test disks there
since $t$ is the surface coordinate.

At a boundary attachment $F=0$. Indeed if
$F>0$ then $U_*>1-5gamma$, so the attached
point has $h>1-6gamma$ by pages twenty-seven
and thirty and the comparisons of (10).
It satisfies (12), so its projection gives a
point in $K_1$ equivalent to the attached
witness. This contradicts $K_1 subset O$.

For each attachment we have
$
                  abs(u_i^2-hat(G)_i)<delta/1000
$
by page two, (18) and (22). Apply the pullback
of page thirty-three of the #am. Above cutoff
choose the predicted root nearest in angle,
extending this identification down to squared
modulus $delta/5$. Below $delta/4$ both choices
give the same value. Use zero off interior
attachments. This is continuous by the closed
relation and zero values at boundary attachments.
It is subharmonic along test disks by the
local evaluations at interior attachments
and nonnegativity at other points.

The angular errors are less than $1/100$.
Thus the lower bound holds at the indicated
launches, and the output directions give the
required windows, recording the at most three
small labels separately at polynomial cost.
Taking the maximum for the polynomial list
of phase choices in (11) proves the theorem.
This argument kept each signed determination
needed for the surface distinct through the
whole pullback.

#pagebreak()
= The raw regime

Here is a second version of the theorem. Keep
the data of page two, including continuity
of every actual root $u_i$, but take
$
                     n^(0.96)<=b<=n^C .
$
Retain $P=I$ and require the same cyclic order
bound. Use one raw vector probe with polynomially
many components on the retained graph. Around
each actual point suppose it extends on its
local sheet to a bidisk of radius $e^(-C n^(0.95))$
with norm at most $e^(C n^(0.95))$. Require
the local functions to agree on the same sheet.
This includes the undeleted expression (1)
with fixed polynomial powers of inverse roots
by page two. Use (2) through (4) with this
single recipe always legal and the same weight
requirements, now allowing $C n^(0.95)$ in
place of $C K$ in the Lipschitz bound on page
four. No further hypotheses from page five
are needed.

The conclusion on page six holds unchanged.
Indeed take one scalar component at a time,
imposing (4) on that component and asking
for the lower bound where its own $q(b)>=0$.
All launches are thus covered after taking
the maximum. We may take $b<=C' T$ for
a fixed sufficiently large $C'$. Otherwise
there are no near points even for the full
probe. By the Cauchy estimate its suprema
on the two disks at $b$ and $1.01 b$ then
differ by at most $e^(-b/2)$, contradicting
the central lower bound and (4) at $1.01 b$.

Use $J=e^(C n^(0.95))$ in the remainder
of this version. We still have $log J=o(b)$
and $J<=exp(C X)$.

#pagebreak()
= Verification in the raw regime

Use (9) without Taylor deletion, for this
component alone. The local Lipschitz conclusion
of pages nine and ten follows by exactly the
same three circles and Cauchy argument with
the stated chart bounds. Use (11), (12)
unchanged.

Use boxes of page thirteen at spacing
$e^(-C n^(0.95))$ in $(Y,v_i)$ itself, with no
$chi$ cutoff. Every retained sign persists on
a much larger such chart by page two. The
retained window bound is still $exp(C X)$,
and now the local packing just uses the graph
Lipschitz estimate $J$. In place of pages
fourteen through seventeen use the same scalar
component on every chart. At every near point
in range the estimates (13), (14) follow
directly from (2) through (4) and the near
condition for this component, with $C_1=0$.

Pages eighteen through thirty-one now apply.
In matching, if $b$ is as large as $C'T$,
replace $100 T,50 T$ in the matching exponents
on page twenty by $100(1+C')T,50(1+C')T$.
Use the new $J$ also in all chart sizes, grid
counts and cutoff estimates, replacing $K$ by
$n^(0.95)$ there. Matching signs and the
condition (16) hold by page two. The argument
needs no divergence of $mu$ from page eighteen
onwards. In particular (15) itself excludes
a near point if the required counts are
impossible as integers.

The two theorems overlap in their ranges of
$b$. Each requires its own three upper bounds
in (4), even at an endpoint of the chosen range.

#pagebreak()
= On a Coulomb cone

We describe an application to the
#link("maxwell-euler-probes.typ")[differential probes]
on a fixed cone. Use the hypotheses and chart
(2) of that proof, with $I$ their exterior list.
Assume (19) there throughout the actual space,
for those model roots. Use continuous actual
roots with the approximation and agreement on
page two, with $G_i$ the polynomial squares of the
chart, including the identically zero square at
the cone label. The actual roots need not solve
field equations.

Let $V'$ denote the joint maximum (20) there.
Suppose a continuous plurisubharmonic weight
$psi$ in the base coordinates satisfies (3)
and the model extension and Lipschitz bounds
on page four here. It may be zero. Put
$
            Phi=max(Lambda/3,V')+psi .
$
For each input window we obtain a continuous
test between zero and one, subharmonic on all
test disks, with
$
 "value" >= exp(-C E ell) quad "where" Phi>=Lambda/2
                      " in the input window" , \
 "positive set in at most" exp(C E ell)
                    " output windows, with" Phi>0.49 Lambda .
$
Here $E$ is the bound of page six.

In particular the lower bound applies to
a point with the launch estimate (24) of that
proof in this chart. The choice of frame in
that estimate must work on the range being
tested. We do not use a marker on a separate
unmodeled coordinate.

#pagebreak()
= Selecting a band on the cone

We have $Phi<=C T$ and continuity by the joint
estimate of the differential probes.
The square bounds follow from the four-column
hypothesis as on page three there, and the
cyclic order is that on page five of
#link("maxwell-contact-transfers.typ")[contact transfers].
The field in this paragraph is the exterior
field modulo the cone column as in (1) of
the differential probes.

Take bands $[p,p+gamma Lambda)$ starting at
$p=Lambda/2$ through the upper bound. Use
the relative open set
$
                   Phi<p+1.5 gamma Lambda .                 quad (23)
$
In each of their two scale ranges take a grid
of ratio $exp(gamma/10)$ starting at its lower
endpoint. Denote the lower endpoint of the
whole range by $b_0=n^(0.006)$. Keep only
indices sufficiently far from the two outer
endpoints for both comparisons to stay inside
the whole range. In fact we need no indices
within a factor $1.01$ of either outer endpoint.
For a center in the band select the range
of a maximizer of (20) there. The endpoint
estimates on page eighteen there exclude even
a factor $1.02$ at the bottom and two at the
top. Rounding down keeps an allowed grid index
$b$. The unadjusted log supremum cannot go
down under this rounding, nor can the score
with a nonpositive multiple of the precision.
The scale bonus loses at most $gamma Lambda/10$.

For each index use
$
               H=Lambda log(b/b_0)-p+gamma Lambda/5
$
in (2). Thus $abs(H)<=C T$ and some index
gives $Q(b)>=0$ at the center.

#pagebreak()
= Validity of the three comparisons

For a coarse index take their (5) as recipes,
with the additive weights from (7) there.
These satisfy (1), since the deleted terms
are annihilated, the operators have polynomial
coefficients and only bounded powers of the
other inverse roots are used. Their additive
weights are pluriharmonic at legal points
and extend independently of signs with the
required bounds. For a raw index use the
unweighted field. On the region (23), (4)
holds at all indices whenever the precision
being compared belongs to its own range,
by the definition of $Phi$.

For clarity, in passing between ranges we need
the estimate on the whole of (23), even if
$b$ does not maximize at the current center.
The proof on pages eighteen and nineteen of
the differential probes works in this form.
For the differential score at $d>n^(0.97)$
use the raw log supremum at $d-1$ plus $C ell$
by Cauchy. For the raw log supremum at
$d=0.99b<n^(0.96)$, their (22) bounds it by
the greater of the differential score there
and the raw log supremum at $b$, up to
$o(gamma Lambda)$. Indeed their integration
of the fixed-order operators uses just the
clearance (19) on these disks and Cauchy at
$b$. No maximality is used. The scale bonus
at $b$ is larger than at $d$. All these errors
fit (4), since $1.5+0.2<2$.

At near points of each coarse index, the
conclusions (9) through (11) there now give
exactly the guard, comparison with $C_1=0$
and clearance of page five. This verifies
the two band theorems in (23).

#pagebreak()
= Combining bands

For each band take the maximum over the two
grids on (23), costing only a polynomial list
factor. Write $U_p$ for the result. It is
at least $lambda=e^(-E)$ on the input window
in the band. Its positive set lies above
$0.49 Lambda$ in $Phi$, by (6) and the formula
for $H$ on page thirty-five.
We can increase $E$ to include the polynomial
list factor.

Use the iteration on page twenty-five of the
#dp. Process bands from highest down. After
$k$ bands take the maximum $W$ of the previous
functions for the input and for all output
windows of $U_p$, beginning with zero functions.
These previous functions have input lower
bound $lambda^k$ in all processed bands. Use
$
 cases(
    max(W,lambda^k U_p) & "on (23)",
    W & "elsewhere".)
$
For $p+gamma Lambda<=Phi<p+1.5gamma Lambda$
the previous functions ensure $W>=lambda^k$
whenever $U_p>0$. Thus the pasting is continuous
and subharmonic along test disks, with lower
bound $lambda^(k+1)$ on the input in the
processed bands. The output list has recurrence
$
             L_(k+1)<=e^E+(1+e^E)L_k, quad L_0=0 .
$
All positive values still require $Phi>0.49
Lambda$. The $O(ell)$ bands prove the assertion
on page thirty-four, with $E ell=o(n)$.

The common shift here has a fixed small range
on the scale $Lambda$. Extending it to an
arbitrary harmonic reserve on another space
would require a further argument.
