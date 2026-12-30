#set document(title: "Opposite pairs and nonreflected circles on a parabola")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let grid = link("maxwell-symmetric-grid.typ")[grid estimate]
#let er = link("maxwell-endpoint-resonance.typ")[endpoint calculation]
#let rs = link("maxwell-reflected-strip.typ")[reflected strip estimate]
#let pc = link("maxwell-plane-chart.typ")[in-plane estimate]
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let dh = link("maxwell-distance-hull.typ")[distance hull argument]
#let av = math.op("Avg")

= Opposite unit pairs

Take $n=2m$ sites
$
              (plus.minus a_i,a_i^2,0),
                  quad 0<a_1<...<a_m<=1
$
on the parabola. Give them real strengths $q_i,-q_i$ in
the displayed order. Write $(X,Y,Z)$ for position.
We count isolated off-site zeros of the Coulomb field,
using the positive physical distances.

*Theorem 1.* Fix $A>=1$ and assume
$
     a_1>=n^(-A), quad a_(i+1)-a_i>=n^(-A),
                   quad q_i in {-1,1} .
$
The number of isolated equilibria is at most
$
                              n^(C_A).                        quad (1)
$
At $X Z!=0$ the points are isolated on the complex
lifts and we count their local multiplicities. No
upper bound on the gaps is required. There can be
order $n^3$ exact four-site circles, including circles
with four different absolute parameters. An example
is the grid $a_i=i/m$.

There can also be curves of equilibria at $X=0$.
We count only isolated points there, using the
quadratic estimate in the #dh. Use the #pc at
$Z=0$. The new issue is therefore $X Z!=0$.

This paper proof takes the inner estimate and the
two comparisons from the #rs. We remove the angular
hypothesis for (1) by a change in the outer test and
by keeping a subtraction throughout *both* comparisons.
For more general paired magnitudes the same argument
gives a deterministic condition on the nonreflected
quartets, with a tail estimate on page twelve.

#pagebreak()
= A test for arbitrary magnitudes

Write $t_l$ for the signed parameters, $c_l^0$ for
their initial charges, and $p_l=(t_l,t_l^2)$. Assume
the same position hypotheses as on page one and
$n^(-A)<=abs(q_i)<=1$. In a quartet $I$ of labels
call the quartet reflected if it consists of two
whole pairs. Fix any reference $j in I$ for each
nonreflected quartet and put
$
   Q_I (T)=product_(l in I)(T-t_l), quad
      C_i=frac(Q'_I (t_j),Q'_I (t_i)), \
   Delta_I=Q'_I (t_j) sum_(l in I) t_l .
$
Use $C_j=1,w_j^0=1$ and the 27 choices
$
     (w_i^0)^3=frac(c_i^0,c_j^0 C_i)
                  quad (i in I, i!=j).
$
For $U>=log(n+2)$ test each *nonreflected* quartet
with $abs(Delta_I)<=exp(-U)$. Require
$
      abs(sum_(i in I) C_i (w_i^0)^2)>=exp(-U)                quad (2)
$
for all the choices.

*Theorem 2.* Under (2) the same count as on page one
is at most
$
                           (1+U) n^(C_A).                    quad (3)
$
No test involves a reflected quartet. The constant
depends on $A$, not on $U$.

In a quartet with sufficiently small parameter sum,
one complete pair forces another by the gaps.
Consequently (2) in such quartets involves four
distinct absolute parameters. For real unit charges
the calculation on page four of the #er gives (2)
with $U=C'_A log(n+2)$ large enough. Indeed after
ordering the four parameters the sum of the extremes
has modulus at least $n^(-A)$ if no pair is present.
The reference choice changes the signed cube-root
formula only by a polynomial factor. Thus (3)
implies (1).

#pagebreak()
= The inner input

Take the monic complex chart
$
  Q(T)=T^4+(1-2Y)T^2-2X T+V, quad Q_l=Q(t_l), \
  r_l^2=Q_l!=0, quad
            sum_l frac(c_l (1,p_l),r_l^3)=0.                quad (4)
$
Here $V=X^2+Y^2+Z^2$ gives independent coordinates
$X,Y,V$ off the plane, preserving local multiplicity
and costing at most two for height. Use
$
     S=max(1,abs(X),abs(Y),abs(V)), quad
     u=min_l abs(Q_l)/S, quad x=abs(X)/S .
$
Our $u,x$ are respectively $d,u$ in the #rs.
Write $P=n^(O_A (1))$ for a bound which can
increase during the proof. Work for large $n$.
Assume $1/(16n^2)<=abs(c_l/c_l^0)<=16n^2$.

With paired strengths $b_i,-b_i$, use only lifts
with $X!=0$. Define agreement by
$
             abs(r_(i,+)/r_(i,-)-1)<1/2
                               quad "for every pair" .
$
We recall pages five to eleven of the #rs. There
are $tau=n^(-F)$, $eta=n^(-G)/16$, with $F$ and
then $G$ sufficiently large depending on $A$,
such that the following statements hold.

+ All physical lifts have $u>2tau$. At $x<=2eta$
  and $u>=tau/2$ agreement is locally constant.
  It holds on the physical lifts there.
+ On agreeing lifts of (4) at $x<=2eta$ one has
  no $tau/2<=u<=2tau$.
+ For $1/(2n)<=abs(b_i/q_i)<=2n$ replace every
  $b_i$ by $b_i z_i$, with independent uniform
  area points $z_i$ of $abs(z_i-1)<=1/8$. The
  expected count with multiplicity on agreeing lifts
  at $x<=2eta$, $u>=tau$ is at most $2^m P$.

#pagebreak()
= Which hypotheses enter this input?

These statements of the #rs use only the pair
structure, the gaps and strength margins. To make
the dependency clear, here is how the input is
obtained. At small $x$ and $u>=tau/2$ the radicals
in each pair have ratio close to one of the two
signs. For agreement divide the even rows by $X$.
Their coefficients use
$
        K_i=frac(b_i,X)(r_(i,+)^(-3)-r_(i,-)^(-3)) .
$
At $X=0$ these extend to
$6a_i b_i/r_i^5$ with $r_i=r_(i,plus.minus)$ on
the agreeing branch. Quadratic interpolation in
$a_i^2$ leaves at most two small levels. The columns
$(1,a_i^2)$ then give the exclusion on the collar
by the lower bound on the largest $abs(K_i)$.

In projective coordinates $[h:X:Y:V]$, set $X=rho L$
with $L$ one of $h,Y,V$ and $abs(rho)<=n^(-G)$.
On the selected part the two divided equations
give a proper finite family over $rho$. At zero
the degree is at most $2^(m-3)(5(m-1))^2$ by the
$m-3$ quadratic relations on the remaining squares
and the two rows of degree $5(m-1)$. The third row
on this family is tested by Jensen on its finite
product. The needed expected negative logarithm
at zero is bounded on pages nine and ten there by
linear conditions on the independently varied $b_i$,
including the estimate at the line $h=0$.
Page eleven there gives the asserted monic count.
The angular test in that note only enters later,
for the outer region. We replace that step below.

We may take $G$ sufficiently large compared with
the fixed polynomial estimates of the next page.

#pagebreak()
= The outer function

At sufficiently small $u$ we have the unique quartet
of (5) of the #grid. In particular
$
      S<=P, quad Q=Q_I+O(P u), quad
                 abs(sum_(l in I) t_l)<=P u .
$
At reflected quartets this gives $abs(X)<=P u$.
At any other such quartet, $abs(X)>=1/P$. Indeed
the quartet contains no whole pair. At the negative
of any one of its parameters $Q_I$ has modulus
at least $1/P$ by the gaps. Comparing to zero
at the given parameter implies the lower bound on
the linear coefficient, since the cubic coefficient
is $O(P u)$. The same lower bound holds at the
corresponding center on page four of the #grid.
Choose $eta$ so these nonreflected quartets at small
$u$ require $x>2eta$.

Use the cycle of all labels in increasing order with
$1-2/n<=beta<=1-1/n$. Put
$
    R=(product_l abs(Q_l))^(1/n), quad
    Y_*=product_(i arrow.r l) frac(1+beta r_i/r_l,2), \
    T_1=(log abs(Y_*)+K log n+4 log(abs(X)/R))_+ .            quad (5)
$
We take value zero at logarithmic zeros. With $K$
large, $T_1$ dominates
$
                      T_2=(log abs(Y_*)+4)_+
$
on $x>=eta/2$, since $R<=C S$. On all physical
lifts $T_2>=2$ by the cycle lower bound.

For sufficiently small $u$ we have
$R/S>=u^(4/n)/P$ by the exterior lower bounds.
Also $abs(Y_*)<=P u^(-2)$ since only the at most
four entering edges cost a power $u^(-1/2)$ each.
On the remaining labels integrate the crossing bound
as on page six of the #grid. Thus (5) gives zero
at all reflected quartets for $u<=2tau_0$, taking
$tau_0=n^(-F_0)$ small enough after $K$, with
$tau_0<tau/4$.

#pagebreak()
= Listed contacts and the fixed subtraction

Use pages three through eight of the #grid with its
cutoff $tau_0$ in place of $tau$. List the nonreflected
quartets reached at this cutoff, including all with
defect sufficiently small to occur at $u<=2tau_0$.
We can use one list throughout the strength ranges
of page three. In (5) the term after $log abs(Y_*)$
obeys the test bounds with $E=O_A (log n)$.
In fact at $u>=tau_0/2$ use $R/S>=u$.
On a listed disk with parameter $t=r_j$,
$
           4 log(abs(X)/R)=frac(32,n) log(1/abs(t))
                                               +O_A (log n)
$
on inner lifts. Here $abs(X)$ is between $1/P$ and
$P$ and exactly four moduli $abs(Q_l)$ are between
$abs(t)^2/P$ and $P abs(t)^2$.

As in that comparison choose $beta$ for the exterior
and initial internal factors. Disable the exterior
tuples with too small a product, setting $T_1$ to
zero there for $u<tau_0$. This changes nothing on
the cutoff collar. Write $J$ for the fixed sum over
enabled disks
$
              J=sum (v_I+32/n) log(1/abs(Delta_I))
$
where $v_I$ counts cycle edges entering $I$.
Use this expression only after all listed defects
are nonzero.

For those data, the sum $S_1$ of $T_1$ over isolated
lifts satisfies
$
                          S_1-J<=P .                         quad (6)
$
This holds at *every* input within
$1/(4n)<=abs(c_l/c_l^0)<=4n$. Use the independent
sign comparison on page seven of the #grid centered
near the input, allowing all labels free. The larger
range on page three allows those annuli. This upper
estimate does not require (2). At a bad input take
nearby good inputs and use conservation of number.

#pagebreak()
= Isolation

We first verify isolation at the given array,
including when a listed defect vanishes. In the open
problem $X!=0$ form the following test with paired
strengths. For now take $T_1$ before disabling any
exterior tuples. On agreeing lifts with $x<=eta$,
$u>=tau$, put
$
                    T=max(T_1,T_2) .
$
Elsewhere use $T=T_1$. There is no boundary from
agreement in this region and no agreeing lift on
the $tau$ collar. The interface at $x=eta$ causes
no problem by page five. This gives a continuous
test subharmonic along the branches. On physical
lifts with $X!=0$ it is at least two.

No sequence on a curve of (4) at the given input
can approach a nonreflected contact with $u->0$.
Indeed the scalar disk equation in (6) of the #grid
cannot vanish identically, by its constant term or
by (2) at zero defect. This excludes such a sequence
by the finite disk descriptions. At reflected contacts
the test is zero near $u=0$.

On any curve in the open problem the test is bounded
above and extends subharmonically on the compact
normalization, including over the missing points at
$X=0$. A ratio $Q_i/Q_l$ must vary by interpolation
at five nodes, since the ratios determine the monic
quartic. Its zero or pole forces $u->0$. Thus
constancy of the extended function contradicts
positivity at any target point. This gives complex
isolation at $X Z!=0$.

The same proof works under any paired inputs in
range once all listed defects are nonzero. We can
then disable the exterior tuples of page six without
affecting the conclusion, since this leaves the
interface unchanged and every listed interior has
$x>2eta$. For the rest of the comparison use this
disabled version of $T_1$ in both tests.

#pagebreak()
= Perturbing within pairs

Perturb the positive parameters arbitrarily little,
keeping their negatives, so that every nonreflected
quartet has nonzero sum. No such sum is an identity
on this parameter space. Keep the position margins
with a factor two of slack and choose the constants
on pages three to six for these relaxed margins.
Fix these perturbed parameters for the comparison.
The list, $beta$ and $J$ refer to these data. The
tests (2) continue to hold with $2U$ at sufficiently
nearby initial paired inputs for the fixed array.
Indeed a defect at most $e^(-2U)$ must have been at
most $e^(-U)$ before perturbing, and the finitely
many tested values are continuous as unordered lists.

For generic complex paired strengths $b$ write $S_T$
for the sum of $T$ over the isolated lifts with $X!=0$
with multiplicities. Use the generic set of page
seventeen of the #rs, invariant under all pair signs.
There the isolated lifts form a locally full list of
holomorphic branches of the reduction with fixed
multiplicities. This follows by taking the open
quasi-finite locus over the paired input space,
shrinking the base for finiteness, and using generic
freeness and étaleness of the reduction. It does
not require the absence of persistent multiple
roots or of other components.

Use the corrected function
$
                         W=(S_T-J)_+ .
$
It is continuous and separately subharmonic on this
set. For fixed perturbed parameters it is bounded
above throughout the good inputs in range by some
finite constant. Indeed (5) is zero near reflected
contacts and $u$ has a positive lower bound on the
listed interiors because each defect is nonzero.
The degree bound of the #grid applies to all isolated
lifts. This boundedness need not be uniform in
the perturbations.

#pagebreak()
= Averaging over paired inputs

By (6), for the generic inputs in its range we have
$
        W<=P+sum_"inner" T_2 ,                              quad (7)
$
where the sum uses agreeing lifts with $X!=0$,
$x<=eta$, $u>=tau$. In fact at each isolated point
$T<=T_1+bold(1)_"inner" T_2$, and the sum of $T_1$
that occurs is at most $S_1$. Isolation at a point
of the open problem is the same as isolation in
the full problem there.

Extend $W$ by zero on the excluded inputs for
integration. Use the smoothing from pages seventeen
and eighteen of the #rs,
$
      W_* (b)=bold(E)_z W((b_i z_i)_i)
$
with the random variables of page three. For
$1/(2n)<=abs(b_i/q_i)<=2n$ the averaging disks are
in the range of (6). At all those centers
$
                  av_sigma W_* (sigma b)<=P                 quad (8)
$
using the $m$ independent pair signs. To see this
couple all signs using the same $z$. At almost every
such sample the inputs are generic simultaneously.
The lifts correspond under simultaneous changes of
both radical signs and the strength sign in a pair.
The inner condition and multiplicities are preserved.

On each inner lift,
$
                   av_sigma T_2<=2^(-m) P .
$
Indeed $T_2<=C abs(Y_*)^2$. Keep just the edges
between successive positive parameters, bounding
the other factors by their maxima over signs.
The retained edge signs are independent. Each
squared factor averages to
$(1+beta^2 abs(Q_l/Q_h))/4$ on the edge $l arrow.r h$.
The total ratio loss is polynomial by the crossing
bound and $u>=tau$. These $m-1$ halvings and the
expected count on page three prove (8) from (7).

#pagebreak()
= Removing the pair signs

The function $W_*$ is continuous and separately
subharmonic on a neighborhood of the comparison
annuli. For continuity integrate the bounded
function $W$ against the normalized indicators of
the moving disks. For each one-variable submean
inequality, almost every translated center is
generic, so the corresponding slice has only
finitely many exceptions. Bounded subharmonic
functions extend across them and the assigned
values there do not affect circle means. Integrating
the resulting inequality proves the assertion.
Successive disk submeans also give $W<=W_*$
at generic inputs.

Take generic $b^0$ sufficiently near $q$. Use the
#ann on relative annuli $1/n<=abs(b_i/b_i^0)<=n$.
By (8) all the pair sign means can be removed at
cost at most $e^4$. Consequently
$
                            W(b^0)<=P .                      quad (9)
$
All constants here are uniform in the perturbation
and in the permitted choices of $beta$.

== Why the subtraction stays

An outer sum restricted to $u>tau_0$ is insufficient
for this reasoning. Extending the test to the listed
interiors is how it stays subharmonic there, and
these interiors can have a very large sum of their
own. The upper bound (6) and the lower comparison
below use *the same* $J$. The cycle, the exterior
choice of signs to enable and the initial disk count
are unchanged between comparisons. In particular
we keep the independent-strength definition with
27 disks per exterior tuple and quartet even when
applying (9) on a paired family.

The function used in (8) is the positive part of
a corrected sum. We do not apply this operation
to individual lifts.

#pagebreak()
= Recovering the sum at the initial strengths

At $b^0$ choose the bias from page six to meet
also the internal bound of page five of the #grid
at these initial strengths. In fact one may use
the unperturbed strengths in this bias condition
and then take $b^0$ close enough. The proof of
(9) is uniform in these choices. The enabled inner
contribution to $S_T$ at $b^0$ is at least
$
                         J-(1+U)P .                         quad (10)
$
This follows from pages seven and eight there.
We specify the two details for this application.

+ The lower calculation on a given disk is needed
  only if $log(1/abs(Delta_I))>P_2 (1+U)$ for
  $P_2$ a sufficiently large polynomial bound.
  Otherwise that subtraction is paid in the error.
  In the former case (2) applies with $2U$, as
  on page eight here. The two roots given by
  Rouché are in the listed interior and have
  $X!=0$ by page five. The disks describe actual
  lifts of the paired input since the scalar
  elimination is valid at all strengths, without
  varying any of them.
+ Those roots are isolated by the nonzero constant
  term in their scalar equations, with the three
  other ratios uniquely solved. Their contributions
  are present in $S_T$ with multiplicity. Thus the
  lower comparison is valid even if the original
  family before restriction to $X!=0$ had other
  components. The number of enabled disks is
  polynomial by the #grid with $E=O_A (log n)$.

Take any finite sample of the original physical lifts
with $X Z!=0$. Their local multiplicities persist
by page seven and conservation of number. Nearby
lifts have $u>tau$ and contribute at least one each
to $S_T$ by the physical lower bound and continuity,
uniformly in $beta$. They are disjoint from (10).
Using (9) now proves the desired bound.

#pagebreak()
= Consequences and small sizes

It remains to justify the isolation assertion for
bounded $n$ where some size restrictions in the
proof were imposed. At $n>=6$ use the test
$
                        abs(X)/R
$
on a curve of (4) with $X!=0$. No nonreflected
contact is approached, by (2) and the scalar
equation. At a reflected contact the test tends to
zero by the bounds of page five since $1-4/n>0$.
It is bounded elsewhere and subharmonic on the
curve by the log moduli. As on page seven this is
impossible. For $n=4$ the four inverse-cube
coefficients in (4) are proportional to the unique
circuit, which has opposite values on paired sites.
At positive radicals each pair must have equal
distances, giving $X=0$. Two distinct labels cannot
satisfy the moment equations at all. Thus the crude
degree bound suffices at small sizes. This completes
the proof of (3).

== A tail in paired magnitudes

Fix $D=10 A+10$ and choose any set of pairs meeting
every nonreflected quartet with $abs(Delta_I)<=n^(-D)$.
Hold all other strengths fixed. Multiply each chosen
pair independently by a real uniform number in
$[3/4,5/4]$, preserving the opposite relation.
For $T>=1$ the probability of more than
$(1+T)n^(C_A)$ isolated equilibria is at most $e^(-T)$.

Indeed use $U=T+C'_A log(n+2)$ with $C'_A>D$ large.
A common strength scaling and a fixed increase in
$A$ absorb the changes to the margins. Only quartets with four different absolute parameters
are tested. Up to a factor with polynomial bounds in
both directions the left side in (2) is the modulus
of a sum of cube roots of $C_i (c_i^0)^2$ at the
varied strengths. For fixed phases and the other
variables, one chosen multiplier $z$ enters as a
coefficient of modulus at least $1/P$ times $z^(2/3)$.
The excluded length is at most $P e^(-U)$.
Sum over the quartets and phases. This estimate
does not remove (2) at prescribed arbitrary magnitudes.
