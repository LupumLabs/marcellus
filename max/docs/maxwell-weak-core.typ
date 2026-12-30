#set document(title: "Coulomb counts with a small family of large charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.74em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let ann = link("maxwell-annulus.typ")[the annulus note]
#let diffuse = link("maxwell-diffuse.typ")[the averaged criterion]
#let dist = link("../proofs/Max/Hypotheses/PolyMax/Annulus/Distance.lean")[the marked distance bound]
#let pos = link("../proofs/Max/Hypotheses/PolyMax/Annulus/Physical.lean")[the simple lift]
#let split = link("../proofs/Max/Hypotheses/PolyMax/Challenge/Bound.lean")[regularization]
#let dom = link("../proofs/Max/Hypotheses/PolyMax/Annulus/Dominant.lean")[the one-source comparison]
#let re = math.op("Re")

= A small family of large charges

Let $n>=4$, $H>=n$, $p_i in RR^3$ with $norm(p_i)<=1$, and
take arbitrary nonzero signed strengths $q_i$. We count isolated
zeros off the sites of
$
              F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3).
$
Choose a strongest label $o$, so $Q=abs(q_o)=max_i abs(q_i)$.
Write
$
 P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1).
$
Assume every list of four distinct columns containing $P_o$ has
least singular value at least $1/H$. Thus the sites are distinct.
We allow affine dependence, including coplanarity.

For $s>=4$ set
$
 D_s=2 sum_(j=0)^3 binom(3,j)3^j binom(s,j) 2^(s-j)
     <= 64 s^3 2^s .
$

*Theorem.* Let $T$ be any set of $m$ labels containing $o$. Put
$D=D_(m+5)$. If
$
          abs(q_i) <= Q H^(-1000D) quad (i in.not T), quad (1)
$
the number of isolated equilibria is at most
$
             frac(2D_n,2^(n-m)) <= 128 n^3 2^m . quad (2)
$
No lower bound on strength is required on either side of the cut.
In particular this is subexponential for $m=o(n)$, and polynomial
for $m=O(log n)$. The price is the size of the gap in (1).
The sites may cluster, with the corresponding loss in $H$.

#pagebreak()
= The small perturbation problem

Divide the strengths by $q_o$, retaining the notation $q$.
Thus $q_o=1$. Put $eta=H^(-1000D)$. We first bound any finite
set of regular zeros for affinely spanning sites with the relaxed
bounds $norm(p_i)<=2$ and marked singular value at least $1/(2H)$.
These relaxations will allow a perturbation at the end.

For complex coefficients $a_i$, consider all complex lifts
$
 g_i=(x-p_i) dot (x-p_i), quad r_i^2=g_i, quad r_i!=0,
 quad sum_i a_i frac(x-p_i,r_i^3)=0 . quad (3)
$
Here $x in CC^3$ and the dot product is bilinear. We will vary
the weak coefficients independently in $abs(a_i)<2 eta$,
keeping $abs(a_k-q_k)<eta$ on $T$. The point is to bound the
change of each ratio $g_j/g_o$ along any continuous family
of solutions, even when some of the $r_i$ are tiny.

*Plan.* At each lift, retain $T$, the label $j$, and at most
four more labels. Modify their strengths by $O(n eta)$ so
that the lift still solves the smaller system. Its generic
degree is at most $D$. Use this degree to confine $g_j/g_o$
to a union of disks of small total diameter, uniform in the
choice of the retained labels. The connected component of
that union containing a starting ratio traps it throughout
any continuation.

There is no root separation assumption. In particular the
unperturbed smaller system, with zeros appended to the core
strengths, may be singular. We first obtain a monic polynomial
identity valid at that specialization and all nearby solutions.

#pagebreak()
= Compression by three force vectors

Fix one lift and a test label $j$. Form the complex columns
$
                  u_i=(x-p_i)/r_i^3 .
$
They span $CC^3$, since rescaling and subtracting the columns
$x-p_i$ recovers the site differences. Choose a triple $B$
maximizing the modulus of its determinant. Cramer's rule gives
$
 u_i=sum_(k in B) c_(i k) u_k, quad abs(c_(i k))<=1 .
$
The three corresponding sites cannot be collinear. For each
such triple fix a fourth label extending them to an affinely
independent tetrahedron, possible by the full affine span.

Retain the union $L$ of these four labels with $T$ and $j$.
It has $4<=s=abs(L)<=m+5$. Set
$
  b_k=a_k + sum_(i in.not L) c_(i k) a_i quad (k in B),
  quad b_k=a_k quad (k in L without B).
$
Then $sum_(k in L) b_k u_k=0$, so the same position and the
retained radii solve the smaller system. If $b^0$ equals $q$ on
$T$ and zero elsewhere in $L$, we have
$
             norm(b-b^0)_infinity <= (2n+1) eta <= H^2 eta =: rho .
             quad (4)
$
Even if $o in B$, its strength changes by at most this amount.
The determinant chosen at the lift can be arbitrarily small.
Only ratios of determinants enter the estimate.

For this $j$ there are at most $binom(n,3)$ possible retained
sets. Nothing requires the same maximizing triple at different
points, or even continuity of the corrections in (4).

#pagebreak()
= Projection for a retained set

For any one of the retained sets, work over the polydisk
$
       abs(b_o-1)<1/2, quad abs(b_i)<3 quad (i in L without {o}).
$
At every solution of (3) on $L$ in this polydisk,
$
                 abs(g_j/g_o)<=R:=H^600 . quad (5)
$
Indeed apply #dist with parameter $H^3$. Lists of at most
four retained columns containing the anchor inherit the
lower singular value bound by extending them to four columns.
The required coefficient estimate in maximum norms costs at
most $2 sqrt(5)H <= H^3$, since the output is in dimension five.
The strength ratio to the anchor is at most six and zero
coefficients are allowed. The estimate is for the squared
distance moduli, exactly as in (5).

For generic coefficients the smaller system has a constant
number $d<=D_s<=D$ of simple solutions, on a nonempty Zariski
open set, by the generic trace argument on page three of #ann.
It uses only affine span. Recall that with a new scalar
$x dot x$ and inverse radii as the other block, the mixed
degree bound is the coefficient of $X^4 Y^s$ in
$
               2X (X+2Y)^s (X+3Y)^3 .
$
The same argument applies to the full array.

On the generic part of the polydisk put
$
                P_(b)(t)=product_"solutions" (t-g_j/g_o).
$
The coefficients are single-valued holomorphic functions by
local continuation of all the solutions. They are bounded by
(5), so extend holomorphically across the proper algebraic
exceptional set by the removable singularities theorem. The
polynomial remains monic. We next check its incidence identity
even at exceptional coefficients.

#pagebreak()
= Specialization at a singular lift

At any solution on $L$ write $l_i=b_i/r_i^3$. Then
$sum_i l_i (x-p_i)=0$. Extend $p_o$ to an affine basis among the
retained sites. Let $lambda_(i)(y)$ be the affine barycentric
coordinates of $y$ in this tetrahedron, extended by
zeros at other labels. In particular $sum_i lambda_(i)(y)=1$ and
$sum_i lambda_(i)(y)p_i=y$.

Near $x$, continue the nonzero square roots as holomorphic
functions of the position $y$. The weights
$
       l_(i)(y)=l_i+(sum_k l_k)(lambda_(i)(y)-lambda_(i)(x))
$
give a solution at $y$, with coefficients $b_(i)(y)=r_(i)(y)^3 l_(i)(y)$.
We may also vary $l(y)$ toward $lambda(y)$ along a line, retaining
the force equation.

At a fixed $y$ and weights $l'$, the derivative of the force
with the resulting coefficients *held constant* is
$
  sum_i l'_i ( I-3 frac((y-p_i)(y-p_i)^T,g_(i)(y)) ) .
$
At $l'=lambda(y)$ this rational matrix is nonsingular for
generic $y$. Indeed at the midpoint of an edge issuing from $p_o$
the only contributing weights are $1/2,1/2$, giving the matrix
$I-3e e^T$ for the real unit edge direction $e$. No other site
is the midpoint, since the marked four-column hypothesis with
$P_infinity$ excludes collinear triples through $p_o$.

Thus for arbitrarily close $y$ a further arbitrarily small
change along the indicated line makes the derivative invertible,
by polynomial dependence of its determinant. Such a lift is
simple since the radius equations have invertible diagonal
radius derivative. It persists to generic coefficients by the
implicit function theorem. This proves $d>=1$ whenever a lift
exists in the polydisk, and $P_(b)(g_j/g_o)=0$ at every such lift
by continuity, including at $b^0$ if there is one.

#pagebreak()
= Small total diameter

For $abs(t)<=R$, estimate (5) gives $abs(P_(b)(t))<=(2R)^d$
on the whole polydisk by continuity. The disk of radius $1/4$
about $b^0$ in any complex direction of maximum norm one stays
inside. Thus Cauchy's estimate on each such line gives, under
(4),
$
        abs(P_(b)(t)-P_(b^0)(t)) <= 8 rho (2R)^d .
$
Consequently each ratio $t=g_j/g_o$ produced by this retained
set satisfies
$
       abs(P_(b^0)(t)) <= lambda^d, quad
       lambda=2R (8 rho)^(1/d) <= 2 H^(-396).
$
Indeed $8rho<=H^(4-1000D)$, $d<=D$ and $R=H^600$.

*Disk estimate.* For a monic degree $d$ polynomial the displayed
sublevel is covered by finitely many closed disks of total radii
at most $3 exp(1) lambda$. To see this, order the distances from
any point of the sublevel to the $d$ roots with multiplicities.
Some $k$th distance is at most $exp(1) lambda k/d$, since
$d! >= (d/exp(1))^d$. Take that closed disk about the point.
Select disjoint disks greedily in decreasing order of radius.
There are only $d$ radii, and each selected disk uses at least
one root, so the procedure terminates. Tripling the selected
radii covers the sublevel. Their sum before tripling is at most
$exp(1) lambda$ by the root count inside each disk.

Taking the union over at most $n^3$ choices of the retained
set, the sum of the diameters is less than $H^(-380)$. Each
connected component has at most this diameter by chaining
intersecting disks. This works separately for every $j$ and
simultaneously for all full lifts under consideration.

#pagebreak()
= Transport of signs

Take $N$ regular physical roots. Choose generic complex
coefficients $a^0$ sufficiently close to $q$ that all $N$
positive lifts persist distinctly by #pos. Keep the prescribed
strict coefficient bounds on and off $T$. Use a generic
Zariski open set for the full system invariant under the
independent changes of signs, by intersecting its finitely
many translates.

For each of the $2^(n-m)$ changes $sigma$ of signs outside $T$,
join $a^0$ to $sigma a^0$ in this open set inside the coefficient
polydisk. Indeed the complex line through the endpoints has
only finitely many excluded points, and its intersection with
the polydisk is convex and open. For equal endpoints take
the constant path. The full simple solutions continue along
the path, since the generic count is constant and the local
branches already exhaust every fiber. Distinct solutions
stay distinct. At the end change the same radius signs by
$sigma$, returning to a solution at $a^0$.

We check how much of $sigma$ can be recovered from this final
lift. In the relaxed geometry, $norm(p_i-p_k)>=1/(10H)$ for
distinct labels, by testing $P_i-P_k$ in a list containing $P_o$
and using $norm(P_i-P_k)<=sqrt(17) norm(p_i-p_k)$.
At any real starting root all but at most one label satisfy
$norm(x-p_j)>=1/(20H)$. Then
$
 norm(x-p_o)<=norm(x-p_j)+4,
 quad g_j/g_o >= (1+80H)^(-2)>H^(-12).
$
Take the initial perturbation so small that at every starting
root *all* the radius ratios have positive real parts and their
squared ratios differ by less than
$H^(-380)$ from the original values. Along every path, those
squares vary by less than another $H^(-380)$ by the disk estimate.
Thus except for at most one label per starting root, the radius
ratios stay in the right half-plane.

#pagebreak()
= Counting and scope

At the final lift, for each $j$ with $abs(g_j/g_o)>=H^(-12)/2$,
the sign of $re(r_j/r_o)$ recovers $sigma_j$. Indeed the final
squared ratio differs by less than $2H^(-380)$ from its original
positive value. So that value was at least $H^(-12)/3$. The
squared ratio stayed in the right half-plane throughout the
path. Its square root retained positive real part up to the
final sign change and the sign at $o$ never changed. The labels below the test
threshold lie among the at most one omitted at the starting
root. This last test depends only on the final lift.

Thus each solution at $a^0$ occurs for at most two patterns,
and for each pattern at most once. Hence
$
                      N 2^(n-m) <= 2D_n,
$
as required. For the original sites, #split moves one site
arbitrarily little preserving the isolated count as regular
roots with the same charges. A further small site perturbation
gives full affine span preserving those regular roots by the
implicit function theorem. Both perturbations may respect the
relaxed bounds. This proves (2).

*Scope.* Unlike #diffuse there is no hypothesis on the
limiting distribution of sites. The size condition (1) can
be very restrictive, even when the retained charges have
comparable size. The proof supplies no general subexponential
estimate at intermediate gaps.

*Status.* The marked comparison, the simple physical lift and
the isolated-to-regular step are Lean results linked above.
The transport argument here is on paper. A different
#link("maxwell-core-signs.typ")[Lean argument]
uses a larger gap and gives a linear bound shared by the core signings.
For $m=1$, #dom
gives the exact signed count $n-1$ under a much smaller power
gap. For example use its parameter $40H$ with the displayed
separation estimate.

#pagebreak()
= Replacing the degree by a weighted count

We can often reduce both the required gap and the final count.
Continue to normalize $q_o=1$. Choose a subset $U subset.eq T$
containing $o$. Write
$
 u=abs(U), quad B=max_(i in U) log(1/abs(q_i)), quad
 J=u^(2/3) log H + B.
$
Require the four-column margin $1/H$ for each list containing
*any* label of $U$. In particular this holds under the full
four-column condition. No lower bound on the magnitudes in
$T without U$ enters the estimate.

*Weighted theorem.* For an absolute constant $C$ put
$
                   E=2^(m-u) exp(C J).
$
If $abs(q_i)<=exp(-E)$ outside $T$, the isolated count is at
most $E$.

Thus with $H=n^A$ for fixed $A$, if $m-u=o(n)$ and $B=o(n)$,
we obtain a subexponential bound under this gap. For example,
take $U=T$ of size proportional to $n$ with polynomial strength
ratios. The sufficient logarithmic gap is now
$exp(O_(A)(n^(2/3) log n))$, compared with an exponential in $n$
in (1). One can also place intermediate scales in $T without U$,
paying a factor of two for each label there.

*Idea.* All positive lifts have large value of the same
holomorphic function of the radii in $U$. Only a small fraction
of the entire complex fiber can have large value. We isolate
these solutions by a single contour valid simultaneously for
every compressed system. Inside the corresponding coefficient
neighborhood it suffices to use the degree of this selected
part of the fiber.

#pagebreak()
= A common holomorphic function

Work with the relaxed site bounds as before, retaining all the
margins just specified up to the factor two. Order $U$ once by
the low-crossing ordering on page four of #ann, using only
these $u$ sites. Define
$
       W(r)=product_(i arrow.r j) frac(1+r_i/r_j,2)
$
over consecutive edges, including an edge from last to first.
For $u=1$ use a loop. By the arithmetic-geometric mean inequality
and telescoping, $W>=1$ for positive radii.

Take either the full system or a retained system, with $s$ labels
containing $U$. Consider generic coefficient arrays $b$ satisfying
$
 abs(b_i)<=2 quad "for all " i, quad
 abs(b_i)>=exp(-B)/2 quad (i in U).
$
For an absolute $C_0$ we claim
$
       sum_"lifts" abs(W)^2 <= 2^(s-u) exp(C_0 J). quad (6)
$

To see this, vary the coefficients on $U$ by factors with moduli
in $[1/n,n]$. Use $z=(1,x,x dot x)$, and put
$
 t_i=log(16 norm(z)/abs(g_i)) quad (i in U).
$
These are nonnegative. At most three exceed $C_⋆ log H$, for
an absolute constant $C_⋆$. Indeed the four-column exclusion on
pages five and six of #ann applies within $U$, with margin
$1/(2H)$. It excludes four simultaneous values
$abs(g_i)<=c (2H)^(-5) norm(z)$ for a fixed $c>0$. Choose $C_⋆$
so that $16 H^(-C_⋆)<=c (2H)^(-5)$ for $H>=4$. This geometric
exclusion needs no force equation.

#pagebreak()
= Cost of the order

On all these lifts, the difference of any two $t_i$ has
magnitude $O(log H+B)$. Indeed #dist at each of the two labels
applies with parameter $16H^4 exp(B)$, since the coefficient
ratios to each of them are at most $4n^2 exp(B)$. Hence
$
           sum_(i arrow.r j) abs(t_i-t_j)<= C_1 J .
$
For the terms clipped at the fixed multiple of $log H$, integrate
the $O(u^(2/3))$ crossings per level in the ordering. The closing
edge costs one additional crossing. At most six edges touch
unclipped values above the cutoff, and each of those edges
costs $O(log H+B)$ by comparison. This also handles $u<=3$.

On changing the signs of radii in $U$ independently, the
successive sign ratios *without* the closing edge are independent.
The mean squared modulus on the open path is
$
              product_(i arrow.r j)^"open"
                   frac(1+abs(r_i/r_j)^2,4).
$
The squared modulus of the last factor is at most
$max(1,abs(r_i/r_j)^2)$ for the closing edge. As the logarithmic
ratios of squared moduli are precisely $t_j-t_i$, the sign
average of $abs(W)^2$ is at most $2^(1-u) exp(C_1 J)$.

The trace in (6) is locally a sum of squared moduli of holomorphic
functions on the generic open set. Use the right half-annulus
comparison of #ann with radius $n$ in the $u$ coordinates,
on a sign-invariant generic open set. The comparison costs at
most $(1+4/(n+1))^u<=exp(4)$. Changes of signs of coefficients
correspond exactly to changes of signs of radii. Multiplying
the last average by $D_s$ and the comparison cost proves (6),
absorbing polynomial factors in $exp(C_0 J)$.

#pagebreak()
= A contour for all retained systems

Put $S=2^(m-u) exp(C_2 J)$ with $C_2$ sufficiently large that (6)
is at most $S$ for every retained system. Recall $s<=m+5$.
For each such system work on the polydisk of maximum radius
$r_0=exp(-B)/8$ centered at $b^0$ of page three. All the coefficient
inequalities used in (6) hold there. Define
$
                 A_(b)(t)= product_"lifts" (1-W^2/t)
$
initially at generic $b$. For $abs(t)>=1/4$ this is bounded by
$exp(4S)$. The polynomial in $1/t$ extends holomorphically in
$b$, coefficient by coefficient, by Cauchy's estimates and
removability. At $b^0$ its factors are $1-w_l/t$ with
$sum_l abs(w_l)<=S$, by taking limits along a generic sequence
and passing to a subsequence. Repeated values and zeros are
allowed.

There are at most $n^4$ retained sets including all choices
of test label. We can choose *one* $tau in [1/4,1/2]$ such that
in every retained system
$
        abs(A_(b^0)(t)) >= exp(-C_3 n^4 S)
                    quad (abs(t)=tau).
$
Indeed average over $tau$ the sum of negative parts of
$log abs(1-abs(w_l)/tau)$ in all systems. For $abs(w_l)<=1/8$
each costs at most $8 abs(w_l)$ pointwise. Each larger one costs
a bounded amount on average, by integrability of the logarithm
at zero, and there are at most $8S$ of them per system.
Choose a radius with sum at most the average and use the reverse
triangle inequality.

#pagebreak()
= The selected polynomials

By Cauchy's estimate in the coefficients on lines through $b^0$,
the contour remains free of zeros on the smaller polydisk
$
        norm(b-b^0)_infinity<r_1=exp(-C_4 n^4 S).
$
Indeed for $r_1<r_0/2$ the change on the circle is at most
$2r_1 exp(4S)/r_0$. Choose $C_4$ sufficiently large, using
$B<=S$. The specialization argument on page five applies to
$W^2$ as well since all radii at any actual lift are nonzero.
Thus *no actual solution* in the smaller polydisk can have
$abs(W)^2=tau$.

The generic coefficients in this smaller polydisk form a
connected set, by the same complex-line argument as on page
seven. Select the lifts with $abs(W)^2>tau$. Their number $d'$
is constant there, at most $4S$ by (6). In the monic projection
polynomial of page four take just the product over these lifts.
It is again holomorphic on the generic set by local continuation,
and extends by (5). As before, every actual lift above threshold
satisfies the extended equation by approximation. Skip empty
selections.

Now take $eta=exp(-E)$, $rho=H^2 eta$. The disk estimate applies
to the selected projection with
$
       lambda=2R (2rho/r_1)^(1/d'), quad R=H^600.
$
Indeed the Cauchy bound for the change of that polynomial on
$abs(t)<=R$ is now $2rho (2R)^(d')/r_1$. We may take $C$ in
the theorem large enough that
$
  E>= C_4 n^4 S + 5000 S log H .
$
This is possible since $E/S=exp((C-C_2)J)$ and $J>=log H$.
Then $rho<r_1/2$ and $lambda<=2H^(-396)$ as needed.

#pagebreak()
= Transfer at the smaller gap

Use the same full-system coefficient paths as on page seven.
We may start with $abs(W)^2>tau$ by positivity and continuation.
At every point of such a path the compressed solution retains
all the radii on $U$ with their signs, so has exactly the same
$W$. By (4) its coefficients lie in the smaller polydisk. If
the full lift ever met the threshold, a compressed lift would
meet it there too, contradicting the common contour. Thus
every transported solution stays above the threshold, even
when the choice of the maximizing force frame changes.

The disk argument with the selected polynomials now gives the
same sign recovery as before, with at most two patterns per
final lift. Changing back the radius signs outside $T$ does
not change $W$. By (6) on the full system at the initial generic
coefficients, the number of such final lifts is at most
$
                   4 dot 2^(n-u) exp(C_0 J).
$
Consequently
$
         N <= 8 dot 2^(m-u) exp(C_0 J) <= E
$
for a sufficiently large choice of the same absolute constant.
Regularization and the perturbation to affine span apply as
before to give the result for isolated zeros.

This refinement is a paper argument. Its use of the trace
bounds the effective number of sheets before the projection
step. The estimate does not assume that roots of a given sign
remain on those signs at arbitrary complex inputs. It still
requires a gap, now governed by the number of sheets that
pass the common test. In particular it leaves open the case
of a large group of comparable weak charges just below the
range of #diffuse when there is no such gap.

#pagebreak()
= Linear counts by deleting the extra charges

We now strengthen (2) under exactly the gap (1). Keep the
notation of page one and allow zero strengths as well, with
$Q>0$. All sites are excluded from the equilibrium set,
including those with zero strength. Let $N$ be the number
of isolated real equilibria. Write
$
             a=sharp { i in.not T : q_i != 0 } .
$

*Theorem.* With $D=D_(m+5)$ as before,
$
           N <= (n-m+1) D_(m+4) <= n D . quad (7)
$
Moreover, for $H$ above an absolute constant,
$
             a-D <= N <= a+(D+1)D . quad (8)
$
The lower bound already counts regular roots. Thus for each
fixed $m$ and nonzero strengths the count is $n+O_(m)(1)$.
No lower bound on any magnitude other than that of the strongest
label enters these estimates. The signs may be arbitrary.

*Plan.* In each of a few classes, we can delete all except
at most four extra charges. Although the deleted charges
are zero at the end, their distance sheets cannot merge along
the chosen branches. A separate projection with four auxiliary
sites shows that all but at most $D$ small balls about the
extra sites contribute exactly one root each if the charge
is nonzero, and none otherwise.

As on page two divide by $q_o$. For the upper estimates work
first with a finite selection of regular roots at spanning
sites with the relaxed marked margin $1/(2H)$. We can keep
all site norms below $1.01$ in the perturbations.

#pagebreak()
= A common deletion for a class

Put $s=H^(-20)$. Use a class of roots for which every extra
site is at distance at least $s$, with one *fixed* possible
exception $e in.not T$. We also allow no exception.

Keep $T$, the label $e$ if specified and an affine basis of
four sites containing $p_o$. Call this set $L$, so
$4<=abs(L)<=m+4$. We will continue to coefficients $b$
which vanish off $L$ and are generic on $L$, still with
$
 abs(b_i-q_i)<eta quad (i in T), quad
 abs(b_i)<2 eta quad (i in.not T).
$
In particular all the retained coefficients are nonzero
and every signed sum of them is nonzero. The generic retained
system has only simple solutions. A further generic condition
will exclude infinity.

Begin at the single full generic coefficient array of page
seven, choosing it as close to $q$ as necessary. Continue to $b$
in the displayed polydisk, staying in the generic set for the
full system up to but excluding the endpoint. Such a path exists
by taking the complex line through the two inputs and avoiding
finitely many other excluded points. Along the path all the
ratios $g_i/g_o$ stay within $2H^(-380)$ of their original
real values by page six.

For every label outside $L$ the original ratio was at least
$
                  (1+4/s)^(-2) > H^(-44)
$
by the triangle inequality. Hence $r_i/r_o$ keeps positive
real part for these labels, even at any limit. Among *all*
labels at most one ratio can tend to zero, by the separation
estimate on page seven. Such a label must belong to $L$.

#pagebreak()
= Ruling out loss at the endpoint

On any sequence tending to the endpoint, take a subsequence
with all radius ratios converging, which is possible by (5)
applied to the full system. Write $l_i$ for the current
coefficient divided by $(r_i/r_o)^3$. If one ratio tends to
zero, at label $j$, then $abs(l_j) -> infinity$ and all other
$l_i$ are bounded. The equality
$
                 x sum_i l_i = sum_i l_i p_i
$
forces $x -> p_j$. But there the norm of the original force
term of label $j$ diverges, since $abs(r_j)<=norm(x-p_j)$.
All other terms stay bounded. This is impossible.

Suppose $x$ escapes to infinity. In the projective limit write
$
            [1:x:x dot x] -> [0:y:t], quad y dot y=0 .
$
The linear forms $t-2y dot p_i$ cannot all vanish by affine
span. The bounded nonzero ratio limits imply that none vanish.
If $y=0$ all squared ratios tend to one and the last vector
equality forces a signed sum to vanish. Otherwise put
$
 v_i^2=frac(t-2 y dot p_i,t-2 y dot p_o), quad
 L_i=b_i/v_i^3 quad (i in L)
$
using the limiting ratios $v_i$. Necessarily
$
       sum_(i in L) L_i=0, quad sum_(i in L) L_i p_i in CC y .
$
The first assertion follows by boundedness of the right
side in the vector equality. The second follows by taking
the limiting line of $x$, which is $CC y$ since $y!=0$.

#pagebreak()
= Why the retained count suffices

These last conditions impose three independent linear equations
on the retained coefficients for each choice of the ratios,
since the retained sites span affinely. The projective parameters
$[y:t]$ lie on a two-dimensional quadric and the ratios add
only finitely many choices. The algebraic incidence therefore
projects into a proper algebraic subset of the retained
coefficient space after taking closure. Avoid it in choosing $b$.

We have proved boundedness of $x$ near the endpoint. In a
finite limit the squared distances cannot all vanish, since
their differences would determine a real $x$ by affine span.
Consequently all the radii are bounded away from zero in the
limit by the ratio estimates. Every limiting lift is an actual
solution at $b$.

At $b$ there are only finitely many such solutions, since
the retained system is finite and all additional radii have
at most two choices. Each is simple, by the retained simplicity
and the nonzero derivatives of the extra radius equations.
Thus each continued branch has a limit, and different branches
have different limits. Indeed the implicit function theorem
gives disjoint neighborhoods with unique continuation, which
eventually exhaust the branches in question by compactness.

The retained lift alone determines every omitted radius by
the positive real part on page sixteen. The class therefore
has at most $D_(m+4)$ members. Use one ordinary class and
at most $n-m$ more classes according to the extra site within
distance $s$. This proves (7), subject to the regularization
on page twenty-two.

To obtain (8) we identify the exceptional balls by the size
of the field from $T$. The identification uses the *same*
gap (1).

#pagebreak()
= Four auxiliary sites

Let $F_T$ be the field from the normalized strengths on $T$.
Call an extra label $i$ exceptional if there exists a real
point $x_i$ with
$
    norm(x_i-p_i)<=s, quad norm(F_(T)(x_i))<=H^(-320D). quad (9)
$
The test does not involve the strength at $i$. We show that
there are at most $D$ exceptional labels. This argument does
not require affine span of the original sites.

Choose four auxiliary sites $c_j$ near the vertices of a fixed
regular tetrahedron centered at $(3/2,0,0)$ with circumradius
$1/5$. Take sufficiently small fixed open cubes there. Their
closures lie between radii $1.2$ and $2$. Every resulting
tetrahedron is uniformly nondegenerate and its circumsphere
misses the ball of radius $1.1$. In particular the four auxiliary
columns together with $P_o$ form a uniformly conditioned basis
in five dimensions. Indeed a hyperplane through the four lifts
cuts out their sphere on the paraboloid.

We may arrange the marked margin $H^(-30)$ on $T$ with these
four sites adjoined. To see this, choose them successively,
requiring each column to have distance at least $H^(-6)$
from the span of each existing list of at most three columns
containing $P_o$. Include the infinity column among the
available columns. There are $O(H^2)$ tests at each step.
For a real unit vector perpendicular to such a span, its
dot product with $(1,c,norm(c)^2)$ has the form
$
                  a+b dot c+d norm(c)^2.
$
The fraction of a cube where this has modulus below $H^(-6)$
is $O(H^(-3))$ uniformly, as verified next.

#pagebreak()
= Two uniform bounds

If $abs(d)>=1/100$, slice in one coordinate. By completing
the square the total length in a slice is $O(H^(-3))$.
If $abs(d)<1/100$ and $norm(b)>=1/5$, slice in the coordinate
of largest linear coefficient. Its derivative is bounded
away from zero. Otherwise $abs(a)>0.9$ and the expression
is bounded away from zero. These estimates prove the claimed
fraction. Thus the tests can be met for large $H$.

The volume of each marked list of four columns is at least
$(2H)^(-4) H^(-18)$, by the old singular value bound and
successive orthogonal distances. This implies the required
margin because the other singular values are bounded.

Use the system on $T$ and the four auxiliaries with the coefficient
polydisk of page four, centered for estimates at the core
strengths with zero auxiliary coefficients. On every lift,
$
                  abs(g_j/g_o)<=H^280 quad "for each auxiliary" j .
$
Here we use the sharper paper estimate on pages two and
three of #link("maxwell-survival.typ")[the one-anchor argument].
To spell out the exponents, normalize the projective vector to
norm one, writing $G_i$ for the normalized distance forms.
Normalize the largest strength magnitude to one as well.
The anchor magnitude is at least $1/6$. For margin
$delta=H^(-30)$ the argument there gives, when
$abs(G_o)<=c delta^5$,
$
   frac(delta^6,n+4) abs(G_o)^(-3/2)
               <= C (n+4) delta^(-15/2).
$
Thus $abs(G_o)>=c' delta^9/(n+4)^(4/3)$, also valid beyond
that cutoff. The other forms are bounded, proving the estimate.

#pagebreak()
= One projection for all exceptional balls

Choose one witness in (9) for each exceptional label.
They lie in the ball of radius $1.1$ and are pairwise separated
by at least $1/(20H)$. Form the vectors
$
              z_i=(1,x_i,norm(x_i)^2)/norm(x_i-p_o)^2 .
$
Their first entries are bounded below and the positions are
bounded. Hence recovering the positions by division is uniformly
Lipschitz on this list. Their four auxiliary ratios are the
pairings of $z_i$ with the four auxiliary columns by the form
of #ann. The pairing with $P_o$ is always one. The uniform
basis bound on page nineteen therefore separates the ratio
vectors by at least $c/H$.

A real linear combination $f$ of these four ratios with
coefficients in $[-1,1]$ separates all witnesses by at least
$H^(-5)$. Indeed choose the coefficients uniformly and independently.
For each pair, conditioning on all but a largest differing coordinate
gives failure probability $O(H^(-4))$. There are at most $H^2$ pairs.

At each witness absorb $-F_(T)(x_i)$ into the four auxiliary
strengths. The columns $(x_i-c_j)/norm(x_i-c_j)^3$ have a
uniformly bounded right inverse, by affine span and compactness.
Thus the altered coefficient vector differs from the center by
at most $C H^(-320D)$. Each witness is an actual lift for its
own altered vector.

Apply pages four to six to the single function $f$, now bounded
by $R=H^300$, with $rho=C H^(-320D)$. The generic degree $d$
is at most $D$ and is positive if there are witnesses. The
radius parameter $2R(8rho)^(1/d)$ is at most $H^(-18)$.
The resulting disks are at most $d$ in number, of total
diameter less than $H^(-5)$. Thus there are at most $D$ witnesses.

#pagebreak()
= One root in each ordinary small ball

Consider a nonexceptional extra label $i$. In its closed ball
of radius $s$ let $B$ be the full field omitting $i$. The other
sites are at least $1/(20H)$ away. Thus
$
    norm(B-F_T)<=400 n H^2 eta, quad norm(D B)<=H^5
$
for large $H$, by the inverse-square law and its derivative.
Consequently $norm(B)>=H^(-320D)/2$ throughout the ball.

If $q_i=0$ there is no root there. Otherwise the field equation
is equivalent to the fixed point equation
$
             x=p_i-"sgn"(q_i) sqrt(abs(q_i))
                               frac(B(x),norm(B(x))^(3/2)).
$
The displacement is bounded by $2H^(-340D)$, and the derivative
norm on the right is at most $C H^(-20D+5)$. Thus this is a
contraction into the open ball. Its unique fixed point is off
the sites and regular. Indeed the nonzero point-charge field
as a function of displacement is a smooth diffeomorphism of
punctured space. Applying its inverse gives the fixed point
equation with invertible derivative of the residual, so the
original derivative is invertible too.

The disjoint nonexceptional balls now give both the lower bound
and the term $a$ in the upper bound of (8). For the other
roots apply page eighteen to one common class outside the balls
and to at most $D$ exceptional balls.

For either upper bound #split needs only one nonzero strength
to recover the isolated count by regular roots after an arbitrarily
small motion. Any finite selection then persists under a further
site perturbation to affine span. The relaxed bounds suffice,
and the strengths stay fixed. The lower bound uses the original
array directly. This appendix is on paper.

#pagebreak()
= A polylogarithmic core

The deletion argument also applies at the smaller gap in the
second application of #link("maxwell-confinement.typ")[the
confinement theorem]. For precision keep the hypotheses of
page seventeen there. Take $H=n^A$ for fixed $A>=1$. Require
the margin $n^(-A)$ on all four-column lists and $m^(-A)$
on those formed within $T$ and the infinity column. Require
$m>=4$ and, after normalization,
$
     abs(q_i)>=n^(-A) quad (i in T), quad
     abs(q_i)<=exp(-n^alpha) quad (i in.not T),
$
with $alpha>0$ fixed. Again allow zero extra strengths.

*Corollary.* For each $kappa>0$ there is $nu>0$ depending only
on $A,alpha,kappa$ such that
$
   m<=(log n)^(1+nu) quad ==> quad N=a+O(n^kappa).
$
Thus with no zero strengths the count is $n+O(n^kappa)$.
This includes any prescribed positive $alpha$, however small.

Use the fractional test $V=abs(Q)^p$ of pages nineteen
and twenty of the confinement note, now using $Q$ there
for the cyclic product. Fix $0<xi<min(alpha,kappa)/4$.
Choose $p,nu$ there so the generic trace on each system of
at most $m+5$ labels containing $T$ is at most $n^xi$.
We may use $31A$ in place of $A$ for those choices. This
allows the auxiliary positions of page nineteen here. In their
construction test *every* existing list of at most three
columns, now $O(H^3)$ tests at each step. The intrinsic margin
uses only core labels and the infinity column, so it is unchanged.

#pagebreak()
= The common count at the smaller gap

For clarity, to impose the margin on all lists, use distance
$H^(-8)$ instead of $H^(-6)$ on page nineteen. The failure
probability per test is then $O(H^(-4))$. The old part of a
list of length $j$ has volume at least $(2H)^(-j)$.
For $j>=1$ the resulting exponent is at most $j+8(4-j)<=25$.
Lists consisting entirely of auxiliary sites have a constant
margin. Hence $H^(-30)$ still suffices.

On coefficient balls of radius $n^(-31A)/4$ centered on the
core with zero extras, apply the confinement theorem to $V$ with
threshold $1/4$, parameter $B=n^alpha/8$ and disk radius
$exp(-n^(alpha/2))$. Indeed its $M$ is at most $4n^xi$, so
its condition (1) holds. As on pages twenty-one and twenty-two
there, the distance ratios, rescaled by a fixed power of $n$,
are bounded projections. The first-exit argument works along
the deletion paths on page sixteen here. It uses only a change
of order $n^2 exp(-n^alpha)$ in the compressed coefficients.
The ratio errors can be kept smaller than any fixed inverse
power of $n$. Hence each endpoint has $V>=1/2$, so each class
costs at most $2 n^xi$ by the generic retained trace bound.

In (9) now use $exp(-n^alpha/4)$ instead of $H^(-320D)$.
Use the same bounded linear projection as on page twenty-one
here, rescaled by a fixed power of $n$. Even after division by the
coefficient radius the corrections have norm below $exp(-B)$
for large $n$. The positive witnesses
have $V>=1$. Thus at most $32 n^xi$ exceptional labels occur.
On the other balls the fixed point derivative is bounded by a
polynomial times $exp(-n^alpha/8)$ and the displacement is
smaller than $s$. Combining the bounds gives the corollary.
