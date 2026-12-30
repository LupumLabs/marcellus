#set document(title: "A linear budget shared by core signings")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 15pt, lang: "en")
#set par(leading: 0.72em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 10pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let core = base + "Annulus/WeakCore/"
#let re = math.op("Re")

= A linear budget shared by core signings

For $n$ real sites $p_i$ in three dimensions and real strengths $q_i$,
let $P(q)$ count isolated zeros of $sum_i q_i (x-p_i)/norm(x-p_i)^3$
off all sites. Keep $m$ labels $T$ including a strongest label $o$
with $Q=abs(q_o)>0$. Zero strengths elsewhere are allowed. Put
$
  D(k) = (2^k dot (k-1)(9(k-1)(k-2)+16))/8, quad k>=2.
$
Use the geometric scale $M$ on the next page. Assume the
#link(core+"Gap.lean")[power gap]
$
 abs(q_i) (2M)^(17+128 D(m+13)) <= Q quad (i in.not T).
$
Each of the $2^m$ sign vectors $s$ on $T$ extends to a vector $s'$ on
all labels by using $s_o$ everywhere outside $T$.

*Theorem.* With singular isolated zeros included,
$
  2 P(q) <= sum_s P(s' q) <= (n-m+1) D(m+14).
$
Even repeated strength arrays contribute once per sign vector.
The first inequality uses the two constant sign vectors. The right
side is linear in $n$ for fixed $m$.

The #link(core+"Count.lean")[Lean proof] moves the exponential factor
from $n$ to $m$. Its cost is the gap above. The
#link("maxwell-weak-core.typ")[earlier paper argument] has different
constants and also studies the leading term in the count.

#pagebreak()
= The scale and the lift

Let $M>=max(8,n)$ bound all site norms. Write
$
  P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1).
$
For every set $A$ of at most four columns containing $P_o$, require
$
  max_(i in A) abs(c_i) <= M norm(sum_(i in A) c_i P_i)_infinity
$
for all complex coefficients. This is the
#link(base+"Annulus/Distance/Margin.lean")[marked margin].
It implies pair separation at least $1/M$. A general-position
integer grid of height $H>=n>=4$ admits $M=H^50$. Only the gap,
not the final count, depends on that height.

Normalize the strengths by $Q$. Write $c$ for the normalized array
with the tail set to zero. On the complex lift let $r_i^2$ be the
bilinear square of $x-p_i$, and put $u_i=1/r_i$. Use the force
$
  sum_i a_i u_i^3 (x-p_i) = 0.
$
All simple solutions at a fixed input fit the degree budget, even
when singular components exist. On real solutions each individual
choice of signs in $r_i$ implements the corresponding signing of
the strengths. The whole family from page one therefore lies over
one coefficient vector.

Put $d=D(m+13)$, $R=(M^128)^d$ and $eta=1/(M^16 R)$.
The gap puts the normalized array strictly inside the open
coefficient polydisc about $c$ of radius $eta$. We use this
argument first at regular real equilibria.

#pagebreak()
= Finding cuts that no simple lift crosses

Fix a test label $i$ and set $v=r_i/r_o$. The
#link(core+"Scale.lean")[distance estimate] gives $abs(v)<=M^100$
when every coefficient differs from $c$ by at most $1/2$.
We need one $0<t_i<=1/M^4$ such that $abs(re v)!=t_i$ at every
simple lift within coefficient distance $5 eta$.

Use #link(core+"Compression.lean")[sparse elimination] on the three
force entries and the nine entries of their spatial derivative.
A maximal pivot at each step limits the increase of the sum of
coefficient magnitudes to a factor $3^12$. Change at most twelve
labels and keep $T$ and $i$ too. The result is still a simple
lift on the retained sites, with coefficients within $1/(8R)$ of
the restricted reference. These labels may depend on the root.

There are at most $n^12$ padded choices. For each choose one
nearby fiber of maximum simple count $l<=d$ for that subsystem,
with values $v_1,...,v_l$. A
#link(core+"Projection.lean")[bounded product and Schwarz's lemma]
give
$
  product_(j=1)^l abs(abs(re v)-abs(re v_j)) <= (2 M^100)^l / R .
$
One simple root suffices at the initial point. Along the pencil
to the maximizing fiber the product over all simple roots is
holomorphic off a finite set and bounded. Its removable extension
vanishes at the initial point because that one root persists.
The values assigned at exceptional parameters need not be the
removable values.

#pagebreak()
= Packing the projected values

Pool the $N<=n^12 d$ projected values $x_j=abs(re v_j)$, preserving
multiplicity. Put $delta=1/(M^20 d)$. There is a grid point
$t in {8 delta,16 delta,...,8 (N+1) delta}$ such that every
nonempty set of indices $B$ has an index with
$
   abs(t-x_j) >= delta abs(B).
$
Indeed suppose each grid point has a violating set. Remove a largest
set of size $k$ and every grid point whose set meets it. Their
centers have diameter less than $4 delta k$, so at most $k$
points disappear. Repeating would remove $N+1$ points at a cost of
at most $N$ indices.

Erase one far index at a time. Any subfamily of size $l<=d$
then has
$
 product_(j in B) abs(t-x_j) >= l! delta^l
 >= d! delta^d >= (3M^20)^(-d) > (2M^100)^l / R .
$
The #link(core+"Threshold.lean")[factorial estimate] uses
$d^d/d! <= exp(d)$. The largest grid point is at most $1/M^4$.
Taking $t_i=t$ rules out equality with any value from page three.

Only the width of the grid interval pays for the many possible
retained systems. The product comparison uses the degree of
one such system at a time. All these claims, including the
#link(core+"Packing.lean")[packing lemma], are checked in Lean.

#pagebreak()
= A fixed set for the deletion limit

The twelve labels used to find the cuts can vary by root. We
now choose one set $K$ of at most thirteen sites for all roots.
For $d_i=x-p_i$, divide the force and spatial derivative columns
by $u_i^5$. The entries become
$
   (d_i dot d_i) d_i, quad
   (d_i dot d_i) I - 3 d_i d_i^top .
$
The site dependence lies in the span of the thirteen features
$
   1, quad p_j, quad p_j p_k quad (j<=k), quad norm(p)^2 p_j .
$
Choose #link(core+"Features.lean")[fixed pivots] of the feature
matrix. Retain any set $S$ containing $K union T$.
Select simple roots with $re (r_i/r_o)>t_i$ off $S$.
As the outside strengths go to zero, their contributions in
the cleared equations, normalized by $u_o^5$, have total
coefficient cost at most
$
                sum_(i in.not S) abs(a_i)/t_i^5 .
$
Absorb them into $K$. Undoing the normalization costs at most
$3^13 (M^100)^5$ by the upper ratio bound. The corrected
coefficients therefore have the same limit, and the projected
root remains simple at each step.

This #link(core+"Absorb.lean")[second elimination] works for all
positions. It needs no affine basis or geometry condition on the
pivots. The constants here multiply a quantity tending to zero,
so they do not increase the gap on page one.

#pagebreak()
= Counting at the endpoint

Use a deletion endpoint inside the polydisc with maximum simple
count on $S$. At that input the
#link(base+"ComplexRoots/Limit.lean")[local analytic branches]
exhaust all simple roots on $S$ nearby. The corrected retained
lifts have limits on this finite list along any ultrafilter
approaching the endpoint.

The omitted inverse distances are bounded by $abs(u_o)/t_i$.
Their limiting signs are unique because the real parts of their
ratios stay at least $t_i>0$. The full limit is simple since
the dropped charges vanish. Thus distinct branches cannot
merge at that limit. This gives a
#link(core+"Budget.lean")[bound by the retained degree].

It remains to reach the endpoint. First persist the chosen simple
roots to an input of maximum simple count for the full system.
Between any two such inputs in the polydisc, the selection
indicator is locally constant along simple branches by the cuts.
The sum is locally constant off finitely many parameter values on
a disc containing both inputs, so it has the same value at both.
This #link(core+"Transport.lean")[transport] reaches arbitrarily
close to deletion without assuming the endpoint itself has
maximum count on the full system.

At a real root every site except one chosen nearest site has distance
strictly greater than $norm(x-p_o)/M^4$ by pair separation.
Keep $K union T$ and possibly that one extra label. The aligned
signs make every omitted ratio positive. There are at most
$n-m+1$ classes and each has at most $m+14$ retained labels.

#pagebreak()
= Singular roots and growth rates

A single displacement of the anchor makes all the chosen
signings regular without decreasing their total isolated count.
The #link(core+"Sum.lean")[simultaneous argument] uses opposite
displacements and permits repeated charge assignments. The
displacement may be arbitrarily small. All geometry estimates
then hold with scale $2M$, explaining the factor two in the
original gap.

In particular, the number of isolated roots of the original
array satisfies
$
  P(q) <= 16384 n (m+14)^3 2^m.
$
The #link(core+"Rate.lean")[rate corollaries] include a polynomial
bound $55296000 n^(4+d)$ when $2^m<=n^d$ and uniform
subexponential growth for $m=o(n)$. The latter allows the
geometric scale to grow arbitrarily, provided the strengths obey
the corresponding gap.

The #link(base+"Challenge/Annulus/WeakCore.lean")[challenge bridge]
uses the given Hessian convention. Its integer-grid statement
also bounds the regular subset of a possibly singular problem.

These hypotheses still exclude many configurations of interest.
Comparable charges force the entire set into the core, leaving an
exponential degree. A small marked margin increases the required
gap. The theorem gives no general polynomial estimate in those
regimes.
