#set document(title: "Sparse exact reversals of Coulomb triples")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pt = link("maxwell-parabolic-triples.typ")[triples of levels]
#let rt = link("maxwell-reversed-triples.typ")[nearly reversed triples]
#let kvan = link("https://www.math.stonybrook.edu/~roblaz/Reprints/Lazarsfeld.PCMI.Short.Course.MI.pdf#page=10")[Lazarsfeld, Theorem 2.2]

= Sparse exact reversals

In the setting of #rt even three simultaneous
exact matches can be allowed between two
groups. We change the interpolation requirements
at the nine contacts. Additional factors
recover the cost of allowing poles at some
of them. Only the *sum* of three orders
along one reversing line will matter.

For example take triples of reflected levels
$
            u=c_g+rho v, quad v in {0,1/2,1}.
$
Use both sites $(T,T^2,0)$ with $T=plus.minus sqrt(u)$
on every level. Write
$
          q_(l,plus.minus)=d_l plus.minus b_l, quad
          beta_l=abs(sqrt(u_l)b_l)^(2/3).
$
Assume the same $beta_l$ at all levels in a
group and partition the groups in order
into successive pairs, matching these weights
exactly across partners. Use separated weights
for different pairs. Even with these $n/12$
exact reversals one gets a polynomial count
if in each pair there is a matching corner
with the same sign of $b_l$. The $d_l$ can
be arbitrarily small.

Alternatively take successive runs of three
groups, with just the first two matched in
each run. Now the odd signs can be arbitrary.
We give precise margins and examples below.

The proof is on paper. It applies also to
many simultaneous approximate matches. The
geometric separation of triples from one
another is still required.

#pagebreak()
= The array

Use pages two and three of #rt without its
condition (1). Thus the $n$ sites have parameters
$T$ with $abs(T)<=1$, levels $u_l=T^2>=n^(-A)$
and real strengths $n^(-A)<=abs(q_T)<=1$.
A level contains one or both sites. Some
levels are in disjoint groups of three,
$
    u_(g i)=c_g+h_g v_(g i), quad
     (v_(g 0),v_(g 1),v_(g 2))=(0,t_g,1), \
   h_g=rho e_g, quad n^(-L)<=rho<=n^(-B_0),
              quad t_g,1-t_g,e_g,1/e_g>=n^(-A).
$
All gaps between levels except within a group
are at least $n^(-A)$. Let $E$ consist of the
complete levels outside the groups.

Fix $A>=1$, $A_1,D>=A$, and a positive integer
$J$. Take $B_0$ sufficiently large after $A,A_1,J$,
then $L>=B_0$ fixed. We write $P_0$ for changing
polynomial bounds with powers depending only
on $A,A_1,J$ and $P$ for those using also $L,D$.

Call a group tested when every level is
complete with $abs(d_l)<n^(-D)$. There the
odd strengths $b_l$ have modulus at least
$n^(-A)$. Put
$
              alpha_(g i)=beta_(g i)/e_g .
$
Form a simple graph on groups by joining two
tested groups $g<h$ if
$
   max(abs(1-t_g-t_h),
       max_(0<=i<=2) abs(frac(alpha_(h,2-i),alpha_(g i))-1))
                                       <n^(-A_1).             quad (1)
$
An exact match of tested groups in the projective
criterion of #rt is an edge when $n$ is sufficiently
large. The present threshold can include many
more edges. We do not impose any test within
an edge of (1) except the allocation below.

#pagebreak()
= An allocation on the graph

Choose integers $a_g$ with
$
                 abs(a_g)<=J, quad sum_g a_g=0 .
$
On each edge choose an integer $p_(g h)>=0$.
Write $m_g$ for the sum of incident $p$ and
require $m_g<=J$. When $p_(g h)>0$, mark one
pair of levels
$
           (g,i), quad (h,2-i), quad b_(g i) b_(h,2-i)>0 .
$
Require on each edge
$
               a_g+a_h-m_g-m_h+8p_(g h)>=1.                  quad (2)
$
No choice of signs is needed for an edge
with $p_(g h)=0$.

Assign $a_g$ to the first level of group $g$
and zero to the other two, writing $a_l^*$
for these numbers on levels. In this note the
physical positive parameter is written $sqrt(u_l)$.
Write $m_l^*$ for the sum of $p$ at marked
pairs using level $l$, and $p_(l r)^*$ for
the value on a marked pair, zero otherwise.
Extend all three lists by zero to the levels
outside the groups.

At each cut in increasing order of the levels,
take the absolute value of the sum of $a_l^*$
before the cut and add the sum of $p$ for marked
pairs crossing the cut. Use
$
    b=max_"cuts" ("this total"), quad N=1+abs(E)+b .
$
It is enough to use cuts between consecutive
levels. For later use put, at any two distinct
levels,
$
    c_(l r)=a_l^*+a_r^*-m_l^*-m_r^*+8p_(l r)^* .              quad (3)
$
We have $-4J<=c_(l r)<=10J$. For an edge
of (1) the sum of $c_(l r)$ at its three
reverse corners is at least one by (2).
These integers prescribe the change of
interpolation orders.

#pagebreak()
= The count

Take
$
                 k=10^6 (1+J), quad s=5k ,
$
and require $1+abs(E)<=n/(100000s)$.
Use the quartet assumptions on page two of
#rt with our $N$. Explicitly, for each quartet
$I$ of actual labels with
$
                       abs(sum_(T in I) T)<=n^(-L)
$
either all tested quartets use two complete
levels and $delta=1$, or at every tested
quartet of any other type
$
       min_(epsilon in {plus.minus 1}^I)
                abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta .
$
In the second case require
$C N h_* log n<=delta<=1$ with $h_*$ the largest
gap in $arccos T$ including $0,pi$. Take $C$
sufficiently large after all fixed data.

*Theorem.* Under these hypotheses including
the allocation, for sufficiently large $n$
depending only on the fixed data, the number
of isolated real off-site equilibria of
$
       sum_T q_T frac(x-(T,T^2,0),norm(x-(T,T^2,0))^3)=0
$
is at most
$
                     n^(O_(A,A_1,J,D,L)(N/delta)) .            quad (4)
$
This counts all real equilibria unless all
levels are complete with exactly opposite
charges. Outside that exception local complex
multiplicities are included off the plane of
the sites.

Thus bounded overlap and prefix sums with
bounded $abs(E)$ give a polynomial count
at fixed $delta$. We have a subexponential
bound if $N log n=o(n delta)$.

#pagebreak()
= Using the allocation

Here are two direct applications with $a_g$
or $p_(g h)$ identically zero.

+ If each edge has a reverse corner with the
  same odd sign and the degrees of its two
  vertices sum to at most seven, take
  $p_(g h)=1$ on every edge and $a_g=0$.
  This satisfies (2) with $J=6$, and $b$ is
  the maximum number of marked intervals
  covering any cut.
+ Alternatively take a vertex cover, meaning
  a list of groups meeting every edge. Assign
  one unit to each of these groups from an
  isolated vertex supplying at most $J$ units.
  Use $a_g$ equal to the net received amount
  and take all $p_(g h)=0$. This requires no
  sign test. Here $b$ is at most the largest
  number of transfers crossing a cut.

For the examples on page one use $A>=5$,
$D=A_1=A$, $rho=n^(-B)$, $B>=B_0$ and
$L=B+10$. Take centers in $[1/4,3/4]$ with
the required gaps and quartet test at $delta=1$.
These exist as on page six of #pt, by independent
uniform sampling followed by sorting. Assign
distinct evenly spaced tags in $[1/16,1/8]$
to the pairs of groups and to any remaining
isolated groups. Use the tag as $beta_l$ on
the entire tagged set. Take
$
           b_l=plus.minus frac(beta_l^(3/2),sqrt(u_l)),
                          quad abs(d_l)<n^(-A).
$
The magnitudes at actual sites satisfy the
bounds of page two. The graph consists exactly
of the indicated disjoint edges by the tag
spacing. These examples use $J=1$ and $b<=1$.
Indeed in runs of three the third group can
transfer one unit to the first.


#pagebreak()
= Redistributing the jets

Use weight two in the first coordinate and
five in the second, as in #pt. At the corner
of levels $l,r$ in the same or different
groups, impose jets through weight
$
          20 k_(l r), quad k_(l r)=k+1-10c_(l r) .            quad (5)
$
The pole denominator in the rational function
will remain unchanged. In particular
$abs(k_(l r)-k)<=101J$ and $k_(l r)>0$.

We claim that the interpolation lemma on page
seven of #pt remains valid with (5) in place
of $4s$, including when the two normalized
groups and weights are exactly reversed,
provided the three reverse corners satisfy
$
                       sum_"reverse" c_(l r)>=1               quad (6)
$
in the reversal case. We keep degree $3s-1$
in the plane and bidegree $(3s-1,3s-1)$ on
the product.

For clarity, in the plane use the monic
chart on quadratics $A(v)$ at the normalized
positions of one group. At a corner with
evaluations $A_l=A_r=0$ use
$
                   x=A_l, quad y=A_r-(beta_r/beta_l) A_l .
$
For two groups with normalized positions
$v_(g i),v_(h j)$ use coordinates
$
         x=U-v_(g i), quad
           y=V-v_(h j)+(alpha_(h j)/alpha_(g i))x
$
on $PP^1 times PP^1$ near each corner.
The weights here may be any positive numbers.
Exact reversal means $t_g+t_h=1$ and
$alpha_(g i)=alpha_(h,2-i)$ for all three $i$.
Only then is (6) needed for the surjectivity
claim. We establish the norm bounds separately.

#pagebreak()
= Intersection inequalities

Use the four point blowups of pages eight
through fifteen of #pt at each corner with
total exceptional transforms $E_1,...,E_4$.
Write $H$ for the pullback of a line or
$(1,1)$, as appropriate. Put
$
 B=4E_1+4E_2+2E_3+2E_4, quad
   C=6E_1+4E_2+2E_3+E_4, quad D_*=15H-sum B.
$
The analysis there gives
$D_* dot R'>=h/40$ for strict transforms of
irreducible curves of degree or bidegree sum
$h$, with just one possible exception. It is
the line $U+V=1$ in the exact reversal case
on the product. There the intersection is zero.
Use the divisor
$
       L'=k D_*+a H-sum(C+(1-10 c_(l r))B)
$
with $a=2$ in the plane and $a=1$ on the
product, summing over the corners.

Away from the exceptional case the last sum
costs at most
$
                        3(13+1010J) h < k h/40.
$
Indeed the multiplicities at the four centers
are each at most the first multiplicity at
that corner. These first multiplicities sum
to at most $3h$, including coordinate lines,
by the line intersections there.

In the exceptional case the line has
multiplicities $(1,1,1,0)$ at each reverse
corner by blowing up its coordinate axis.
Its intersection with $L'$ is
$
        2-3 dot 12-10sum_("reverse")(1-10 c_(l r))
                                      >=36
$
by (6). This is why an aggregate condition
on the edges suffices. On strict exceptional
curves over each point the degrees are
$2,1,1,2k_(l r)+1$ as on page fourteen there.

#pagebreak()
= The right inverse

The square of $L'$ is positive. Indeed it
is at least
$
 (15k+a)^2 H^2-r ((4j+6)^2+(4j+4)^2
                          +(2j+2)^2+(2j+1)^2)
$
with $j=k+101J$ and $(H^2,r)=(1,3)$ or
$(2,9)$. This is positive since
$j+2<=1.001k$. Thus $L'$ is nef and big.

By Kawamata–Viehweg vanishing (#kvan) on
the blown up surface $X$,
$
                       H^1(X,K_X+L')=0 .
$
As on page fifteen of #pt, here $K_X+L'$
is $(3s-1)H$ minus the sum of
$
 (4k'+5)E_1+(4k'+3)E_2+(2k'+1)E_3+2k' E_4
$
with $k'=k_(l r)$ at that corner. The last
exceptional coefficient is $20k'+17$.
Pushing down to an ideal on the original
surface, the Leray injection and the ideal
exact sequence give arbitrary restrictions
through the weights in (5).

At groups with untested levels use the free
choices of weights on page fifteen of #rt.
As there, every comparison involving an
untested group has a reverse slope differing
from one by at least $1/P_0$. For tested
groups off the graph we have the separation
in (1), and on the graph (6) holds by (2).
Thus in all cases the fixed jet maps have
right inverses bounded by $P_0$. This follows
from the compact semialgebraic argument on
page fifteen of #pt for the finitely many
possible integer data. For (6) take the full
compact parameter set with the stated size
and gap bounds, including exact reversal.
For other data include the lower bound on
the reverse discrepancy in the compact set.

#pagebreak()
= The rational function

Use (11) on page sixteen of #rt with one
unscaled polynomial per term and orders (5)
in the jet conditions. More explicitly, for
$
    R(v)=(v-z)(v-w), quad T_(g)(z)=frac(z-c_g,h_g), quad
           M_(g)(U)=product_i (U-v_(g i))^s ,
$
use terms
$
         frac(P_(g h)(T_(g)(z),T_(h)(w)),
                      M_(g)(T_(g)(z)) M_(h)(T_(h)(w)))
$
of numerator bidegree at most $(3s-1,3s-1)$.
Sum over both assignments for $g<h$ and use
one symmetric term for $g=h$. Add one to
this sum to obtain $cal(B)$.

Require zero jets on clearing the denominators
of the indicated term at each contact. Use
the exact second coordinate of page six of
#rt corresponding to $R(u_r)=(beta_r/beta_l)R(u_l)$.
Between groups this differs from the linear
one on page six here by $O(P_0 rho)$ in every
fixed jet. Within one group the monic chart
gives the same weighted ideal by page seventeen
there. All other terms at that contact have
at least one inactive variable of modulus at
least $1/(P_0 rho)$, contributing $O(P_0 rho)$
after clearing, including in the jets.

Thus the simultaneous inverse and the moving
input construction on pages seventeen through
nineteen there give coefficients bounded by
$P_0$ on inverse polynomial input disks. Indeed
the perturbation of the direct sum costs
$P_0 rho$ in maximum norms with at most $O(n^2)$
blocks. This uses only the just proved right
inverse and fixed orders. Use $K>D$ for the
large even part exclusion and move prescribed
weights by the same holomorphic powers as
there. In particular the denominators of
$cal(B)$ stay nonzero on the selected region
specified next.

#pagebreak()
= A variable order of decay

Use pages sixteen through nineteen of #pt for
the equations, the small-distance geometry
and the selection. Thus
$
    R(v)=v^2+(1-2Y)v+D, quad Q(T)=R(T^2)-2X T, \
    r_T^2=Q(T)!=0, quad
                sum_T frac(q'_T,r_T^3)(1,T,T^2)=0
$
at the varying strengths there, with $D$
here a position coordinate. Write
$
   S=max(1,abs(X),abs(Y),abs(D)), quad
   d=min_T abs(Q(T))/S, quad u=abs(X)/S .
$
The selected region has $u<=2eta$, $d>=tau_c/2$
and agreement of radical signs at each complete
level. Use $tau_c=n^(-F_c N)$ and $eta=n^(-G N)$
as there. Take the large fixed exponents in
the same order, with $G$ sufficiently large
after $F_c$.

Pages twenty and twenty-one of #rt give
$
         abs(cal(B))>=1/2 quad "at physical positions", \
         abs(cal(B))<=P d^(-2s) quad "on selected lifts".
$
At a real ratio contact of two grouped levels
$l,r$ with active even parts small use the
modified version of the last estimate there,
$
                abs(cal(B))<=P d^(10+1/2-100 c_(l r)) .        quad (7)
$
Indeed the first coordinate is $O(P d)$ and
the second $O(P d^(5/2))$ with the varying
weights. By (5) the cleared function has
order at least $10 k_(l r)+1/2$ in $d$ by
Taylor expansion on the local disks. The
denominator costs $P d^(-2s)$. This proves
(7), which can allow a pole when $c_(l r)>0$.
These estimates apply for $d<=2tau$ with
$tau=n^(-F)$ as there and $F$ sufficiently
large for all the fixed orders and margins.


#pagebreak()
= The additional factors

At a marked pair $l,r$ take $s_l,s_r$ to be
the radicals at the sites with *positive*
parameters. Put
$
  A_l=sqrt(u_l) b_l, quad
     w_(l r)=-sqrt(beta_r/beta_l), quad
     w'_(l r)=w_(l r) (frac(A'_r A_l,A_r A'_l))^(1/3)
$
using the power near one and the deformed
odd parts in $A'$. By the sign condition this
is the continuation of the real cube root of
$-A_r/A_l$. Require
$abs(w'_(l r)/w_(l r)-1)<=1/n$ throughout
the input disks, costing fixed powers.

On selected lifts form the nonnegative product
$
 W= product_l abs(R(u_l))^(a_l^*)
        product_"marked" (
         frac(abs(s_r-w'_(l r) s_l),
                (1+abs(w_(l r)))sqrt(abs(s_l s_r)))
                                      )^(4 p_(l r)^*) .       quad (8)
$
It has subharmonic logarithm along holomorphic
solution disks. Indeed all denominators are
nonzero by selection and the constants involving
moduli of $w$ use only the original input.

At a real ratio contact of a marked pair as
in (7) we have
$
             abs(s_r-w'_(l r) s_l)<=P sqrt(S) d^2.            quad (9)
$
In fact the ratio of the radicals differs
from $w'_(l r)$ by $O(P d^(3/2))$ by page
nineteen of #pt, with reciprocal ordering if
necessary. The small corrections of the
radicals from $X$ cost $O(P eta/tau_c)$
in this ratio. Require this to be at most
$d^(3/2)$ by taking $G$ large. Finally
$abs(s_l)<=P sqrt(S d)$ by the quartet bound.

#pagebreak()
= Logarithmic variation

Set $v_l=abs(R(u_l))/S$ on selected lifts.
For a sufficiently large fixed $H$, outside
the two active levels of a small quartet all
$v_l$ are at least $n^(-H)$. Also we can
take this bound for all levels away from
small quartets and at physical solutions.
Here the small-quartet range can start at
the fixed threshold of page seventeen of #pt.
At such a quartet in the selected region
the active $v_l$ are between $d/2$ and $P d$.

Clip $log v_l$ from below at $-H log n$.
The resulting list has total variation
$O(log n)$ since each modulus threshold for
$R$ has at most four crossings and $v_l$ has
an absolute upper bound. Thus the first
product of (8) using the clipped moduli in
place of $v_l$ is between $n^(-O(b))$ and
$n^(O(b))$. This follows by summation by
parts, the zero sum of the $a_l^*$ and the
prefix bound. The factors $S$ have canceled.

Write $h_l=abs(s_l)/sqrt(S)$ at marked levels.
After dividing by the common scale the
individual base in the second product is at
most
$
          (1+1/n) frac(max(h_l,h_r),sqrt(h_l h_r)).
$
At physical solutions it is at least
$min(h_l,h_r)/sqrt(h_l h_r)$ by the negative
choice of $w_(l r)$. The $log h_l$ differ from
$(log v_l)/2$ by $O(eta/tau_c)$, negligible
even summed with the multiplicities by the
choice of $G$. The sum of absolute differences
of the clipped logarithms over marked pairs,
with multiplicities $p_(l r)^*$, is at most
$b$ times the total variation by the crossing
bound. Also $sum p_(l r)^*<=J n$ over pairs.
In particular at physical solutions on this
part,
$
                          W>=n^(-O(1+b)).
$

#pagebreak()
= Restoring the small moduli

Near a small quartet of levels $l,r$, undoing
the clipping in the first product of (8)
costs at most a factor
$
                          P d^(a_l^*+a_r^*).
$
In the second product use the clipped upper
bounds on the maxima in the numerators.
Each appearance of a level $l$ in a marked
pair costs $P d^(-1/4)$ in the base from
undoing the clipping in the denominator.
This uses $h_l$ comparable with $sqrt(d)$
up to fixed powers. There are boundedly many
appearances at each active level. At a real
ratio contact of $l,r$ in a marked pair use
(9) as well. This gives a further factor
$P d^2$ in that base, since the clipped
maximum is at least an inverse polynomial.

Combining these bounds, throughout the
selected region
$
                   W<= n^(O(1+b)) d^(-4J) ,
$
and at every real ratio contact as in (7),
$
                   W<= n^(O(1+b)) d^(c_(l r)) .              quad (10)
$
The coarse estimate at other points uses
$a_l^*+a_r^*-m_l^*-m_r^*>=-4J$. Both estimates
absorb constants from the absolute upper
bound on $d$. In particular the powers of $n$
are independent of the lower distance cutoffs.

Use the product $Z=abs(cal(B)) W^100$. Its
logarithm is subharmonic on solution disks
in the selected region. The estimates are
$
 Z &>=n^(-O(1+b)) quad "at physical solutions", \
 Z &<=n^(O(1+b)) d^(-2s-400J) quad "in general", \
 Z &<=n^(O(1+b)) d^(10+1/2) quad "in the case of (7)" .
$
The last line uses the exact cancellation
of the $c_(l r)$ exponents in (7) and (10).

#pagebreak()
= Transfer to the count

Use pages thirty-two through thirty-nine of
#pt with its multiplier (24) replaced by
$
    B=n^(C_2 N) Z
          product_(l in E) abs(Q(sqrt(u_l))/R_0)^(100s),
             quad R_0=(product_T abs(Q(T)))^(1/n).
$
By the preceding bounds and the physical
lower bound on $d$, take $C_2$ large for
$B>=1$ on physical solutions in the selected
region. On solution lifts the cycle product
$Y_0$ there is at most $P d^(-2)$ and
$R_0/S>=d^(4/n)/P$.

The cuts on page thirty-three there still
apply. At a quartet meeting $E$ we have
$
       B Y_0<=n^(O(N)) d^(100s-2s-400J-2-1/2)
$
since $400s abs(E)/n<1/2$. At a real ratio
contact of (7) we have
$
       B Y_0<=n^(O(N)) d^(10+1/2-2-1/2).
$
Thus both products are small near $tau_c$
for large $F_c$. The absent collar and
the nonreal graph estimates concern only
the geometry and strengths and are unchanged.
Above the cuts $B<=n^(O(N))$ by $d>=tau_c$
and the same product bounds.

Consequently the logarithmic inner weight,
the interface, the area error and the final
averaging proof there give (4) with our $N$.
In the angular case the mesh condition uses
this larger $N$ as specified on page four.
In the first quartet case no angular degree
is used. The bound on $abs(E)$ is required
only for the product loss already checked.
The site-plane and exact-opposition estimates
remain those of #pt.

#pagebreak()
= Limits of the allocation

The graph in (1) uses a fixed inverse
polynomial threshold chosen before $B_0$.
Thus many pairs which already pass the
finer projective test of #rt may have to
be included in the present graph. The degree
requirements in the proof of that finer test
differ from (5).

The allocation gives no general solution for
large collections of matches. For example if
the graph is a perfect matching of all groups
and every reverse corner has opposite odd
signs, all $p_(g h)$ must vanish. Summing
(2) over those edges contradicts the zero
sum of the $a_g$. These data occur in the
first construction on page five by reversing
all odd signs in the second group of each
pair relative to its partner in reverse order.

Even allowing all signs favorable for marking
does not give an allocation on a regular graph
of degree at least four. If the degree is $d$,
summing the left sides in (2) gives
$
               (8-2d) sum_"edges" p_(g h)<=0,
$
again impossible for a nonempty graph. For
example the groups in the first construction
can instead all have exactly the same tag,
giving a complete graph. Neither failure
asserts a lower bound on the number of
physical equilibria.
