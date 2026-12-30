#set document(title: "Sharpness of the local site count in Coulomb packing")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let residue = link("maxwell-residue-packing.typ")[Near-linear packing by projected Coulomb moments]

= Sharpness of the local site count

The proof of #residue assigns a site count $M_g$ to each occupied
region. We show that the two logarithms in its estimate
$
     sum_g M_g <= C N log^2(2N)
$
can both occur for actual equilibria of a single configuration.
Even positive charges on a line suffice. The selected balls in
our first example have total packing cost of order $N$.

== Groups and exclusions

For $N$ distinct sites with positive charges in $RR^3$, write
$
  d_i=norm(x-p_i), quad d=min_i d_i, quad
  V=sum_i frac(q_i,d_i), quad S=sum_i frac(q_i,d_i^3),   F=-nabla V, quad L=sqrt(V/S), quad sigma=d/L .
$
Select disjoint open balls of radii $0<r_x<=d(x)/2$ at roots of $F$
with $sigma>=1/N$. Choose the dyadic scale $s=2^k<=L<2s$ and
a representative $p$ within $2s$ of a nearest site. The group is
$g=(k,p)$. For fixed $H>=10$ put
$
     P_g= {p_i : norm(p_i-p)<H s}.
$
In the cited proof $H=2^15$, and one deletes a maximum number of
members of $P_g$ in a closed ball of radius $2^(-60)N^(-5)s$.
The number left is $M_g$. We use the same notation for the
number left under the other exclusions below.

*Theorem.* Fix an integer $b>=2$. Even after deleting
up to $b-1$ arbitrary clusters, each of diameter at most
$2 dot 2^(-60)N^(-5)s$, there are examples for unbounded $N$ with
$
      sum_g M_g >= c_b N log^2(2N). quad (1)
$
This holds for every choice of representatives as above. A second
example permits each cluster to have diameter up to $C sigma^4 d$
for any fixed $C$, using the actual parameters at the root.

#pagebreak()
= A tree of collinear charges

Fix a large integer $m$ and put $t=floor(m/8)$. Use a complete
$b$-ary tree of height $m$, with one unit charge per leaf. At each
internal node add $t$ sites and optionally one more site. Take
$theta=0$ for the first example and $theta=1$ for the second, using
this choice at every node. The final site count is
$
       N=b^m+(t+theta) frac(b^m-1,b-1) asymp_b m b^m .
$
Use a common oriented axis. In coordinates local to a node let
$Delta$ be its child spacing. Place its $b$ child arrays with
left endpoints $0,Delta,dots,(b-1)Delta$. Write $M$ for the
combined charge of these arrays. Place sites to the right at
$
    R_j=16^j b Delta, quad M_j=2^(j-1) M, quad 1<=j<=t ,
$
where $M_j$ is the charge at $R_j$. Thus the earlier sites of
this node, including its children, have total charge $M_j$.

In the second example add a distant site at $T$ with charge $W T$,
where
$
       W=frac(N M,b Delta), quad T=frac(4000 N R_t^2,b Delta).
$
Its purpose is to increase the potential with very little effect
on the field. Its charge is $4000 N^2 16^(2t) M$, independent of
$Delta$. In particular all charges and the final total $Q$ can
be computed before choosing any spacings.

Start with spacing one at the bottom internal nodes. Multiply
the spacing by a common factor $Z$ at each successive height.
Choose $Z$ so large that at every internal node
$
     T < Z Delta/4, quad 4000 (Q+N) R_t < Z Delta ,
$
using the formula for $T$ even when $theta=0$. Both ratios to
$Delta$ are fixed. Each child array lies in the first quarter of
its spacing interval. All sites are distinct. For a node other than
the top node, every site outside its subtree is at least
$Z Delta/2$ from the interval $[0,R_t]$, by the separation at
the first common ancestor.

#pagebreak()
= A regular root for every added site at $R_j$

Write $R=R_j$ and $U=M_j$ at one node. The earlier sites lie in
$[0,R/16]$. On $[R/4,3R/4]$ the later sites at $R_(j+l)$
contribute to $V$, the absolute field sum and $S$, respectively,
at most
$
    frac(U,R^a) sum_(l>=1) frac(2^l,(16^l-3/4)^a),
      quad a=1,2,3 .
$
The dimensionless sums are below $0.16,0.01,0.001$, respectively,
by $16^l-3/4>0.95 dot 16^l$. The sites outside this subtree
contribute at most $U/(1000R^a)$ in each case by the choice of $Z$
and $U>=1$. In the second example the site at $T$ contributes
between $W$ and $2 W$ to $V$, and at most
$4W/T=M/(1000R_t^2)$ to the field magnitude. Its contribution
to $S$ is at most $M/(1000R_t^3)$.

At $R/4$ the earlier sites contribute at least $16 U/R^2$ to
the rightward component and the site at $R$ contributes
$-(16/9) U/R^2$. At $3R/4$ their combined contribution is at
most $((16/11)^2-16) U/R^2$. Thus there is an axial root $x$
between these points. Throughout the interval the axial derivative
is $-2S$, and the two transverse eigenvalues are $S$. In particular
the root is unique there and nondegenerate.

At this root the nearest distance lies between $frac(3R,16)$ and $R/2$.
Use $W=N M/(b Delta)$ in both examples. Then
$
  4+theta z_j <= frac(V R,U) <= 10+2 theta z_j, quad
  16 <= frac(S R^3,U) <= 220, quad z_j=frac(W R,U)=2N dot 8^j .
$
For the lower estimates use $y^(-a)+(1-y)^(-a)>=2^(a+1)$ at
$y=x/R$, $a=1,3$, since every earlier site is at distance at
most $x$. For the upper estimates their distances are at least
$frac(3R,16)$ and the site at $R$ is at least $R/4$ away. Add the
bounds above, giving in particular
$ (16/3)^3+64+0.01<220. $

#pagebreak()
= Occupied scales and separated descendants

When $theta=0$ the bounds imply
$
      frac(3R,16)<=d<=L<=R, quad sigma>=3/16.
$
When $theta=1$, use $z_j=2N dot 8^j$ to obtain
$
 R sqrt(frac(N 8^j,110)) <= L <= R sqrt(N 8^j), quad
 frac(3,16 sqrt(N 8^j)) <= sigma <= frac(6,sqrt(N 8^j)).
$
Thus $sigma>=1/N$ for large $m$, since $8^j<=N^(3/8)$.
In either example $L$ increases by a factor greater than two
from each selected root to the next at the same node.
Select radius $r_x=R/32$ at every such root. These radii are
allowed. Their axial projections lie inside $[frac(7R,32),frac(25R,32)]$,
so they are disjoint within the node and avoid its child arrays,
including all the balls selected in those children. The same
interval check at common ancestors proves disjointness throughout.

Each selected root gives a distinct group. An ancestor scale is
strictly larger than any descendant scale since $L>=frac(3R,16)$
at the ancestor and $L<=N R_t$ at a descendant. For incomparable
nodes use their first common ancestor. If its spacing is $Delta'$
the two roots are at least $Delta'/2$ apart and both have
$L<Delta'/4000$ by the choice of $Z$. A common representative
would place them within $8s$ of one another, which is impossible.

All $b$ child arrays lie in $P_g$. Since $R/4<=x<=3R/4$ and
the earlier sites lie in $[0,R/16]$, we have
$d>=min(x-R/16,R-x)>=x/3$. Every child site is within $x<=3d<6s$
of the root, and $norm(x-p)<4s$. Different child arrays have separation at least
$3 Delta/4$. For the prescribed uniform diameter we have
$
   2 dot 2^(-60) N^(-5)s <= 2^(-59) N^(-4) 16^t b Delta
       =o(Delta)
$
since $16^t<=N^(1/2)$. In the second example even
$C sigma^4 d <= C' b Delta/(N^2 4^j)=o(Delta)$.
Thus each admissible cluster meets at most one child array.

#pagebreak()
= Summation and the role of the precision

At depth $i$ from the top there are $b^i$ internal nodes,
each with $b$ children of height $m-i-1$. For $0<=i<m/2$
each child contains at least
$
        t b^(m-i-2)
$
sites, just counting the $t$ sites per bottom internal node.
At least one whole child survives the exclusions in every group.
There are $t$ groups per node. Thus the site count is at least
$floor(m/2)t^2 b^(m-2)$. This proves (1), since $t asymp m$
and $log N asymp_b m$.

In particular the prescription $K_g=(M_g+Lambda)Lambda$,
$Lambda=log(2N)$, can sum to order $N Lambda^3$. In the second
example, $log(1/sigma)>=c log N$ for large $N$. The projected
moment estimate (6) in the companion note permits a cluster of
diameter $2^(-53) sigma^4 d$. Using that full diameter and
$log(1/sigma)$ in place of a uniform $Lambda$ therefore still
leaves this lower bound on the prescribed precision. Even the
sites in the surviving child lie within $4L$ of the root, inside
the counting radius of that estimate.

== Actual field size and packing cost

Along the axis from $x$ to $x+r_x/8$ we have $S>=16 U/R^3$
by the same lower estimate, since the segment lies between the
earlier sites and $R$. Integrating the axial derivative gives
$
 frac(d,V) sup_(B(x,r_x/4)) norm(F)
     >= frac(d U,8 V R^2)
     >= frac(3,128(10+2 theta z_j)).
$
Thus the logarithm of the inverse normalized field size is bounded
above by $O(log N)$, even with the extra distant sites.

The first example has $t (b^m-1)/(b-1) asymp N$ balls, each with
$(r_x/L)^2>=1/1024$. In the second example their combined cost
is $O(1/m)$ by summing $O(1/(N 8^j))$ per node over $j$ and
using $O(N/m)$ nodes. Neither example forces a logarithmic loss
in the underlying packing bound or in the best approximation.

#pagebreak()
= Dependence on the cluster radius

For the first example consider a uniform parameter $0<h<=1/(64b)$,
possibly depending on $N$. Remove up to $b-1$ clusters of diameter
at most $2h s$. The separation argument still applies for
$
  1<=j<=J_0=min(t, floor(log_(16)(1/(4b h)))) .
$
Indeed $2h s<=2h R_j<=Delta/2$ at these levels. Replace one of
the factors $t$ in the lower bound on page five by $J_0$.
This gives
$
    sum_g M_g >= c_b N log N min(log N,log(1/h)).
$
In particular both logarithms survive every fixed polynomial
shrinkage $h=N^(-gamma)$, $gamma>0$, with constants depending
on $b,gamma$. With a sufficiently small fixed radius fraction
there is still a logarithm from the depth of the tree.

== Matching upper bounds and Lean scope

For the upper bound use representatives in the nested nets of the
companion note. Remove one largest cluster as on page one, using
a closed ball of radius $h s$ centered at a member of $P_g$.
For any finite set of marked net points, $0<h<=H$ and integer
$J>=0$ with $8H<=h 2^J$, one has
$
     sum_g M_g <= 3(4H+1)^3 J N log N .
$
Choosing $J=ceil(log_(2)(8H/h))$ matches the displayed lower bound
up to constants when $log(1/h)=O(log N)$ and $H$ is fixed.

#let lean(file, names) = link("../proofs/Max/Hypotheses/PolyMax/Packing/Entropy" + file + ".lean", raw(names))
The Lean proof follows (12) and (13) in #residue.
#lean("/Local", "Entropy.local_count") proves the buffered estimate
with factor three. #lean("/Sum", "Entropy.total") sums it over any
finite family in a metric space under a per-scale overlap bound.
For space, #lean("", "Net.entropy") uses disjoint balls of radius
$s/2$ in a ball of radius $(2H+1/2)s$ to bound that overlap.
#lean("", "Net.entropy_residue") substitutes the radii of page one
with $J<=79+5 log_2 N$. These are upper bounds for the count.
The Coulomb examples and lower bounds in this note are paper proofs.
