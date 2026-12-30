#set document(title: "All charge signs on triples of reflected levels")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let cl = link("maxwell-folded-clusters.typ")[clusters of contacts]
#let fc = link("maxwell-folded-curves.typ")[common curves]
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pa = link("maxwell-pivot-area.typ")[largest minor estimate]
#let pl = link("maxwell-parabolic-loop.typ")[the loop estimate]
#let ms = link("maxwell-mixed-strip.typ")[one protected pair]
#let rs = link("maxwell-reflected-strip.typ")[opposite charges]
#let pc = link("maxwell-plane-chart.typ")[plane chart]
#let kvan = link("https://www.math.stonybrook.edu/~roblaz/Reprints/Lazarsfeld.PCMI.Short.Course.MI.pdf#page=10")[Lazarsfeld, Theorem 2.2]
#let rr = math.cal("R")
#let av = math.op("Avg")

= All charge signs on triples of levels

Put $n$ real charges on the parabola at
$p_T=(T,T^2,0)$ with $0<abs(T)<=1$.
A level $u$ gives the two parameters
$T=plus.minus sqrt(u)$. Form groups of three
levels each. For example take $n=6m$ and
the $m$ groups
$
    u_(i a)=c_i+n^(-B) a, quad
    a in {0,1/3,1}, quad 1<=i<=m .
$
Allow any $c_i$ in $[1/4,3/4]$ with gaps at
least $n^(-A)$ and any charges
$
                       n^(-A)<=abs(q_T)<=1
$
for fixed $A>=1$. Take $B$ sufficiently large
depending only on $A$. Assume that every four
distinct signed parameters have sum of
modulus greater than $n^(-L)$ unless they are
two complete levels, with $L>B$ fixed.

*Theorem 1.* For sufficiently large $n$, the
number of isolated real off-site equilibria
$
             sum_T q_T frac(x-p_T,norm(x-p_T)^3)=0
$
in all of space is
$
                          n^(O_(A,B,L)(1)).                    quad (1)
$
It counts all equilibria unless every level
has exactly opposite charges. In particular
there is no lower bound on a nonzero sum
within a level, even when all the charges
are near the exception.

We allow all the sites to belong to complete
levels, with a quadratic number of four-site
circles. Neither of the end levels has to be
isolated from its neighbors.

#pagebreak()
= Two interpolation problems

We extend the square interpolation argument
in #cl. There, even for very small pair sums,
a pair of groups could require a condition
on the odd strengths. A line through two
corners of a square can obstruct interpolation.

Here each group has three levels. For the
nine contacts between two groups, the only
analogous obstruction will be an affine map
matching the groups in reverse order with
prescribed slopes. The relative spacings in
the example prevent such a map independently
of the charges. The proof uses regular terms
of logarithmic derivatives and a finite list
of integer matrices.

At the three contacts inside one group the
interpolation is instead on a projective
plane. The odd cardinality rules out equality
in a degree estimate by the geometry of #fc.

These arguments concern a real cube root in
the local equations on complex lifts. For the
two nonreal roots we give a different estimate,
uniform in the amplitude of the even parts of
the charges. Between two groups we have four
nearby exterior levels. If their odd strengths
are all very small, three complex moments of
the even strengths suffice. This uses reality
of the original charges.

All results are on paper. We retain polynomial
margins on individual nonzero charges, as
well as the quartet and spacing conditions.
The proof will also allow incomplete levels
and a cost for extra levels.

#pagebreak()
= The geometric assumptions

Fix $A>=1$. Use $n$ distinct signed parameters
as on page one. A level now contains one or
both signs and is *complete* if it contains
both. Select disjoint triples of levels
$
   u_(g i)=c_g+h_g v_(g i), quad
  (v_(g 0),v_(g 1),v_(g 2))=(0,t_g,1), \
         h_g=rho e_g, quad n^(-L)<=rho<=n^(-B_0).
$
Here $B_0$ is sufficiently large depending
only on $A$ and $L>=B_0$ is fixed. Assume

- $n^(-A)<=abs(q_T)<=1$ at every actual site,
  and every level is at least $n^(-A)$,
- distinct levels have gap at least $n^(-A)$
  unless they lie in a common triple,
- $t_g,1-t_g,e_g,1/e_g>=n^(-A)$,
- for distinct groups $g,h$,
  $
                       abs(1-t_g-t_h)>=n^(-A).                 quad (2)
  $

Let $E$ consist of the complete levels outside
the triples and put $N=1+abs(E)$. Assume
$N<=c_* n$ for a sufficiently small absolute
constant. Singletons outside the triples are
free of this cost.

The list of parameters after completing all
levels has gaps at least $n^(-L-2A-2)$.
We write $P_0$ for changing polynomial bounds
in $n$ with powers depending only on $A$,
and $P$ for such bounds using $A,L$. In
particular the choices of $B_0$ will use only
$P_0$, including when the widths $h_g$ differ
by polynomial factors.

#pagebreak()
= The general estimate

Test every quartet $I$ of actual parameters
with
$
                 abs(sum_(T in I) T)<=n^(-L).
$
Use either of the following assumptions.

+ Every tested quartet consists of two
  complete levels. Put $delta=1$.
+ Let $h_*$ be the largest gap in the ordered
  list of $arccos T$ including $0,pi$.
  Take $C N h_* log n<=delta<=1$, with $C$
  sufficiently large in terms of $A,L$.
  On every other type of tested quartet require
  $
        min_(epsilon in {plus.minus 1}^I)
           abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta .
  $

*Theorem 2.* For sufficiently large $n$ depending
only on $A,L$, the number of isolated real
equilibria is at most
$
                        n^(O_(A,L)(N/delta)) .                 quad (3)
$
It counts all roots unless every level is
complete with opposite charges. Outside this
exception the off-plane count includes local
complex multiplicities on positive lifts.
Thus (3) is subexponential when
$N log n=o(n delta)$.

Theorem 1 follows, increasing $A$ by a fixed
amount for the gaps between groups and taking
$B$ large for that increased power. Condition
(2) is purely geometric. A variant on the
next page allows reversed shapes unless the
odd strengths have matching ratios.

In the proof it will be important that each
triple is *small compared with gaps to other
groups*, with a power separation. The geometry
can otherwise vary freely from group to group.

#pagebreak()
= Odd strengths and the variant

For each level $u_l$ write $a_l=sqrt(u_l)$,
with $l$ denoting a single level index. Use
$0$ for an absent charge when writing
$
             q_(l,plus.minus)=d_l plus.minus b_l, quad
                 A_l=a_l b_l .
$
The letters $v_(g i)$ with two indices on
page three are *normalized positions* within
a triple. Below we use $a_i,b_j$ locally for
two lists of normalized positions when the
meaning is explicit.

For every level in a triple with
$abs(b_l)>=n^(-A)/2$, put
$
                    beta_l=abs(A_l)^(2/3).
$
Use $beta_l=1$ at all other levels of triples.
Thus $beta_l$ and its reciprocal have bounds
$P_0$. For a triple put
$
                     alpha_(g i)=beta_(g i)/e_g .
$

*Variant.* In place of (2) it suffices for
each $g,h$ to have
$
 max(abs(1-t_g-t_h),
      max_(0<=i<=2) abs(frac(alpha_(h,2-i),alpha_(g i))-1))
                                                  >=n^(-A).    quad (4)
$
Use this condition for both orders, or
weaken the threshold by increasing the fixed
power for the reciprocal order. We use the
weights $alpha$ only in the interpolation
between groups. An assignment of one to a
small odd strength need not give its actual
contact slope. At that level the even charge
is large enough to exclude the relevant
contact entirely.

#pagebreak()
= Checking the first example

The quartet condition on page one is attainable
even with the same width and relative spacing
in every group. For instance take $A>=5$,
$L=B+10$ and independent uniform centers
$c_i$ in $[1/4,3/4]$. Their gaps are at least
$n^(-A)$ except on a set of probability
$O(n^(2-A))$.

For each unintended quartet, cancel any
complete levels in its sum. If one triple
occurs with a nonzero net number of signs,
the derivative of the sum in its center has
modulus bounded below by a positive absolute
constant for large $n$. This follows by
replacing the up to four derivatives by
$plus.minus 1/(2sqrt(c_i))$ with error
$O(n^(-B))$. Its bad probability is $O(n^(-L))$
by conditioning on the other centers.

Otherwise each participating triple after
cancellation supplies two opposite signs
from different levels. Indeed only three
distinct levels are available in it. In one
such triple the derivative in that center is
a difference of two reciprocal square roots
divided by two, of modulus at least
$c n^(-B)$ for an absolute $c>0$, with fixed
sign. The bad probability is $O(n^(B-L))$.

A union bound over at most $n^4$ quartets
proves the claim. In particular the estimates
allow the same list of odd strengths in
every triple.
No genericity condition on the strengths
is hidden in choosing positions.


#pagebreak()
= The two jet maps

Fix $k=1000$ and $s=5k$. By the weighted jet
of a function in $x,y$ at the origin we mean
the list
$
                 [x^p y^q] f, quad 2p+5q<=4s .
$
We use two linear maps to such lists.

*One triple.* On the projective plane of
quadratics $R$ with evaluations $R_i=R(a_i)$
at $a=(0,t,1)$ use forms of degree $3s-1$.
At each of the three points $R_i=R_j=0$,
$i<j$, take the monic chart and
$
              x=R_i, quad y=R_j-beta_j R_i/beta_i .
$

*Two triples.* On $PP^1 times PP^1$ with
affine coordinates $U,V$ use forms of
bidegree $(3s-1,3s-1)$. Take the nine points
$(a_i,b_j)$, where
$
           a=(0,t,1), quad b=(0,u,1), quad
                    0<t,u<1 .
$
Use positive weights $alpha_i,gamma_j$ on
the two lists, respectively. Put
$
       x=U-a_i, quad y=V-b_j+frac(gamma_j,alpha_i)x .
$
Exclude the simultaneous equalities
$
         t+u=1, quad gamma_(2-i)=alpha_i
                            quad (i=0,1,2).                    quad (5)
$

*Interpolation lemma.* Each map to all
indicated jets is onto. Under the margins
on pages three and five, with $gamma$ the
second list of $alpha$ there, a right inverse
has norm at most $P_0$ in coefficient maximum
norms. In the one-triple case the $beta_i$
are positive as on page five.

In (5) the second map fails. Restriction to
$V=1-U$ has degree at most $6s-2$, while at
three points the jets would prescribe all
coefficients through order $2s$ on this line.

#pagebreak()
= The surface calculation

Use the four successive blowups of page
thirty-four of #cl at each point. For clarity
their centers are the origins in
$
        (x,y), quad (x,y/x), quad (x,y/x^2),
             quad (z,x/z), quad z=y/x^2 .
$
Write $E_1,...,E_4$ for total transforms of
the exceptional curves over a point. Their
intersection matrix is $-I$. The four strict
transforms have classes
$
  E_1-E_2, quad E_2-E_3-E_4, quad E_3-E_4, quad E_4 .
$
Along $E_4$ the order reads the weight since
in the final chart $x=z^2 v$, $y=z^5 v^2$
and different monomials of one weight have
different powers of $v$.

Use $J$ for the pullback of a line in the
plane case and of $(1,1)$ in the product
case. Consider
$
         D_*=15J-sum_("points")
                                 (4E_1+4E_2+2E_3+2E_4).
$
For an irreducible curve $C$ downstairs let
$h$ be its degree or the sum of its bidegrees.
Write $m,n',p,q$ for its multiplicities at
the centers over a point. Intersecting the
strict transform $C'$ with the four strict
exceptional curves gives
$
             m>=n'>=p+q, quad p>=q>=0 .
$
Consequently
$
            D_* dot C'>=15h-10 sum m.                         quad (6)
$
The sums here and below run over all three
or nine points. We show that the left side
is strictly positive.

#pagebreak()
= Consequences of equality

In the plane use the lines $R_i=0$, and in
the product use the vertical and horizontal
lines of the grid. For any such line $m=1$
at its meetings and the other multiplicities
are zero by the prescribed nonzero finite
slope. The left side of (6) is seven or three,
respectively.

For any other irreducible curve the sum of
intersections with these lines is $3h$.
Every point in our list lies on two lines,
so $2 sum m<=3h$. Equality for zero
intersection with $D_*$ requires
$
                  m=n'=p+q                                    quad (7)
$
at every point and every line intersection
at the listed points. Every branch there has
$y=O(abs(x)^(5/2))$. Indeed the inequalities
on multiplicities also hold branch by branch,
so equality passes to each branch. Its order
of $x$ is $m$ by agreement with the tangent.
After two blowups the multiplicity $p$ is
at least $m/2$ and is the lesser order of
$x,y/x^2$, which proves the assertion. Here
multiplicities in the branch argument are
those of the branch.

For one triple, this is exactly the situation
excluded by Theorem 2 of #fc on the three
real levels with weights $beta_i$. Each
meeting has slope $beta_j/beta_i$ with zero
quadratic coefficient and all intersections
are of this form. That theorem forces an even
number of levels, a contradiction.

For the two triples, if $C$ has bidegree
$(d_1,d_2)$ then its intersection numbers
with the two families are $3d_2,3d_1$.
Equality gives $d_1=d_2=d>=1$ and the matrix
$M=(M_(i j))$ of the $m$ at $(a_i,b_j)$ has
all row and column sums $d$.

#pagebreak()
= Regular terms on a grid

Let $f(U,V)$ be the affine equation of $C$.
In the equality case the restrictions along
$U=a_i$ and $V=b_j$ have full degree $d$.
Their roots are the grid entries with the
multiplicities in $M$. Write
$
 H_(i k)=frac(1,a_i-a_k), quad
                    K_(j l)=frac(1,b_j-b_l)
$
off the diagonals, and zero on them. We claim
there are constants $D_j,C_i$ with
$
 gamma_j sum_l M_(i l) K_(j l)
      &= D_j + sum_k H_(i k) alpha_k M_(k j), \
 alpha_i sum_k H_(i k) M_(k j)
      &= C_i + sum_l M_(i l) gamma_l K_(j l) .                 quad (8)
$

Indeed along $V=b_j$ the logarithmic derivative
$f_V/f$ has principal parts
$
              frac(alpha_k M_(k j),gamma_j (U-a_k))
$
by the negative slopes. The regular remainder
is constant by the degree bound. At $(a_i,b_j)$
the constant after removing the pole agrees
with that computed along $U=a_i$ after removing
$M_(i j)/(V-b_j)$. To see this use the local
factorization into a unit times the product of
$V-V_(l)(U)$ over Puiseux determinations, with
$
      V_l=b_j-frac(gamma_j,alpha_i)(U-a_i)
                                  +O(abs(U-a_i)^(5/2)).
$
Each branch contributes just the pole to
constant order in either calculation. The
unit contributes the same regular value. This
works also at a nonmeeting. The restriction
along $U=a_i$ gives the left sum after division
by $gamma_j$. This proves the first equation.
Interchange the lists to get the second.

#pagebreak()
= A small integer list

Subtract row zero from row two of the first
equation of (8). Since $H_(2 k)-H_(0 k)>0$
for all $k$, the left difference is positive
in every column. If
$
         (a,b,c)=M_(2,dot)-M_(0,dot),
$
the cases $j=0,2$ give $a+(1-u)c>0$ and
$-u a-c>0$ since $a+b+c=0$. Thus $a>0,c<0$.
Interchange lists as well. The resulting four
strict inequalities are
$
      min(M_(2 0),M_(0 2))>max(M_(0 0),M_(2 2)).              quad (9)
$

By the genus formula on the blown up product,
$
      sum(m^2+(n')^2+p^2+q^2- m-n'-p-q)
                              <=2(d-1)^2 .
$
Using (7) we obtain
$
      sum(5m^2+(m mod 2)-6m)<=4(d-1)^2 .
$
Here $m mod 2$ is zero or one, since the least
$p^2+q^2$ with $p+q=m$ is
$(m^2+(m mod 2))/2$. Also $sum m=3d$ and
$sum m^2>=d^2$ by Cauchy–Schwarz. It follows
that $d<=10$.

This leaves a particularly short list. In
the next table we record the first two entries
of the first row and then of the second row,
with indices starting at zero. All other
entries follow by using the row and column
sums. We use only the integer restrictions
already proved, so no real feasibility
calculation is involved in making the list.

#pagebreak()
= Exhaustion and repeated rows

#table(
  columns: (auto, 1fr), inset: 5pt,
  [Degree], [Possible four entries],
  [1], [#raw("0001")],
  [2], [#raw("0110")],
  [3], [#raw("0111")],
  [4], [#raw("0221   1111   1112")],
  [5], [#raw("1122   1212   1221")],
  [6], [#raw("1222")],
  [7], [#raw("1332   2222   2223")],
  [8], [#raw("2332")],
  [9 and 10], [None],
)

Here is a direct way to reproduce every entry.
For $d=1,...,10$ run through
$(a,b,c,e) in {0,...,d}^4$ and form
$
  mat(a,b,d-a-b;c,e,d-c-e;d-a-c,d-b-e,a+b+c+e-d).
$
Keep a tuple exactly when the minimum entry
is nonnegative, (9) holds, and the sum of
$5m^2+(m mod 2)-6m$ over the nine entries is
at most $4(d-1)^2$.

No two rows can be equal. Rows zero and two
are already different by (9). For two equal
adjacent rows, subtract their equations in
the first line of (8). The differences in
$H$ are positive at both row indices and
negative at the third. Thus the third row
would be a fixed positive multiple of the
common row, and the equal sums make all rows
identical. This strikes the first two entries
in each of the table rows of degrees four,
five and seven.

#pagebreak()
= The other matrices

Use $J_0$ for the matrix of ones, $I$ for the
identity and $P$ here for the permutation
matrix reversing order. The remaining matrices
are
$
      lambda J_0-I, quad lambda J_0+P, quad
                            lambda J_0+P-I .
$
In the third case the rows form an arithmetic
progression. Take row zero minus twice row
one plus row two in (8), first equation.
The resulting vector
$
      ((H_(0 k)-2H_(1 k)+H_(2 k)) alpha_k)_k
$
belongs to the left kernel of $M$, spanned
by $(1,-2,1)$. But its end entries have
opposite signs since $1-2/t<0$ and
$-1+2/(1-t)>0$.

In the first two cases with $lambda>=1$,
use the first equation of (8). In the first case subtract rows
zero from one in column two and one from two
in column zero. In the second case do the
same subtractions in columns zero and two,
respectively. The differences of the left
sides are strictly negative by $0<u<1$.
In both cases this gives
$
      frac(lambda(alpha_0+alpha_1),t)
                            <frac(mu t alpha_2,1-t), \
      frac(lambda(alpha_1+alpha_2),1-t)
                            <frac(mu (1-t)alpha_0,t)
$
with $mu=lambda-1$ in the first case and
$mu=lambda+1$ in the second. This is impossible
since $lambda^2>=mu^2 t(1-t)$.

Only $M=P$ remains. Its curve has bidegree
$(1,1)$, hence gives a Möbius map. Its zero
quadratic coefficient makes it affine. It
must be $V=1-U$, giving (5), excluded.

#pagebreak()
= Quantitative positivity

We have shown
$
                         D_* dot C'>=h/40                     quad (10)
$
for $h<=40$ by integrality. To verify this
for larger $h$, the genus formula as on page
eleven gives
$
  sum(m^2+(n')^2+p^2+q^2)
   <= cases(
       h^2+3h/2+2 & "in the plane",
       h^2/2+5h/2+2 & "on the product".
   )
$
Indeed $m+n'+p+q<=3m$ and $sum m<=3h/2$
apart from the lines, already handled. The
genus estimate uses the nonnegative geometric
genus of the strict transform and arithmetic
genus at least that large. The subtracted
term in $D_* dot C'$ is bounded by
$sqrt(40 r M)$ by Cauchy–Schwarz, with $M$
the displayed upper bound and $r=3$ or $9$
the number of points. Both estimates give
(10) for $h>40$.

Write $pi$ for the blowup map to the original
surface $Y$ from the blown up surface $X$.
Take the integral divisor
$
   L=k D_*+c J-
               sum_("points")(6E_1+4E_2+2E_3+E_4),
$
with $c=2$ in the plane and $c=1$ on the
product. By (10) it has positive intersection
with all the strict transforms. The extra
cost is at most $13 sum m<=39h/2$ apart from
the lines, where it costs at most eighteen.
On the strict exceptional curves it has
degrees $2,1,1,2k+1$, respectively.
Its square is positive in both cases, since
$
    L^2=(15k+c)^2 J^2-
      r ((4k+6)^2+(4k+4)^2+(2k+2)^2+(2k+1)^2)
$
with $(J^2,r)=(1,3)$ or $(2,9)$.

#pagebreak()
= From the divisor to the jet map

Thus $L$ is nef and big, so
$
                          H^1(X,K_X+L)=0
$
by Kawamata–Viehweg vanishing on the smooth
complex projective surface (#kvan). With the
total transforms,
$
   K_X+L=(3s-1) J-T, \
   T=sum_("points")((4k+5)E_1+(4k+3)E_2
                                    +(2k+1)E_3+2k E_4).
$
The pushforward of $cal(O)_(X)(-T)$ is an ideal
$cal(I)$, trivial outside our points. By the
projection formula and the degree-one injection
in the Leray sequence,
$
                   H^1(Y,cal(I)((3s-1)J))=0
$
where $J$ now denotes the original class.
Thus global sections give arbitrary restrictions
modulo this ideal, by the ideal exact sequence.
At each point $T$ has coefficient
$20k+17$ along the last exceptional curve by
page eight. Hence $cal(I)$ is contained in
the ideal of zero jets through $4s=20k$.
This proves both surjections on page seven.

The maps have fixed finite sizes. Their entries
are rational functions of positions and weights
with polynomial bounds for the parameters and
inverses used. By the same compact semialgebraic
argument as on page thirty-eight of #cl the
smallest singular values have lower bounds
$1/P_0$. Indeed on compact parameter sets with
the size and gap bounds and the exclusion (4)
each minimum is positive. As a function of the
bound $n$ it is semialgebraic by real quantifier
elimination, rounding powers in constraints
outward to fixed integers first. A positive
semialgebraic function at infinity is bounded
below by an inverse power, by applying a root
bound to a polynomial equation for its reciprocal.
This proves the interpolation lemma.


#pagebreak()
= Complex lifts

By the #pc we have a polynomial bound on
all equilibria in the site plane, using the
parabola order. If all levels are complete
and opposite, apply #rs for isolated real
equilibria off that plane. Its hypotheses
hold with increased gap powers and, when used,
the mesh constant on page four. Henceforth
use the notation on page five with
$
       sigma=max_l abs(d_l)>0, quad D_l=d_l/sigma .
$
For complex inputs use independent disk
parameters about zero and put
$
           q'_T=(1+z_l)q_T+sigma y_T,
                  quad T=plus.minus a_l ,
$
retaining zero for any absent charge.
Define $d'_l,b'_l,A'_l$ as on page five and
$D'_l=d'_l/sigma$. On sufficiently small
disks of inverse polynomial radii,
$abs(D'_l)<=2$ and $1/2<=abs(q'_T/q_T)<=2$
at actual sites.

Use variables $X,Y,D$ and
$
    R(v)=v^2+(1-2Y)v+D, quad Q(T)=R(T^2)-2X T,
$
with all signs of radicals at actual sites in
$
     r_T^2=Q(T)!=0, quad
          sum_T frac(q'_T,r_T^3)(1,T,T^2)=0.                   quad (11)
$
The sums are the derivatives of
$V=sum_T q'_T/r_T$ up to nonzero constants.
With $D=X^2+Y^2+Z^2$ the change is regular
for $Z!=0$. Physical equilibria off the site
plane give positive lifts at the original
input, each lift allowing two heights.

On triples vary the weights only when
$abs(b_l)>=n^(-A)/2$, by
$
            beta'_l=beta_l (A'_l/A_l)^(2/3)
$
on the branch starting at $beta_l$. Otherwise
keep $beta'_l=1$. Shrink disk radii to give
$abs(beta'_l-beta_l)<=rho$. This costs only
a fixed power depending on $A,L$.

#pagebreak()
= Small values of the quartic

On (11) put
$
 S=max(1,abs(X),abs(Y),abs(D)), quad
 u=abs(X)/S, quad d=min_T abs(Q(T))/S.
$
For sufficiently small $d$ a unique quartet
$I$ has its four moduli between $d$ and $P d$,
all others at least $1/P$ and $S<=P$. As on
page nineteen of #pl, the columns $(1,T,T^2)$
on any three labels have inverse norm at most
$P$. Thus the largest of the coefficients
$q'_T/r_T^3$ in modulus forces three others
of comparable size up to polynomial factors.
Interpolate at these four labels to get
$
               Q(v)=product_(T in I)(v-T)+O(P S d)
$
in coefficients. Absorb the error to bound $S$.
This proves the claims by the gaps. The cubic
coefficient gives a tested quartet on page
four. No physical lift has $d$ so small by
the distances and site gaps.

When $u$ is also sufficiently small, $I$ is
two complete levels $i,j$. Indeed any missing
reflection would give a small evaluation at
a point separated from all four labels, which
contradicts the interpolation bound. At every
such reflected quartet, even without the
separate assumption on $u$,
$
       R(v)=(v-u_i)(v-u_j)+O(P d), quad u<=P d .              quad (12)
$
All smallness conditions so far use just
fixed inverse polynomial scales.

Take the following thresholds with sufficiently
large fixed exponents in the order indicated,
after choosing the local disk sizes below,
$
    tau=n^(-F), quad r_*=n^(-F_*), quad tau_-=n^(-F'), \
           tau_c=n^(-F_c N), quad eta=n^(-G N).
$
We require the preceding small-$d$ estimates
for $d<=2tau$. Only $tau_c,eta$ depend on $N$.

#pagebreak()
= The selected lifts

For the inner estimate use
$
                   u<=2eta, quad d>=tau_c/2 .
$
Require agreement at each complete level,
$
                abs(r_(l,+)/r_(l,-)-1)<1/2 .
$
This selection is locally constant since the
ratio of squares differs from one by
$O(eta/tau_c)$. Physical lifts in this region
are selected. Every $R(u_l)$ is comparable
in modulus with the corresponding $Q(T)$.

For $d<=2tau$ take the two levels $i,j$ of
(12) in a fixed order. Put
$
    theta_l=frac(u_l-u_i,u_j-u_i), quad
             L_l=(u_l-u_i)(u_l-u_j) ,
$
and use the rows
$
  f_j=sum_T theta_l frac(q'_T,r_T^3), quad
  f_i=sum_T (1-theta_l) frac(q'_T,r_T^3), \
                       g=sum_T frac(T q'_T,r_T^3),
$
where $l$ belongs to $T$. Their vanishing
is equivalent to (11) with the radicals.

Take $K$ sufficiently large after $A,L$ and
the input radii sufficiently small after $K$.
If either active $abs(d_l)>n^(-K)$ at the
original input, no selected lifts occur on
$tau/2<=d<=2tau$ with this quartet. Indeed
in $f_l$ only level $l$ contributes among the
active four labels. Multiply by an active
radical cubed at that level. Its pair gives
$2d'_l+O(P eta/tau)$ and the remaining terms
cost $P tau^(3/2)$. Take the change in $d_l$
at most $n^(-K)/4$ and $F,G$ sufficiently large.

For the other contacts,
$abs(d_i),abs(d_j)<=n^(-K)$, so
$abs(A_i),abs(A_j)>=1/P_0$ and both have
the moving weights on page sixteen when
they belong to triples.

#pagebreak()
= Three limiting ratios

For the latter contacts use
$
       R(u_j)=t^2, quad R(u_i)=t^2 w^2, quad X=t^2 x ,
$
where $x$ is a local scalar. Here
$
       R(u_l)=L_l+t^2 (theta_l+(1-theta_l)w^2) .
$
Use $t,t w$ consistent with the agreeing
radicals at $j,i$. In detail the four roots are
$
             t sqrt(1 minus.plus 2a_j x), quad
             t w sqrt(1 minus.plus 2a_i x/w^2)
$
with square root factors starting at one.
Indeed $d/P<=abs(t)^2<=P d$, the moduli
of $w,1/w$ are at most $P$, and
$
             abs(x)<=P eta/tau_c<=d^(3/2)
$
by the choice of $G$. Equation (12) determines
each exterior radical by a choice of square
root $s_l$ of $L_l$, one per level. When only
one sign of site occurs its absent partner can
use the same choice for analytic calculations.

The odd row gives
$
          0=t^3 g=2A'_i/w^3+2A'_j+O(P d^(3/2)).
$
Choose one of the three ratios
$
       w_*^3=-A_i/A_j, quad
       w=w_* (frac(A'_i A_j,A_i A'_j))^(1/3)+O(P d^(3/2))
$
using the branch starting at one. This follows
by factoring the cubic and separating the
roots by $1/P_0$. The choice is locally fixed
for sufficiently small parameter disks and
large $F$.

When $w_*$ is real and both levels belong
to triples, we obtain
$
       abs(R(u_j)-frac(beta'_j,beta'_i)R(u_i))
                                    <= P d^(5/2).             quad (13)
$
Indeed the square of the leading ratio in
$w$ is then $beta'_i/beta'_j$. We first handle
this case by interpolation.


#pagebreak()
= A rational function on quadratics

For all triples put
$
     Z_(g i)=R(c_g+h_g v_(g i)), quad
     Z_g=(Z_(g 0),Z_(g 1),Z_(g 2)) .
$
Here subscripts denote levels in a triple.
For a vector $Z_g$ of three values let
$ell_(g)(Z_g)$ be the quadratic coefficient
of their interpolant at $0,t_g,1$. In the
displayed normalization $ell_(g)(Z_g)=h_g^2$.
Write
$
 M_g=product_i Z_(g i)^s, quad
    H_g=Z_(g 0)-Z_(g 1), quad W_g=(Z_(g 0),Z_(g 1)).
$
We construct
$
 cal(B)=1+sum_g frac(ell_(g)(Z_g) C_(g)(Z_g),M_g)
         +sum_(g<h) frac(H_g H_h C_(g h)(W_g,W_h),M_g M_h).   quad (14)
$
The $C_g$ are homogeneous of degree $3s-1$
and $C_(g h)$ bihomogeneous of bidegree
$(3s-1,3s-1)$. Consequently each vector $Z_g$
can be scaled separately without changing
(14).

We choose coefficients holomorphic on the
input disks with bounds $P_0$ so that
$
 abs(cal(B))>=1/2 & quad "at physical lifts", \
 abs(cal(B))<=P d^(-2s) & quad "on selected lifts", \
 abs(cal(B))<=P sqrt(d) & quad "in the case of (13)".          quad (15)
$
For the last assertion we will impose zero
weighted jets after clearing the denominators
of all incident triples at a contact. We do
this for every pair of distinct levels in
triples, even at synthetic contacts involving
singletons or large even strengths. This
permits use of the full jet maps on page seven.

#pagebreak()
= Conditions within one triple

Take two levels in group $g$, at normalized
positions $v_(g i),v_(g j)$ with $i<j$. Use
the monic quadratic $R(c_g+h_g v)/h_g^2$
as variable. Divide all entries of $Z_g$ by
$h_g^2$ in (14) and in this paragraph, so
$ell_(g)(Z_g)=1$. Center at $Z_(g i)=Z_(g j)=0$
with coordinates
$
       x=Z_(g i), quad
              y=Z_(g j)-frac(beta'_(g j),beta'_(g i)) x .
$
Impose the vanishing of the jet on page
seven of $M_g cal(B)$ in these coordinates,
using $M_g$ in this same normalization.

On disks of radii $1/P_0$ in $x,y$, the monic
quadratic in $v$ has coefficients bounded by
$P_0$ by interpolation. For every other group
$b$ normalize $Z_b$ by dividing by $R(c_b)$.
Indeed $R(c_b)=(c_b-c_g)^2+O(P_0 rho)$
has modulus at least $1/P_0$. Entries of
each normalized $Z_b$ are $1+O(P_0 rho)$.
Thus $M_b$ stays away from zero, while
$ell_(b)(Z_b),H_b$ are $O(P_0 rho)$.

Consequently, up to $O(P_0 rho)$ in the entries
of the jet system, only $C_g$ enters its
linear part at these three contacts. Its map
is the one-triple map on page seven since
the three evaluations identify the space of
quadratics linearly with the space of triples
of values. Replacing $beta'$ by $beta$ costs
$O(P_0 rho)$ by page sixteen. The error bounds
for coefficients of the jets follow from
Cauchy estimates on the indicated disks,
since the jet orders are fixed. The constant
terms in the system, from the one in (14),
are bounded by $P_0$.

#pagebreak()
= Conditions between two triples

For this calculation denote the normalized
positions by $a_i=v_(g i), b_j=v_(h j)$,
$g<h$. Use the roots of $R$ as variables
$
              c_g+h_g U, quad c_h+h_h V ,
$
where $V$ is local to this calculation.
Write $Delta=c_h-c_g$ and normalize by
$
            Xi_g=h_g Delta, quad Xi_h=-h_h Delta .
$
After division by the respective $Xi$, the
entries become
$
 Z_(g i)&=(U-a_i)(1+frac(h_h V-h_g a_i,Delta)), \
 Z_(h j)&=(V-b_j)(1+frac(h_h b_j-h_g U,Delta)).
$
Use the exact coordinates
$
        x=U-a_i, quad
        y=Z_(h j)-frac(beta'_(h j) Xi_g,beta'_(g i) Xi_h) Z_(g i)
$
at $(a_i,b_j)$. Require zero jet there for
$M_g M_h cal(B)$ with these normalizations.

On disks of radii $1/P_0$ we have
$
           y=V-b_j+frac(alpha_(h j),alpha_(g i))x+O(P_0 rho)
$
by page five. Solving for $V$ costs bounded
powers $P_0$ with error $O(P_0 rho)$ since
the equation is linear in $V$ with coefficient
$1+O(P_0 rho)$. Each remaining group $b$ can
again use $R(c_b)$ to normalize, since now
$
        R(c_b)=(c_b-c_g)(c_b-c_h)+O(P_0 rho) .
$
Its entries are within $P_0 rho$ of one.
This estimates the jets by Cauchy as before.
The use of the *exact* $y$ matters. An error
merely quadratic in $x$ would be too large
to use (13).

#pagebreak()
= The simultaneous right inverse

In the last calculation the leading vectors
have entries $U-a_i$ and $V-b_j$. Thus
$ell_g,ell_h$ both vanish to leading order.
The leading difference factors are
$H_g=t_g,H_h=t_h$. Other triples have vanishing
differences and quadratic coefficients at this
order. The only remaining linear part comes
from
$
           t_g t_h C_(g h)((U,U-t_g),(V,V-t_h)).
$
This gives the full two-triple map on page
seven, up to invertible changes bounded in
both directions by $P_0$, by homogenizing in
each variable. The applied weights are
$alpha_(g i),alpha_(h j)$ and satisfy (4).

Let $A_0$ denote the direct sum of the leading
maps just found and on page twenty-one. It
has a right inverse $B'_0$ of norm at most
$P_0$ in maximum norms. There are at most
$O(n^2)$ terms and sets of conditions and
the sizes for each are fixed. The actual
linear map $A'$ satisfies
$
             norm(A'-A_0)<=P_0 rho, quad
                norm(A' B'_0-I)<=P_0 rho<1/2
$
for $B_0$ on page three sufficiently large.
All constants used here are independent of
$L$. This is a comparison with a direct sum
at the given normalized parameters. It does
not require that any sequences of these
parameters converge.

We may therefore cancel the bounded constant
terms by using the right inverse
$
                        B'_0(A'B'_0)^(-1).
$
This is holomorphic on the input disks by
the formulas and the uniformly convergent
inverse series. All coefficients have bounds
$P_0$, as required.

#pagebreak()
= Estimates for the rational function

At physical positions,
$
        R(c_g)=c_g+(Y-c_g)^2+X^2+Z^2>=c_g .
$
Hence $Z_(g i)/R(c_g)=1+O(P_0 rho)$ by
expansion and the bound on $c_g$. Each
summand after the one in (14) is $O(P_0 rho)$.
Taking $B_0$ large makes their total smaller
than $1/2$. On selected lifts all denominators
are nonzero. After dividing each vector by
$S$, all entries are bounded and all but at
most two have modulus at least $1/P$ by
pages seventeen and eighteen. Each exceptional
entry costs at most $P d^(-s)$ in a term of
(14). This proves the first two bounds of (15).

In (13), the two exceptional entries are the
two active ones. Use the coordinates and
normalization of page twenty-one or twenty-two
at their contact. Equation (12) gives
$abs(x)<=P d$ in both cases, since the two
roots of $R$ are within $P d$ of the respective
levels by separation. Also $abs(y)<=P d^(5/2)$
by the exact coordinates and (13). Reversing
the order in (13) costs at most $P$.

The expression after clearing the incident
denominators is bounded by $P$ on the fixed
local disks by the preceding construction.
All its remaining Taylor terms have weight
at least $4s+1$. Thus its modulus is at most
$
                        P d^(2s+1/2),
$
by summing the Cauchy estimates, taking $F$
large enough to absorb the fixed powers in
the radii and the bounds for $x,y$. For
example substitute $x=d x',y=d^(5/2)y'$
with $abs(x'),abs(y')<=P$ and sum first at
$d=2tau$, then use the minimum weight. The
cleared denominators cost at most $P d^(-2s)$
by the gaps and $abs(R(u_l))>=d/2$. This proves
the last bound in (15).


#pagebreak()
= The two nonreal ratios

Retain the case $abs(d_i),abs(d_j)<=n^(-K)$
with $i,j$ in triples, now taking $w_*$ nonreal.
For each choice of exterior roots $s_l$, in the
chart of page nineteen solve
$
                       t^3 f_j=t^3 g=0 .                       quad (16)
$
These equations extend holomorphically across
$t=0$. There with the original odd parts and
the active even parts set to zero they read
$
         6 A_j x+O(P_0 x^2)=0, quad
            2 A_i/w^3+2 A_j+O(P_0 x^2)=0 .
$
The derivative in $x,w$ has inverse bounded by
$P_0$ at $0,w_*$. The full equations and their
first two derivatives have bounds $P$ on inverse
polynomial disks by the gaps. Thus for $K$ large
and sufficiently small input disks they determine
holomorphic graphs $x,w$ on a fixed inverse
polynomial $t$ disk. Indeed multiply by the
inverse derivative and take the solution ball
small enough to make the derivative of the
result within $1/2$ of the identity there.
Shrink the data to make the error at the center
smaller than half that radius and use contraction.

On these graphs put
$
                     rr(t)=t^3 f_i/sigma .
$
We have $abs(rr)<=P$. In fact at the given
$w$ and $x=0$, the first row of (16) is
$O(P sigma)$ by agreement at every level.
Its $x$ derivative stays close to $6 A_j$,
so $abs(x)<=P sigma$. Apply the same estimate
at $x=0$ and an upper derivative bound to
$t^3 f_i$.

*Scalar lemma.* At the original input for
every such chart, on any sufficiently small
disk centered at zero of fixed inverse
polynomial radius,
$
                       sup abs(rr)>=exp(-P) .                  quad (17)
$
The bound may depend on the fixed disk power
but is uniform in $sigma$ and the $D_l$.

#pagebreak()
= The active strengths at the center

Suppose $sup abs(rr)<=e^(-M)$ there, with
$M$ a sufficiently large power of $n$ chosen
last. Write $x_0,w_0$ for values at zero.
The contraction at zero gives
$
        abs(x_0)+abs(w_0-w_*)<=P_0 n^(-K) .
$
The first equation there is
$
           sum_(±) frac(d_j±b_j,(1 minus.plus 2a_j x_0)^(3/2))=0 .
$
Its unique small solution $x_0$ is real.
By expanding $w_0^3 t^3 f_i$ at $t=0$ with
the same convention on square roots,
$
    abs(2d_i+6 A_i x_0/w_0^2)
                 <=P sigma e^(-M)+P_0 abs(x_0)^2 .
$
The number $1/w_*^2$ has argument $±2pi/3$
and modulus at least $1/P_0$. Taking imaginary
parts and absorbing the quadratic error gives
$abs(x_0)<=P sigma e^(-M)$. The two equations
then give
$
                   abs(d_i)+abs(d_j)<=P sigma e^(-M).          quad (18)
$
In particular some exterior $abs(D_l)=1$.

Set $d_i=d_j=0$ without changing the odd parts
or $sigma$. The rows of (16) change by at most
$P sigma e^(-M)$ on the fixed disks by (18).
So do the graphs by uniform contraction, after
increasing $P$. Hence the modified $rr$ still
satisfies
$
                         sup abs(rr)<=P e^(-M) .
$
For the rest of the scalar proof we use these
modified strengths. On the exterior nothing
was changed, even at singletons.

#pagebreak()
= Stationarity and moments

Use the reparametrization
$
     T_*=t w(t), quad c=1/w_*^2, quad
     R(u_i)=T_*^2, quad R(u_j)=T_*^2(c+z), quad X=T_*^2 y.
$
Since $w(0)=w_*$ now, this is invertible near
zero on inverse polynomial disks by Cauchy
bounds and contraction. For $p=T_* V$ the
partial derivatives in $y,z$ are $T_*^3 g$
and $-T_*^3 f_j/2$. On the stationary graph
(16) the value $p_*$ therefore satisfies
$
        frac(T_* p'_*-p_*,sigma)=-w(t)^3 rr(t).               quad (19)
$
Indeed the remaining partial derivative of
$V$ at fixed $y,z$ is
$-T_* f_i-T_(*) (c+z) f_j+2 T_* y g$.

Interpolate the exterior even strengths from
zero to $sigma D_l$, using also the formal
partners of singletons with prescribed $s_l$.
Throughout, the same graph construction holds
on a common inverse polynomial disk since
exterior terms in $p$ carry a factor $T_*$.
At zero even strength the stationary value
vanishes by oddness in $y$, with the stationary
graph given by $y=0$ and $p_y=0$. Integration
of the parameter derivative at stationarity gives
$
   f=frac(p_*,sigma T_*)=integral_0^1 F dif a, quad
   F=sum_(l!=i,j) D_(l)(1/r_(l,+)+1/r_(l,-))
$
where $F$ uses the graphs at exterior even
parts $a sigma D_l$.

Set $U=T_*^2$, $Z_*=T_*^2 z$ and
$
             lambda_l=frac(1+(c-1)theta_l,L_l), quad
             mu_l=frac(theta_l,L_l) .
$
In $F$ the inverse radicals are $1/s_l$ times
the inverse square roots of
$
          1+lambda_l U+mu_l Z_* minus.plus 2a_l X/L_l .
$

#pagebreak()
= Low order information

We use (12) on page fourteen of #pp for these
stationary graphs. To check the hypotheses,
write
$
    H_(0)(U)=2sum_(l!=i,j) frac(A_l,s_l^3)
                                  (1+lambda_l U)^(-3/2).
$
This is the odd exterior coefficient there,
with the initial ratio $1/w_*$. All levels
and gaps have polynomial lower bounds and
the active odd parts do too. The conic
calculation and quantitative inversion on
pages nine through fourteen there require
only polynomial upper bounds on the exterior
odd parts, agreement of the chosen roots,
$abs(D_l)<=1$ and an exterior maximum one.
Thus they allow the formal partners here,
exactly as on pages seventeen and eighteen
of #pl. The argument applies to the individual
choice of exterior roots.

If any coefficient through degree three of
$H_0$ has modulus at least $e^(-n)$, that
estimate gives $sup abs(T_*^2 f')>=e^(-P)$
on our fixed inverse polynomial disk. This
contradicts (19) for large $M$. We may therefore
assume
$
   abs(sum_(l!=i,j) frac(A_l,s_l^3) lambda_l^p)
                                   <=P e^(-n) quad (p=0,...,3).
                                                                    quad (20)
$
We also have
$
   abs(sum_(l!=i,j) frac(D_l,s_l) lambda_l^p)
                                   <=P e^(-M) quad (p=1,2,3).   quad (21)
$
Indeed $y,z$ start in order three in $T_*$
and $z$ has zero fourth coefficient by (10)
of #pp. In the first stationary equation
through order four only the linear term in
$z$ and $T_*^3 H_(0)(0)$ remain. Thus $Z_*$
has order at least five and zero coefficient
at order six, and $X^2$ starts at order ten.
Only the powers of $lambda_l U$ contribute to
the even coefficients through degree six
since $F$ is even in $X$. Apply (19) and
Cauchy estimates to obtain (21).

#pagebreak()
= A contact inside one triple

Take $i,j$ in one triple. The remaining
level $l$ of that triple has
$
   rho^2/P_0<=abs(L_l)<=P_0 rho^2, quad
                1/(P_0 rho^2)<=abs(lambda_l)<=P_0/rho^2 .
$
Indeed $abs(theta_l)<=P_0$, and
$abs(1+(c-1)theta_l)>=1/P_0$ since $theta_l$
is real and $c$ has argument $±2pi/3$ with
modulus and reciprocal at most $P_0$. For
example if $abs((c-1)theta_l)>=1/2$, use
its imaginary part. On the other exterior
levels $1/abs(L)$ costs at most $P_0$ and the
corresponding $lambda$ costs at most
$P_0/rho$.

Using $p=0$ in (20) and $p=1$ in (21)
therefore gives
$
               abs(A_l)<=P_0 rho^3, quad
               abs(D_l)<=P_0 rho^2 .
$
The errors $P e^(-n)$ and $P e^(-M)$ are
smaller than one for sufficiently large $n$
after $L$ is fixed. Since $sigma<=1$ and
$1/a_l<=P_0$, the actual strengths at this
level violate their lower bound for $B_0$
sufficiently large. This includes the case of
one actual site there.

We next treat $i,j$ in separate triples.
There are then four other levels in their
two groups. We call these four the near
levels and all remaining exterior levels
the far levels. In this case the quantities
$1/abs(L)$ and $abs(lambda)$ cost at most
$P_0$ on the far levels because the gap
between $i$ and $j$ is at least $n^(-A)$.

#pagebreak()
= Four near levels

For a near level $l$ in the group of $i$
or $j$, respectively, put
$
   kappa_l=frac((u_l-u_i)(u_i-u_j),rho)
      quad "or" quad frac((u_l-u_j)(u_j-u_i),rho).
$
These real numbers and their reciprocals
are bounded by $P_0$. We have
$
 L_l=rho kappa_(l)(1+O(P_0 rho)), quad
 rho lambda_l=xi_l+O(P_0 rho), \
       xi_l=1/kappa_l quad "or" quad c/kappa_l
$
in the same order. The four $xi_l$ are
separated from each other and zero by $1/P_0$.
Within each group this follows by the normalized
gaps, and between groups by the argument of $c$.

Multiply (20) by $rho^(p+3/2)$. The four
columns with nodes $rho lambda_l$ form an
invertible Vandermonde matrix with inverse
bounded by $P_0$. The far contributions are
bounded by $P_0 rho^(3/2)$, and so are the
scaled errors for sufficiently large $n$.
Consequently $abs(A_l)<=P_0 rho^(3/2)$ at
each near level, using $abs(s_l)<=P_0 sqrt(rho)$.
Thus
$
                  1/P_0<=abs(D_l)<=1
$
at every near level by the actual charge bounds
and $sigma<=1$. In particular a singleton there
would already be impossible.

Multiply (21) by $rho^(p+1/2)$ and use the
leading nodes to obtain, over the four levels,
$
           sum_l a'_l xi_l^p=O(P_0 rho), quad
                 a'_l=frac(D_l sqrt(rho),s_l), quad p=1,2,3 .    quad (22)
$
Each $abs(a'_l)$ lies between $1/P_0$ and $P_0$.
The coefficient is real when $kappa_l>0$ and
purely imaginary when $kappa_l<0$, since
$L_l$ has the same sign as $kappa_l$.

#pagebreak()
= The phase calculation

We show that the three sums in (22) cannot
vanish exactly with these signs and sizes.
Write $zeta=c/abs(c)$ and absorb $abs(c)$
into the second pair of real nodes. Each
pair has real nodes before rotation, and its
coefficients are real at positive nodes and
purely imaginary at negative ones.

If each pair is of one sign, then for powers
one and two the two contributions lie on
distinct real lines in $CC$ by the rotation
$zeta^p$. Both must vanish separately. This
is impossible by the distinct nonzero nodes.
If just one pair has both signs, use power
three. Since $zeta^3=1$, one of the real
or imaginary components has a single nonzero
term.

If both pairs have both signs, exact vanishing
would read
$
    a p^m+"i" b(-q)^m+
        zeta^m (d r^m+"i" e(-s')^m)=0, quad m=1,2,3
$
with $p,q,r,s'>0$ and $a,b,d,e$ nonzero real.
At $m=3$ we get $d=-a p^3/r^3$ and
$e=-b q^3/(s')^3$. Now $m=1$ gives
$
    a p (1-zeta (p/r)^2)
             ="i" b q (1-zeta (q/s')^2).
$
This is impossible since $1-zeta z$ for
$z>0$ lies in a sector of angle $pi/3$, whereas
the two factors must be orthogonal.

The compact semialgebraic argument on page
fifteen now gives a lower bound $1/P_0$ for
the largest modulus of the three sums. Use
the finitely many sign choices, phase choices,
size bounds and within-pair separations, keeping
all lower bounds by inverse powers. This
contradicts (22) for $B_0$ sufficiently large
depending only on $A$. This finishes (17).


#pagebreak()
= A weight near the reflection plane

We transfer the local estimates to counts,
detailing the choices in the argument of
#pl since the multiplier is different. Use
the increasing cycle of the actual parameters
including the return edge and put
$
   Y_0=product_(T arrow.r T') abs((1+r_T/r_(T'))/2),
               quad R_0=(product_T abs(Q(T)))^(1/n).
$
Then $Y_0>=1$ at positive lifts by arithmetic
and geometric means, and on (11)
$
        Y_0<=P d^(-2), quad R_0/S>=d^(4/n)/P .                quad (23)
$
For small $d$ use the quartet of page seventeen.
Each edge entering those labels costs at most
$P d^(-1/2)$. The remaining factors together
cost $P$ since the normalized moduli on the
exterior are between $1/P$ and an absolute
constant, with bounded crossings of every
threshold by degree eight of $abs(Q(T))^2$
on the real line. This gives total logarithmic
variation $O(log n)$ there. For $d>=1/P$
use the same argument on the whole list.
The bound for $R_0$ follows from the same
modulus estimates.

On selected lifts put
$
      B=n^(C_2 N) abs(cal(B))^16
                   product_(l in E) abs(Q(a_l)/R_0)^b,
             quad b=100s.                                    quad (24)
$
Choose $c_*=1/(1000 b)$ on page three so
$4b abs(E)/n<1/2$. The logarithm of $B$ is
subharmonic along holomorphic disks of
solutions in the selected region since
$cal(B)$ has no poles there and $log R_0$
is harmonic. Zeros are allowed. Choose $C_2$
large enough for $B>=1$ at physical lifts in
this region by (15) and the physical bound
on $d$.

#pagebreak()
= Distance cuts for the inner weight

Use the following rules at $d<=2tau$ on
selected lifts.

+ If one level is in $E$, then
  $
     B Y_0<=n^(C_3 N) d^(b-32s-2-1/2)
  $
  by (15), (23) and at least one small numerator
  in (24). Cut at $tau_c$.
+ Otherwise both levels are in triples. If
  one active $abs(d_l)>n^(-K)$, cut at $tau$
  using the absent collar on page eighteen.
+ For the remaining contacts with real $w_*$
  apply (13) and (15), giving
  $
                B Y_0<=n^(C_3 N) d^(8-2-1/2).
  $
  Cut at $tau_c$. In both uses of this cutoff
  take $F_c$ sufficiently large after $C_3,F'$
  for $B Y_0<=n^(-2)$ near $tau_c$.
+ With nonreal $w_*$ use the graphs of (16)
  down to $tau_-$ and a smooth correction.
  Every selected lift in this case with
  $tau_- /2<=d<=2tau$ is on the stated graph
  by page nineteen and uniqueness in the
  contraction, taking $F$ sufficiently large
  and the input disks sufficiently small.

These cases are locally distinct in the stated
region. Use $F_*$ large enough after $F$ that
$abs(t)>=3r_*$ when $d>=tau$ in the last case
and that the graphs exist up to $abs(t)<=4r_*$.
Take $F'$ large enough after $F_*$ that
$abs(t)<=r_* /2$ near $tau_-$. Use (17)
on the disk $abs(t)<=r_* /2$.

Above all indicated cuts, also for $d>2tau$,
$
                       B<=n^(C_4 N).                           quad (25)
$
Indeed $d>=tau_c$ there and (15), (23) give
this directly since $4b abs(E)/n<1/2$.

#pagebreak()
= The logarithmic test

For $u<=2eta$ use the inner test $V_1$ on
selected lifts above their cuts, and zero
otherwise. On the nonreal graphs of the last
rule on page thirty-three for $tau_-<=d<=2tau$
take
$
  V_1=(log(B Y_0)+1/4-C_5 N(log n)chi(abs(t)/r_*))_+.           quad (26)
$
Here the subscript means positive part, taken
to be zero at zeros of the product. The smooth
function $chi$ is nonnegative, one through
radius one and zero from radius two. Everywhere
else above the cuts use the same formula
without the correction. Choose $C_5$ large
after $C_4,F'$ to make (26) vanish near
$tau_-$ by (23), (25).

This gives a continuous function on the lifts
in the stated region. The only nonholomorphic
collars used to glue are either free of these
lifts or have zero test near the lower cut.
The correction also vanishes near $2tau$, and
$abs(t)^2=abs(R(u_j))$ is unambiguous. We have
$
                  V_1<=(n^(2 C_4 N)Y_0^2-1/2)_+
$
by (25) and $log y+1/4<=y^2-1/2$ for $y>0$.
At physical lifts in this region $V_1>=1/4$.

For the outer test take $u_0=n^(-L_1)$
sufficiently small that every quartet for
$u<=2u_0$, $d<=2tau$ is reflected, with
$F$ taken sufficiently large after $L_1$.
By (12) require also $u<u_0/2$ for any
reflected quartet at $d<=2tau$. These choices
use only page seventeen. Take $G$ sufficiently
large after $F_c$ and all earlier estimates,
including (25).

#pagebreak()
= The outer test

Use pages twelve through fourteen of #ms with
$
  U_1=((n^(M_0 N) W^4 J Y_0)^2-1)_+, quad
                  W=abs(X)/R_* ,
$
where $M_0$ is sufficiently large after $G,C_4$.
For the first quartet assumption use $J=1$
and $R_*=R_0$. In the angular alternative
use the angular geometric mean and Chebyshev
multiplier there with degree
$
                   k_0=ceil(frac(K_1 N log n,delta)).
$
Take $K_1$ sufficiently large after $M_0$ and
the mesh constant $C$ sufficiently large after
$K_1$. Then $k_0<=n$ and $k_0 h_*$ is small.
Use $tau_c$ for the threshold $tau_*$ there.

Here are the bounds ensuring gluing and the
same outer estimate. For $u>=u_0$ cut at $tau$
and take zero below. The collar has no lifts
in the first alternative, and
$J<=exp(-k_0 delta/16)$ in the second. This
makes $U_1=0$ there by (23), since $W<=P$ on
the collar. Near $u=u_0$ we have $d>2tau$.

For $u<=u_0$ cut at
$
                d_*=n^(-F_1 N/delta)<tau_c/4
$
with $F_1$ sufficiently large after $K_1$.
In $d_* /2<=d<=2tau$ every quartet here has
exact reflection, so (12) gives $u<=P d$ with
no error. By page thirteen of #ms we have
$
               W^4 J<=P exp(O(k_0)) u^4 d^(-1/2)
$
or the same with $k_0=0$ by (23) in the first
alternative. Thus $U_1=0$ near $d_*$ by (23).
The outer bound there on $d>=tau$ and these
estimates give $U_1<=n^(O(N/delta))Y_0^2$
everywhere. This test is continuous and
subharmonic on holomorphic disks of lifts.

#pagebreak()
= Gluing and isolation

We have $R_*<=O(S)$ and $J>=1$ at physical
lifts and on $u<=2eta,d>=tau_c$. Indeed
the sampling error on page twelve of #ms
costs $O(k_0 h_(*)(log n+F_c N log n))$,
small compared with $k_0 delta$ by the mesh
assumption. Thus $U_1$ dominates $V_1$ at
$eta/2<=u<=2eta$ by page thirty-four, and
$U_1>=1$ at physical lifts with $u>=eta$.

Use $Z_0=max(U_1,V_1)$ for $u<=eta$ and
$Z_0=U_1$ elsewhere. This gives a continuous
test, at least $1/4$ at every physical lift,
and
$
           Z_0<=n^(O(N/delta))Y_0^2 bold(1)_(d>=d_*) .          quad (27)
$
The right side is parameter independent and
sums over all signs at fixed position to
$n^(O(N/delta))$. Indeed the relative signs
on the cycle are independent subject to one
product constraint. Independent edge averaging
gives $(1+abs(Q(T)/Q(T')))/4$ per squared
factor. The halvings cancel the sign count
and the logarithmic variation costs
$O(log(1/d_*))$ by degree eight.

At the original input no algebraic curve of
solutions meets the graph region used in
(26). Otherwise $t$ varies by uniqueness,
and analytic continuation on the graph
contradicts (17). On such a curve the test
is therefore bounded and subharmonic. Extend
over finite omissions on the compact
normalization. Some ratio of quartic values
varies, since five evaluations recover the
monic quartic projectively. A zero or pole
forces $d$ to approach zero and (27) to
vanish. Thus the test vanishes on the curve
by constancy. Every physical lift under
consideration is complex isolated.

#pagebreak()
= Controlling the error

On any holomorphic disk in the family of
lifts the negative Laplacian of $Z_0$ is
bounded above by
$
     C_6 N (log n) r_*^(-2) abs(dif t)^2
      bold(1)_(r_*<=abs(t)<=2r_*, Y_0>=n^(-C_7 N))             quad (28)
$
in the graph regions and by zero elsewhere.
Here $abs(dif t)^2$ denotes squared derivative
times area and $C_7>C_4+1$. Indeed only the
smooth correction in (26) needs a Laplacian
bound. Add a sufficiently large multiple
of $N(log n) abs(t/r_*)^2$ locally on the
band before taking maxima as on page nineteen
of #pp. At smaller $Y_0$ the inner term is
zero in a neighborhood by (25).

Only $n^(O(N))$ charts contribute to (28)
over the *whole* input polydisk. Fix a contact
and a ratio. Delete the four active vertices
from the cycle and identify vertices at each
complete exterior level. There are at most
four components. Choose edges of a spanning
forest with their original orientations. The
product of any discarded factors is at most
$P$ by variation since $d>=tau_-$ here.

Delete also forest edges with factor below
$1/n$. There are $O(N)$ such edges by the
same product bound and (28), hence $n^(O(N))$
possible lists. The remaining product is at
least $n^(-O(N))$. Replace the radicals by
their center values $s_l$. Each retained
factor changes by at most $n^(-3)$ by (12)
and the exterior gaps, choosing $F$ large
enough after the fixed gap powers. So the
product at the center is at least $n^(-O(N))$.
For $m$ exterior levels the independent sign
mean square on this forest is at most
$2^(-m)n^(O(N))$, by independence of at least
$m-4-O(N)$ edge signs and exterior variation
$O(log n)$. Markov's inequality gives the
claim including all choices of contacts.

#pagebreak()
= An area estimate for the error

Use a nonempty Zariski open set of good inputs
with simple finite fibers continuing as a
full list, allowing empty fibers. This follows
as on page eighteen of #pa since the $y_T$
columns of (11) have rank three by Vandermonde
and $sigma>0$. Take a good center arbitrarily
near the original input such that (17) persists
on every disk $abs(t)<=r_* /2$ with increased
$P$. This is possible by continuity and
finiteness, with no lower bound needed on the
nearness scale.

On any parameter line from that center, with
parameter $z$ on $abs(z)<=2$ staying in the
input disks, sum $Z_0$ over the good fibers,
calling the result $T(z)$. Outside finitely
many exceptions it is continuous and bounded
by (27) times a fixed algebraic count. On the
unit disk away from these exceptions,
$Delta T>=-nu$ where $nu$ sums (28) on the
branches. We claim
$
    integral_(abs(z)<1) log frac(2,abs(z)) dif nu(z)
                                               <=n^(O(N)).
$
Indeed in a contributing chart apply Jensen
at each $t$ of the band to get
$
  sum_(abs(z)<=1, rr(t,z)=0) log frac(2,abs(z))
                      <=log frac(P,abs(rr(t,0))) .
$
Omit the discrete zeros of the denominator.
There is at most one lift per $t,z$ on a chart,
so changing variables from $z$ to $t$ as on
pages twenty-two and twenty-three of #pp
bounds the contribution before the constant
in (28) by the area integral of the right
side over the band. Constant branches in
$t$ cost zero. Each circular mean of that
right side is at most $P$ by (17) and the
Poisson inequality from $abs(t)<=r_* /2$
as on page fourteen there. Thus the integral
costs $P r_*^2$ per chart. Page thirty-seven
now proves the claim.

#pagebreak()
= Averaging the inputs

Add to $T$ on the unit disk the nonpositive
potential
$
                frac(1,2pi) integral log frac(abs(z-w),2)
                                                dif nu(w).
$
This gives a subharmonic function off the
exceptions which extends by boundedness
above. Near good points the measure has
locally bounded density and the potential
is continuous. Use the submean inequality
at zero, discard the potential on the circles
and let their radii increase to one. By the
last estimate and bounded convergence,
$
                  T(0)<=av_(abs(z)=1) T(z)+n^(O(N)).
$

Take independent uniform area directions of
radii one quarter the input disk radii in
each parameter, so the double disks fit for
sufficiently close centers. The law is
unchanged by common rotations. At every fixed
point on the unit circle this gives independent
area disks for $1+z_l,y_T$. Apply Theorem 1 of
#pa with the right side of (27) as Borel
majorant. The parameter densities are
at most $P$, their moduli bounded, and each
column uses at most two radicals with bounded
degrees. The rank is three and the sign sum
has the bound on page thirty-six. Thus the
average and $T(0)$ are at most $n^(O(N/delta))$.

Conservation of number in disjoint neighborhoods
of any finite set of physical lifts and
continuity of the weight pass the estimate
to the original strengths with local complex
multiplicities. Allowing both heights and
adding the site-plane count proves Theorem 2.

The proof retains the separation of triples
from the remaining levels, the fixed power
margins, and (4). Exact reversal with matched
weights prevents the jet surjection used
here. It need not imply any corresponding
growth in the physical count.
