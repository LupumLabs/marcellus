#set document(title: "Deterministic Coulomb counts on lines and circles in a plane")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let pc = link("maxwell-plane-chart.typ")[plane chart]
#let wt = link("maxwell-carrier-weights.typ")[weighted cycle argument]
#let tp = link("maxwell-two-line-probe.typ")[two-line probe estimate]
#let mp = link("maxwell-meridian-pencil.typ")[meridian pencil]
#let ax = link("maxwell-line-growth.typ")[axis formula]
#let mask = link("maxwell-contact-masks.typ")[contact masks]
#let av = math.op("Avg")
#let PP = math.bb("P")
#let calI = math.cal("I")

= Deterministic counts on several lines

Place $n$ distinct sites $p_i$ in the unit disk of a
plane. Give them real strengths $q_i$ of either sign.
We count the off-site zeros in all of $RR^3$ of
$
                  sum_i frac(q_i (X-p_i),norm(X-p_i)^3) .
$
Here are three consequences of the argument below.
In these examples assume $n^(-A)<=abs(q_i)<=1$ and
rational site coordinates with numerators and denominators
of size at most $n^A$, for fixed $A>=1$.

+ On *two lines*, parallel or intersecting, with
  no four sites on a circle, the number of equilibria
  is polynomial in $n$ if the sites span the plane.
  The same holds on any fixed number of lines if
  every collinear triple lies on one of the lines.
+ Two lines can also carry *quadratically many*
  four-site circles while admitting the same polynomial
  conclusion. We give a family with a shared negative
  power at the line intersection.
+ Allow *any collinearities* with no four sites on
  a circle. If the sites span the plane, the count
  in a ball of radius $n^A$ about the origin is at
  most $exp(O_(A)(sqrt(n) log n))$. This order of bound
  holds in all of space if the total charge or the
  dipole moment has magnitude at least $n^(-A)$.

All these counts include singular equilibria.
The first permits arbitrary locations of the line
intersection. The general theorem allows very weak
charges, exact incidences and additional sites under
conditions specified below.

#pagebreak()
= Geometry and scope

Identify the plane with $RR^2$. For now take $n>=3$
and assume the sites span this plane. Normalize
$max_i abs(q_i)=1$ and take $q_i!=0$. Set
$
              B_i=log(1/abs(q_i)) .
$
Removing zero charges only enlarges the domain of the
field. If the active sites are collinear, rotation about
their line confines isolated zeros to the axis.
Restriction there gives a rational equation of degree
at most $2n$ on each complementary interval, nonzero
by its poles. See the #ax for a finer count including
off-axis circles. A single charge has no equilibria.

Take $H>=log(n+2)$ such that the following nonzero
quantities are at least $e^(-H)$ in absolute value.

- Pairwise distances and double triangle areas.
- Four-row determinants with rows
  $(1,p_i,norm(p_i)^2)$.

Zero areas and determinants are allowed. Rational data
on page one permit $H=O_(A)(log n)$ by clearing a bounded
number of denominators in each test. Call a line
*rich* with at least three labels and a circle *rich*
with at least four. Each is a set of all its labels.
These sets form a finite list $calI$. Every four
labels with zero determinant lie on a line or a circle.
Indeed a nontrivial linear combination of the four
column functions is a line or circle equation if it
vanishes at four distinct points.

The #tp allows arbitrary strengths and weaker geometry
on two lines, with one strength averaged. We keep every
strength fixed. The #mp concerns critical points and
singular sets of contractions on a single meridian.
Here the main step compares distance scales *between*
sites in the complexified equations. We combine it with
the #ann, #pc and #wt.
The polynomial in our second test plays a role
similar to the #mask, now acting on both line
and circle contacts in the planar projection.

#pagebreak()
= Cycles of labels

Choose disjoint directed cycles on some of the labels.
Use at least two labels per cycle. Write $E$ for the
edges, $b$ for the number of cycles and $s$ for the
number of omitted labels. A two-cycle uses both
orientations. Let $kappa>=1$ bound the number of
edges crossing any threshold set
$
  {i: abs(a norm(p_i)^2-2 p_i dot y+D)<=R} ,                  quad (1)
$
where $a,D in CC$, $y in CC^2$, $R>=0$. A crossing
has just one endpoint in the set. These tests include
membership in any one line or circle.

Use weights $w_i>=0$, zero at omitted labels, with
sum on each cycle equal to its length. Fix a starting
point on each cycle. Put
$
  Delta=max_"prefix" abs(sum_(i " in prefix") (w_i-1)),
   quad B_*=max_i w_i B_i , \
  K=s+b+kappa (1+Delta) H+B_* .                               quad (2)
$
The maximum includes the empty prefix. For a set
$I in calI$ let $c(I)$ count the crossings of $I$ and
put
$
       A(I)=frac(c(I),2)+sum_(i in I " retained") (w_i-1) .
                                                                    quad (3)
$
Thus $A(I)$ is the weight of $I$ minus the number
of directed edges entirely inside it.

For a single cycle on arbitrary planar sites we can
take $kappa=O(sqrt(n))$ by the low-crossing construction
on the last page of the #pc. On a line use parameter
order. Squaring the modulus in (1) gives a polynomial
test of degree at most four. The number of crossings
is bounded by an absolute constant. On finitely many
rational arcs of bounded degree one likewise has a
bounded number per arc, by clearing denominators.
In all cases we may concatenate orders at the cost
of one edge per join.

#pagebreak()
= The count and an optional polynomial

*Cycle theorem.* If $A(I)<=0$ for every $I in calI$,
the number of isolated real equilibria is at most
$
                               exp(C K) .                   quad (4)
$
All constants $C$ in the theorem are absolute.

Here is a more general test. Use coordinates
$(h,D,x)$ on $CC^4$ with $x in CC^2$ and
$
        g_i=h norm(p_i)^2+D-2 p_i dot x .
$
For $I in calI$ let $z_I in PP^3$ be the common zero
of its $g_i$. Three distinct labels have independent
rows. For a line $u dot p=t$ and a circle of center
$c$ and radius $R$, respectively, the points are
$
          [0:2t:u], quad [1:norm(c)^2-R^2:c] .
$
Let $P(h,D,x)$ be homogeneous of degree $d>=1$,
with coefficient sum in absolute values at most
$e^(d H_P)$, where $H_P>=H$. Require
$
     abs(P(1,D,x))>=e^(-d H_P) max(1,D)^d
                  quad (x in RR^2, D>=norm(x)^2) .          quad (5)
$
Write $rho(I)$ for the order of vanishing of $P$ at
$z_I$, allowing order zero. For any probability
weights $nu_i$ on all labels and $lambda>0$, assume
$
          A(I)<=lambda (rho(I)-d nu(I))
                  quad (I in calI) ,                         quad (6)
$
where $nu(I)=sum_(i in I) nu_i$. The bound becomes
$
       exp(C(K+lambda d (H_P+max_i nu_i B_i))) .              quad (7)
$
We include (4) as the case $lambda=0$, dropping the
polynomial. If (6) is strict on all rich circles,
including vacuously when there are none, the bound
counts *all* equilibria. It suffices for (5) to hold
at the positions being counted, as detailed below.


#pagebreak()
= Blocks with common incidences

Group together labels belonging to precisely the
same members of $calI$. Use any cycles within these
groups, also allowing omissions. Then $A(I)=0$ for
every $I$. Indeed each cycle is contained in or
disjoint from $I$, and its weights have the
prescribed sum. In particular (4) applies.

Suppose there are no rich circles and that $r$
distinct lines contain all collinear triples.
Use just the rich ones among these lines. At most
$binom(r,2)$ labels are on two or more of them.
Omit such labels. Order the rest on each rich
line by position. There is one further group of
$m$ labels on no rich line, which can use the
low-crossing order. Drop any singleton groups.
If $B_i<=H$ for all $i$, take $w_i=1$ on the cycles.
The count in all of space is at most
$
         exp(C((1+r+sqrt(m)) H+r^2)) .                        quad (8)
$
In particular there can be arbitrary additional
sites as long as they create no new rich lines or
circles. The $r^2$ can be replaced by the actual
number of labels on multiple rich lines. If the
sites lie on two lines then every collinear triple
lies on one of the two, and at most four labels
can be on neither rich line.

For very weak charges call a label strong when
$B_i<=H$. On each retained cycle suppose every
run of $l$ consecutive labels contains a strong
one, with $l$ at most the length of that cycle.
Pass each unit of weight to the next strong label,
keeping it at its starting label if strong already.
Then $w_i<=l$, $B_*<=l H$, and $Delta<=2l$ since
at either end of a prefix at most $l$ units can
pass across the cut. Thus we can replace $H$ by
$l H$ in (8) for these orders. Omitted strengths
are arbitrary. In particular bounded gaps allow
arbitrarily small nonzero strengths.

#pagebreak()
= Complex lifts

Replace the strengths by complex parameters $a_i$ with
$
             1/(2n)<= abs(a_i/q_i)<=2n .
$
Hereafter $E_0$ in inequalities denotes $exp(C H)$
with a changing absolute constant. Norms are
Hermitian and dot products bilinear.

At a real position $X=(x,Z)$ take $D=norm(x)^2+Z^2$.
For $Z!=0$ the normal equation and then the two
other equations give precisely
$
 Q_i=D-2 p_i dot x+norm(p_i)^2, quad r_i^2=Q_i!=0, \
                 sum_i frac(a_i,r_i^3)(1,p_i)=0 .            quad (9)
$
Here the physical radicals are positive. Use
$x,D$ as independent complex coordinates, allowing
all choices of roots. The map forgetting $Z$ is
locally invertible at $Z!=0$, of degree at most
two. Row operations above preserve local
multiplicities there.

For the in-plane count, identify the sites with
complex numbers $u_i$. Use independent $z,t in CC$,
with $t=overline(z)$ at real points. Put
$
 L_i=z-u_i, quad N_i=t-overline(u_i), quad
 Q_i=L_i N_i, quad r_i^2=Q_i!=0, \
       sum_i frac(a_i,L_i r_i)=sum_i frac(a_i,N_i r_i)=0 . quad (10)
$
As in the #pc these are the two complex partial
derivatives up to constants. The real normal
equation is automatic here. In both systems
the radical equations are locally solvable,
so the remaining square systems define the usual
local complex multiplicities at isolated points.

We first prove the estimates needed on these
two affine sets. No uniform bound on the size
of a complex position is assumed.

#pagebreak()
= A single small scale in (9)

Set $S=max(1,abs(D),norm(x))$, $M=max_i abs(Q_i)$.
Always $M<=4S$. If all sites lie on a circle
we treat them separately on the next page.
Otherwise there are four independent rows, so
$S<=E_0 M$ by inversion. Indeed the sites span
the plane and are not on one circle.

Any three distinct rows of $g_i$ are independent
with a right inverse of norm at most
$E_0$. For a noncollinear triple use the area.
On a line parameterized by arclength $t$, the
restrictions of the column functions span
$1,t,t^2$, with bounded changes of coordinates
using the foot from zero. Apply the Vandermonde
formula and separation. Thus values at three
labels on a rich line or circle determine the
restriction to all its labels with coefficients
bounded by $E_0$. This also follows by taking
their row span, whose kernel is $z_I$.

Take a sufficiently large absolute $C_0$. If
some three labels of a rich set $I$ all have
$abs(Q_i)<e^(-C_0 H) M$, then
$
       m=max_(i in I) abs(Q_i)<= E_0 e^(-C_0 H) M ,
       quad abs(Q_j)>=M/E_0 quad (j in.not I) .              quad (11)
$
For the second inequality use the three small
rows and $j$. They form an independent quartet
by the formula for $z_I$. The bounds $E_0$ here
are fixed before choosing $C_0$. The set $I$ is
unique since any three of these small rows
determine the contact point, and every small
label lies in $I$. In this case give its labels
scale $m$ and all others scale $M$. Put
$T=log(M/m)$.

Otherwise give every label scale $M$ and put
$T=0$. At most three distances $abs(Q_i)$ are
below $e^(-C_0 H)M$ then, since any four such
rows would be dependent and hence in a rich set.

#pagebreak()
= Relative depths of individual labels

Write $M_i$ for the assigned scale,
$d_i=log(M_i/abs(Q_i))>=0$. We claim that
$
  d_i<=C(H+B_i), quad
        |{i:d_i>C H}|<=3 .                                   quad (12)
$
The second bound for the small scale in (11)
follows by the same three-row interpolation on
$I$. Outside $I$ use (11). If all sites lie on
a circle, take scale $M$ for everyone and $T=0$.
Again at most two labels can have depth above
$C H$. Here $S<=E_0 M$ may fail.

For the first bound at $i$, take the set
$
 J={j: abs(Q_j)<=exp(C_(1)(H+B_i)) abs(Q_i)}
$
with $C_1$ sufficiently large. The column $(1,p_i)$ in (9)
lies in the span of the others from $J$. Otherwise
its distance from that span is at least $1/E_0$
by separation and the area bounds, using a basis
from the other columns. Projecting onto the
orthogonal complement would give
$
 frac(e^(-B_i),2n E_0)<= 4n^2 exp(-3 C_(1)(H+B_i)/2) ,
$
which is impossible. Thus $J$ contains at least
three labels. If it has just three they are
collinear.

If $J$ contains four independent rows of $g_i$,
inversion proves (12). Otherwise it is contained
in one rich set $J'$ by the three-row property,
and
$
        max_(j in J') abs(Q_j)
            <= E_0 exp(C_(1)(H+B_i)) abs(Q_i).
$
If the left side is at least $e^(-C_0 H) M$
this suffices. If smaller, (11) applies with
$I=J'$, again proving the claim. The all-circle
case uses the first alternative here.

#pagebreak()
= Depths in the plane

For (10) use scale $M=max_i abs(Q_i)$ throughout,
with $T=0$. Normalize
$
       alpha_i=frac(abs(L_i),1+abs(z)), quad
       beta_i=frac(abs(N_i),1+abs(t)) .
$
All are at most one. At most one $alpha_i$ can
be below $1/E_0$, by pair separation for bounded
$z$ and the triangle inequality for large $z$.
Likewise for $beta_i$. Hence the second assertion
in (12) holds with at most two deep labels.

To prove the first assertion, suppose $alpha_i$
is small. All other $alpha_j$ are at least
$1/E_0$. After common rescaling the two rows have
terms of absolute values
$
 abs(a_j) alpha_j^(-3/2) beta_j^(-1/2) , quad
 abs(a_j) alpha_j^(-1/2) beta_j^(-3/2) .
$
If no other label has small $beta_j$, all the
other terms in the first row are bounded by $E_0$.
Otherwise call the unique such label $k!=i$,
so $beta_i>=1/E_0$. The second row gives
$
 abs(a_k) beta_k^(-3/2)
            <=E_0 (1+abs(a_i) alpha_i^(-1/2)) .
$
Consequently in either case the first row gives
$
  abs(a_i) alpha_i^(-3/2)
             <=E_0 (1+abs(a_i) alpha_i^(-1/2)).
$
After absorption for small enough $alpha_i$,
$alpha_i>=exp(-C(H+B_i))$. Interchanging factors
proves the same bound for $beta_i$. This gives
(12).

In particular the system at fixed strengths is
finite. Every $1/L_i$ and $1/N_i$ is bounded.
On a complex algebraic curve such regular
functions would be constant, by extension to the
compact normalization. This would fix $z,t$ and
all but finitely many choices of roots.


#pagebreak()
= The cyclic product

In both systems use
$
 U=frac(product_(i arrow.r j in E) abs((r_i+r_j)/2)^2,
            product_i abs(r_i)^(2w_i)) .
$
Let $tilde(d)_i=min(d_i,C_2 H)$, where $C_2$ is
large enough in (12). For either choice of scales
we have
$
   sum_(i arrow.r j in E) abs(tilde(d)_i-tilde(d)_j)
                                      <= C kappa H .          quad (13)
$
Indeed a threshold of $tilde(d)_i$ uses one test
of (1) for labels of each scale. Allow also
the crossing edges of $I$, another test. Integrate
the resulting $3 kappa$ bound on $[0,C_2 H]$.
Membership with a strict inequality also uses
such a test since the list is finite.

Give the radicals independent uniform signs $sigma_i$.
Then, omitting the last term below if $T=0$,
$
 av_sigma U(sigma r)
        <= 2^(s+b-n) exp(C K + A(I) T).                     quad (14)
$
The mean of the squared numerator on an independent
edge is $(abs(Q_i)+abs(Q_j))/4$, at most
$max(abs(Q_i),abs(Q_j))/2$. The relative signs
are independent subject to one product constraint
per cycle, so conditioning costs $2^b$.

To estimate the remaining product put
$F_i=M_i exp(-tilde(d)_i)>=abs(Q_i)$. Replacing
the distances in the numerator bound by these larger
values, we need an upper bound for
$
 sum_(i arrow.r j in E) log max(F_i,F_j)
                  - sum_i w_i log abs(Q_i) .                 quad (15)
$
The same estimate without the power of two applies
pointwise to $U$, also if we replace any edge
numerator $(r_i+r_j)/2$ by either endpoint.

#pagebreak()
= The cost of one cut

Write each log maximum in (15) as the half sum
plus half the absolute difference. The half sums
give one copy of $log F_i$ per retained label.
The differences cost at most
$
             C kappa H + c(I) T/2
$
by (13) and the definition of the two scales.
In the denominator replacing $log abs(Q_i)$ by
$log F_i$ incurs the extra cost
$
  sum_i w_i (d_i-tilde(d)_i)
        <= C((1+Delta) H+B_*) ,
$
since at most three terms contribute by (12) and
$w_i<=1+2 Delta$. Finally
$
  sum_(i " retained") (1-w_i) log F_i
    = T sum_(i in I " retained") (w_i-1)
       + sum_(i " retained") (w_i-1) tilde(d)_i .
$
The last sum has absolute value at most $C Delta
kappa H$ by summation by parts using the prefix
bounds and (13). The total coefficient of $T$ is
exactly (3). This proves (14).

At positive physical radii we have, for both
systems,
$
                         U >= exp(-C K) .                    quad (16)
$
Here apply the estimates with the single scale
$M=max abs(Q_i)$ even in (9). At real points at
most one label is below $e^(-C_2 H) M$ by site
separation for bounded positions and comparability
for large positions. If present, increase this
one radius in the numerator to $sqrt(F_i)$. All
others are at least as large, so this costs at
most two per affected linear factor. The denominator
can only increase with the same change, which helps
the lower bound. Apply the arithmetic-geometric
mean on each changed edge and each unchanged edge,
then the same summation by parts to the resulting
$sum_(i " retained") (1-w_i) log F_i$.

#pagebreak()
= An additional polynomial

If all sites lie on one circle, (9) has no
isolated physical off-plane zeros. Indeed scale
the differences $(D,x)-(norm(c)^2-R^2,c)$ from
its contact by a positive number near one. This
scales all $Q_i$ together, preserving the equations
and the strict inequality $D>norm(x)^2$. For
$n>=4$ the strict test on that circle cannot hold,
as $A(I)=0$, $nu(I)=1$, $rho(I)<=d$. For $n=3$
the three columns in (9) are independent and
there are no solutions. We may thus assume in
the remaining argument for (9) that $S<=E_0 M$.

Multiply $U$ in (9) by
$
          W=lr((frac(abs(P(1,D,x)),
                    product_i abs(Q_i)^(d nu_i))))^lambda .
$
Use $W=1$ if $lambda=0$ or in (10). By (5),
$W>=exp(-C lambda d H_P)$ on the physical
positions of interest. At complex lifts put
$B_nu=max_i nu_i B_i$. By (12),
$
   sum_i nu_i log abs(Q_i)
      >= log M - nu(I) T-C(H+B_nu) .
$
If $T>0$, the vector $(1,D,x)$ lies within
$E_0 m$ of the line representing $z_I$ by the
three-row estimate. Expand $P$ about its orthogonal
projection to that line. All orders below $rho(I)$
vanish there by homogeneity, even if the projection
is zero. Thus
$
      abs(P(1,D,x)) <= e^(C d H_P) M^d exp(-rho(I) T)
$
by the binomial formula. This estimate holds also
for $T=0$ with the last factor one. Consequently
$
   log W <= C lambda d (H_P+B_nu)
                    -lambda (rho(I)-d nu(I)) T .               quad (17)
$
As before every term involving $I$ is dropped at
$T=0$.

#pagebreak()
= Complex curves through real points

Write $K'=K+lambda d(H_P+B_nu)$ with the last
term dropped in (4). From (6), (14), (17),
$
      av_sigma (U W)(sigma r)<= 2^(s+b-n) exp(C K') .        quad (18)
$
Pointwise $U W<=exp(C K')$, even with arbitrary
edge numerators replaced by endpoints.

Fix strengths. On any irreducible complex curve
of (9), every such bounded test is constant.
Indeed the test is a product of absolute powers
of meromorphic functions on the compact normalized
curve. It is identically zero or at each missing
point a nonnegative power of the absolute local
parameter times the modulus of a nonzero holomorphic
unit, using local logarithms for the units. The
power is nonnegative by boundedness. The extension
is subharmonic and hence constant.

Through a selected physical point these tests are
positive. Using two choices of endpoint on one
edge shows that $abs(r_i/r_j)$, hence $Q_i/Q_j$,
is constant along the curve on that edge. With
three labels in one cycle this imposes two real
affine equations on $(D,x)$ using their ratios at
the point. They are independent by independence
of the three rows of $g_i$ and the existence of
the common affine solution. Thus the curve projects
into a real affine line complexified. Locally all
radicals are analytic functions of the line
parameter and their values at the real point
are positive. Their equations (9) hold identically
there by the one-variable identity theorem.
The line therefore gives a real arc through the
point since $D>norm(x)^2$ persists.

Every positive-dimensional component through a
point contains an algebraic curve through it,
by taking sections. Thus with such a cycle every
isolated real equilibrium under consideration
is complex isolated on its lift.

#pagebreak()
= Strictness and finiteness

If every circle inequality in (6) is strict, no
curve of (9) goes through a selected physical
point. Indeed on such a curve at least one $Q_i$
is nonconstant, since three noncollinear labels
determine $D,x$ from their values. A nonconstant
meromorphic function on the compact normalization
attains zero. Equivalently, its affine image
is constructible and cofinite, so there must
be lifts with $abs(Q_i)$ arbitrarily small. We
do not require that the zero itself lie in the
affine image.

As $abs(Q_i)$ tends to zero, (12) forces its
assigned scale to tend to zero at the fixed
strengths. But $M>=1/E_0$. A line scale $m$ is
also at least $1/E_0$, since on a line the
restriction of $Q$ to its parameter is a *monic*
quadratic and three values recover the leading
coefficient with coefficients bounded by $E_0$.
Thus after passage to a subsequence a rich circle
is selected in (11) and $T$ tends to infinity.
Its strict inequality makes $U W$ tend to zero
by the pointwise versions of (14) and (17).
This contradicts constancy and positivity.

Without strictness or a cycle of length at least
three, use the elementary real bound $exp(C n)$
if needed. Indeed after clearing positive
denominators, repeated elimination of a square
root in a sign test for $a+b sqrt(Q)$ uses the
signs of $a,b,a^2-Q b^2$. Reducing all other
radical powers after each step gives $exp(C n)$
tests of degree at most $exp(C n)$ in three
coordinates. The real algebraic component bound
in fixed dimension gives $exp(C n)$ isolated
points, as on page three of the #tp. With all
cycles of length two, $s+2b=n$, so this is within
(4) or (7).


#pagebreak()
= Averaging the signs

Consider each of (9) and (10) separately. Off
a proper algebraic subset of strengths there is
a constant finite number of simple lifts, possibly
zero. Indeed on the open set of nonzero radicals
they form a smooth incidence of dimension $n$,
since the rows in the strengths have full rank.
In (9) this uses the plane span. Proportionality
in (10) would give $overline(u_i)=c u_i+c'$ for
all $i$, contradicting the same span. Use regular
values of the projection and constructibility,
as in the #ann. Shrink the good open set to be
invariant under all independent changes of sign.
The number of lifts is at most $2^n (4n)^3$ by
Bézout using the quadratic rows and clearing
the denominators by nonvanishing factors.

Sum $U W$ over the lifts, obtaining $f(a)$ on
this good set. The list continues locally by
simplicity and constancy of the count. Thus
$f$ is continuous and separately subharmonic,
since each test is locally the absolute value
of a holomorphic function times a nonnegative
power of another holomorphic modulus. Changing
$a_i,r_i$ by the same signs permutes the lifts
between the inputs. Hence (18) gives
$
                  av_sigma f(sigma a)<=exp(C K') .
$

Take a good input $a^0$ arbitrarily close to $q$.
Use $a_i=a_i^0 z_i$ with $1/n<=abs(z_i)<=n$.
Remove the sign averages successively by the
one-variable comparison on page eight of the
#ann. Each step bounds the value at one by the
two-sign mean bound throughout the annulus times
$1+4/(n+1)$. Every line through a good input
has just finitely many excluded values, and
sign translates are simultaneously good.
The total factor is at most $e^4$.

#pagebreak()
= Limits and a radius bound

For any finite sample of complex isolated physical
lifts at $q$, conservation of number in disjoint
neighborhoods preserves the sum of the local
multiplicities at nearby good inputs. Take the
neighborhoods small enough that the test is at
least half the lower bound from (16) and (5).
The sign comparison gives the claimed bound
for the sample, including the at most two
choices of the normal coordinate in (9).
This proves (4) and (7). Where the isolation
argument applies the count includes complex
local multiplicities in the indicated systems.
The argument used (5) only at the sample.
Thus we can also count just the isolated real
equilibria satisfying (5), or all satisfying
it in the strict case.

Here is an application requiring no restriction
on collinear triples. Assume no rich circles
and $B_i<=H$ for every label. Use one cycle,
$w_i=1$, and give $nu$ mass $1/3$ at each vertex
of any noncollinear site triangle. For equilibria
of norm at most $e^R$, $R>=0$, use
$
         P=h, quad d=1, quad H_P=H+2R,
                              quad lambda=2 kappa .
$
Every rich line has $rho(I)=1$, $nu(I)<=2/3$,
$A(I)<=kappa/2$. Thus the count in the ball is
$
                           exp(C kappa (H+R)).                quad (19)
$
For in-plane equilibria alone the proof always
gives $exp(C K)$ in the entire plane, independently
of (6), since no polynomial is used in (10).

At an off-plane real equilibrium of norm $r>=4$,
multiply (9) by $r^3$. The factors $r^3/r_i^3$
are $1+O(1/r)$ uniformly. Hence
$
      abs(sum_i q_i)+ norm(sum_i q_i p_i) <= C n/r .
$
If the left side is at least $e^(-R)$, replacing
$R$ by $R+C H$ in (19) counts the whole space.
This proves the last assertion on page one.

#pagebreak()
= Many lines through a few centers

Suppose again there are no rich circles. Let
$c_1,...,c_l$ be points with $norm(c_j)<=e^H$ such
that every rich line passes through at least one.
We may take $l<=n^2$ by dropping unnecessary
points. Assume $B_i<=H$. Suppose $l>=1$ and
there is a probability $nu$ with
$
                  l nu(I)<=1-eta quad (I in calI)
$
for $0<eta<=1$. Then with a single cycle as
above the count in all of space is at most
$
                      exp(C kappa l H/eta) .                 quad (20)
$
Indeed use
$
   P=product_(j=1)^l (D-2 c_j dot x+(1+norm(c_j)^2)h).
$
Each factor at a physical point equals
$1+norm(x-c_j)^2+Z^2$. It is at least
$max(1,D) e^(-C H)$ by the triangle inequality,
so $H_P=C H$ suffices for (5) and the coefficient
bound. The factor indexed by a point on a rich
line vanishes at its projective contact.
Take $lambda=kappa/eta$ in (6).

For one center the triangle measure on page
sixteen always works with $eta=1/3$. This
includes arbitrarily many rich lines through
one point. For several centers the uniform
measure suffices if no line contains more than
$n/(2l)$ sites. These conclusions can differ
from (8), where a line carrying just three
sites can already cost one cycle.

The same polynomial method can include finite
circles. A rich circle of center $c$ and
radius $R$ has $norm(c)+R<=e^(C H)$ by the
area bound, and $R>=e^(-C H)$ by pair separation.
Use $R^2$ in place of one in its factor.
The lower bound with a changed constant persists,
and the factor now vanishes at the circle contact
as well as at every line contact through $c$.

#pagebreak()
= Matched products on two lines

Use two distinct lines through the origin, with
unit directions chosen on them. Denote the signed
axial parameters by $a_i$ and $b_j$ on the two
lines, allowing also a site at the origin. A rich
circle has exactly two nonzero labels on each line.
Writing its equation as
$
            norm(p)^2 - 2c dot p + omega = 0 ,
$
the common power at the origin must satisfy
$
             omega=a_i a_(i') = b_j b_(j') .                 quad (21)
$
Conversely such a match determines the two
projections of $c$ by the two sums of roots,
and hence a unique circle. Its radius is positive
because it contains distinct points.

Suppose $B_i<=H$ and that the $k$ distinct matched
products in (21) are all negative and satisfy
$abs(omega)>=e^(-H)$. For $k<=n/8$ the count of
all equilibria is at most
$
                       exp(C(1+k) H) .                       quad (22)
$
For $k=0$ use (8). Otherwise use one ordered cycle
on the nonzero sites of each line, omitting the
origin. Each line has at least two such sites.
Take unit weights on retained labels, uniform
$nu$ on all labels, and
$
                    P=product_omega (D-omega h) .
$
Here $H_P=C H$ works since at physical points
each factor is $D+abs(omega)$. The order at
each rich line contact is $k$, since both lines
pass through the origin. Also $A(I)=0$ there.
On a rich circle $rho(I)>=1$, $k nu(I)=4k/n<=1/2$
and $A(I)<=4$, as only four labels lie on it.
Thus $lambda=10$ gives (6) strictly at every
circle. The count follows. The negative powers
can coexist with arbitrarily many exact
collinear triples on both lines.

#pagebreak()
= A quadratic family of circles

Use perpendicular axes and $n=4m$, $m>=2$.
Before a common scaling by $1/3$, take on them
the respective pairs
$
  a_l,-1/a_l, quad a_l=1+frac(l,10m), \
  b_j,-1/b_j, quad b_j=2+frac(j,100m^3),
             quad 1<=l,j<=m .
$
On the first axis a positive product of distinct
parameters belongs to $[1/1.1^2,1.1^2]$.
On the second it is at least four or at most
$1/4$. Negative products have absolute values
given by ratios within each list. A nonunit
ratio in the first list differs from one by at
least $1/(11m)$, while every ratio on the second
differs by at most $1/(200m^2)$. The only common
product is therefore $-1$ before scaling, or
$-1/9$ after scaling. Each pair on one axis
matches every pair on the other and the $m^2$
circles are distinct.

All sites have polynomial-size rational data, so
(22) is polynomial for magnitudes between $n^(-A)$
and one. The strength signs are unrestricted.
One may even distribute the cycle weights to
strong labels as on page five, using bounded gaps.
For this last assertion choose $nu$ uniform just
on strong retained labels. Their number is at
least $n/l$ when the gap bound is $l$. Thus the
circle masses are at most $4l/n$ and the losses
$A(I)$ on circles are at most $4l$. For $n>=8l$
take $lambda=10l$, and use (7). For the finitely
many smaller sizes at fixed $l$, the same
isolation argument for the unit weights and
uniform $nu$ still applies without a strength
margin, and Bézout bounds the count.

The proof is deterministic throughout. It
requires neither an interval of permissible
strengths at the real input nor a lower bound
on the distance between equilibria.


#pagebreak()
= What changes at positive power

Change the pairs in the example to $a_l,1/a_l$
and $b_j,1/b_j$. The same interval and ratio
comparisons give a unique shared power, now
$omega=1/9$ after scaling. We show that (4) or
(7) with the global condition (5) necessarily
has $s+b>=2m-4$ here. This is a restriction on
these tests alone. No lower bound for equilibria
follows.

Write $C_(i j)$ for the circle meeting matching
pair $i$ on the first axis and pair $j$ on the
second. In the chart $h=1$, their contacts form
an $m$ by $m$ rectangular grid in $D=omega$.
Indeed each coordinate of the center is half
the sum of the scaled pair on that axis. The
sums within either list are distinct by strict
increase of $t+1/t$ for $t>1$.

The polynomial $P(1,omega,x)$ is nonzero by (5)
at $x=0$. Its degree is at most $d$. The sum
of its vanishing orders at grid points is at
most $m d$. To see this, divide out each full
horizontal row factor to its multiplicity.
Each division costs $m$ orders and reduces the
degree by one. Apply the one-variable degree
bound on each row to the remainder. Restriction
cannot decrease the individual orders, so
$sum_(i,j) rho(C_(i j))<=m d$. Every label belongs
to $m$ of the circles. Thus (6) forces
$
             sum_(i,j) A(C_(i j)) <= 0 ,
$
also required directly in (4).

In (3) the sum of weights over these circles
is $m(4m-s)$. An edge within one pair counts
as internal $m$ times. There are at most $2m+b$
such edges, since the second edge in a pair
requires a two-cycle. Any other edge counts at
most once, giving at most $4m$ further incidences.
Consequently $0>=m(2m-s-b-4)$, as claimed.
