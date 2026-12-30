#set document(title: "Folded coordinates at all amplitudes")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let cu = link("maxwell-folded-cubes.typ")[the cube estimate]
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pa = link("maxwell-pivot-area.typ")[the largest minor estimate]
#let am = link("maxwell-folded-amplitudes.typ")[growing support]
#let ps = link("maxwell-parabolic-strip.typ")[angular normalization]

= Folded coordinates at all amplitudes

Consider signed Coulomb charges on the parabola
$(T,T^2,0)$ at $T=plus.minus a_i$ with
$0<a_1<dots<a_m<=1$. Put
$
 n=2m, quad u_i=a_i^2, quad
 q_(i,plus.minus)=plus.minus b_i+sigma D_i ,
$
where $b_i,D_i$ are real, $max_i abs(D_i)=1$
and $0<sigma<=1$. We count physical equilibria
off the plane of the sites.

For #cu we took $sigma$ very small. Here we
allow the full range. The extra test is on
nonreal choices of a cube root. It holds for
random odd strengths with high probability
simultaneously for all choices of the even part.
We still allow a common value of $D_i^3/(a_i b_i)$
on all levels with $b_i!=0$.

There is another issue at large amplitude.
Taking $sigma D_i$ close to $b_i$ or $-b_i$ may
make one signed strength arbitrarily small.
We prove a bound allowing this on every level.
If the small strengths occur in bounded runs,
the subexponential estimate for the random
examples survives at all amplitudes, including
exact zeros. For unrestricted runs we give an
explicit cost, at worst an extra $2^(n/2)$ on
the geometries with only complete quartets.

The proof uses the interpolation in #cu and a
modified cycle of radicals. These are paper
results with restrictions on the arrays.

#pagebreak()
= Geometry and strong nodes

Fix $A,B,E>=1$. Require
$
 abs(T-T')>=n^(-A) quad (T!=T'), quad abs(q_T)<=2 .
$
Call a signed node *strong* if $abs(q_T)>=n^(-A)$,
and *weak* otherwise. Write $cal(S)$ for the strong
set and $N_s$ for its size. Require at least one
strong signed node on each level. There is no
positive lower bound on the weak strengths.
A zero strength may be kept with its distance
radical in the equations.

As in #cu, for any four distinct signed nodes $I$
with sum of modulus at most $n^(-B)$ require two
complete levels or
$
 min_(epsilon in {1,-1}^I)
      abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta .
$
Take $delta=1$ if only complete levels occur.
Otherwise take $C_* h log n<=delta<=1$ where
$h$ is now the largest gap of the ordered
$arccos T$ for $T in cal(S)$ including the
endpoints $0,pi$. Thus the quartet condition
uses *all* nodes and the mesh uses strong nodes.

Read the signed nodes cyclically in increasing
order, including the edge from last to first.
For each strong node $T$ let $j_T$ count the
weak nodes immediately following it before
the next strong node. Choose any integer $b>=0$
and put
$
             r=sum_(T in cal(S)) (j_T-b)_+ .                  quad (1)
$
We will pay for $r$ signs and use multiplicative
loss $b+1$ in the exponent of the cube estimate.
Both quantities may grow.

#pagebreak()
= Which levels enter the tests?

Use a set $J$ of levels satisfying
$
    abs(b_i)>=n^(-A)/2 quad (i in J), \
    abs(sigma D_i)>=n^(-A)/2 quad (i in.not J).
$
For example take all levels satisfying the first
inequality. The second then follows from the
strong node on each level.

On $J$ alone use (1) on page two of #cu to
form $H_i,H_(i j),Lambda$ with weights
$
              A_i=a_i b_i, quad alpha_i=abs(A_i)^(2/3) .
$
Use this notation $A_i$ on the other levels
as well. For $0<rho<=1$ and $K>=1$, require
every closed axis-parallel cube of side $rho$
to contain at most $K$ of the ordered points
$
              (u_i,u_j,H_(i j)/Lambda), quad i,j in J,
                                      quad i!=j .
$
The test is empty for fewer than two levels.
Take $Lambda=1$ in that case.

For each $i<j$ in $J$ require either
$
       max(abs(D_i),abs(D_j))>=exp(-n^M)                      quad (2)
$
or the following condition for every nonreal
$w$ with $w^3=-A_j/A_i$ and every exterior sign
choice. Use *all* exterior levels $l!=i,j$ and put
$
 s_l^2=(u_l-u_i)(u_l-u_j), quad
 lambda_l=frac(1,s_l^2)+frac(w^2-1,(u_j-u_i)(u_l-u_j)).
$
Require
$
 max_(0<=k<=3)
 abs([U^k] sum_(l!=i,j) frac(2A_l,s_l^3)
                     (1+lambda_l U)^(-3/2))>=exp(-n^E) .      quad (3)
$
The powers in the sum start at one. There is
no such requirement at the real cube root.

#pagebreak()
= The bound

Set
$
        L=ceil(K (log n)/rho), quad L'=(b+1)L .
$
*Theorem.* Fix positive constants $C_*,M$ sufficiently large and
$c>0$ sufficiently small in terms of $A,B,E$.
For sufficiently large $n$ and $L'<=c n$, the
physical equilibria off the site plane are
complex isolated on the positive lifts. Their
number including local multiplicities is at most
$
                      2^r n^(O_(A,B,E) lr((L'/delta))) .      quad (4)
$
If $L'=o(n delta)$ we also have $2^r exp(o(n))$.
In particular the count is subexponential for
$r=o(n)$ in this latter range.

The estimate is uniform in the full range
$0<sigma<=1$ and all the other data subject to
the tests. When $J$ consists of all levels and
(3) holds throughout, the cube and coefficient
tests use only the odd part and the geometry.
When every node is strong take $b=r=0$.
For arbitrary weak runs one may always take
$b=0$ with $r=n-N_s<=n/2$. For a bound with
$r=0$ take $b$ at least the maximum run length,
subject to the size condition on $L'$.

For the random examples in #cu with a fixed
complete level geometry, we obtain with high
probability the bound
$
                    2^(n/2) exp(n^(2/3+o(1)))
$
simultaneously for all $sigma,D$ and odd signs.
We specify the sharper estimates below, including
the angular examples where the strong mesh needs
a separate check.


#pagebreak()
= Moving parameters

Use all the complex coordinates and radicals
of page four of #cu. Thus
$
 R(v)=v^2+(1-2Y)v+D, quad R_i=R(u_i), \
 Q(T)=R(T^2)-2X T, quad r_T^2=Q(T)!=0, \
               sum_T frac(q'_T,r_T^3)(1,T,T^2)=0 .            quad (5)
$
At the input use $D=X^2+Y^2+Z^2$ for real
physical positions, distinct from the notation
$D_i$. With positive radicals these equations are
equivalent to the field equations off $Z=0$ by
invertible operations, allowing two heights.
This also holds near such a lift over the complex
numbers. Keeping a zero charge with its radical
has no effect on local multiplicities because
its evaluation is nonzero off the site plane.

Take the independent complex changes
$
 q'_(i,plus.minus)=(1+xi_i)q_(i,plus.minus)+sigma y_(i,plus.minus)
                        =plus.minus b'_i+sigma D'_i , \
 b'_i=b_(i)(1+xi_i)+sigma (y_(i,+)-y_(i,-))/2, \
 D'_i=D_(i)(1+xi_i)+(y_(i,+)+y_(i,-))/2 .
$
Use disks about zero of radius $n^(-C_0 K)$
with slack, for sufficiently large fixed $C_0$.
Keep the strong set fixed during the motion.
The strong lower bounds persist with a factor
two loss and all strengths stay bounded.

Use $P$ for changing fixed polynomial bounds in
$n$ with powers depending on $A,B,E$, enlarging
powers after fixed choices when indicated. Put
$
 S=max(1,abs(X),abs(Y),abs(D)), quad u=abs(X)/S , \
 d=min_(T in cal(S)) abs(Q(T))/S, quad
       R_0=(product_(T in cal(S)) abs(Q(T)))^(1/N_s) .
$

#pagebreak()
= Selection of a quartet

For sufficiently small inverse polynomial $d$,
on solutions of (5) there is a unique quartet
of nodes with
$
        abs(Q(T))/S<=P d
$
and all remaining normalized moduli are at least
$1/P$. Also $S<=P$. Only the strong members of the
quartet are initially known to have a lower bound
$d$ on their normalized moduli.

Indeed the maximum modulus of $q'_T/r_T^3$ is
at least $(S d)^(-3/2)/P$ from the minimizing
strong node. Order these terms by decreasing
modulus. Invert the three columns of $(1,T,T^2)$
for the first three. Their inverse has polynomial
norm by the gaps, so the fourth term has modulus
at least the maximum divided by $P$. The upper
bounds on the strengths give the desired four
small evaluations.

Interpolate $Q$ as the product of the four
corresponding monic linear factors plus a cubic
of coefficient size $O(P d S)$. The definition
of $S$ gives $S<=P$ for small enough $d$. This
also gives the lower bound at all other nodes
by the gaps. The minimizing strong node belongs
to the quartet. Moreover the sum of the quartet
is $O(P d)$ since the cubic coefficient of $Q$
is zero. At a physical solution $d>=1/P$ since
four separated sites cannot have arbitrarily
small squared distances at once.

For sufficiently small fixed inverse polynomial
$u$ or smaller, the quartet has two complete
levels. Indeed $Q(-T)=Q(T)+4X T$, so the opposite
node at each small evaluation must also be in the
quartet. Conversely at a complete quartet one
has $u<=P d$ by taking this difference. All these
powers are fixed before the cutoff parameters.

#pagebreak()
= A cycle using the strong distances

Retain all strong nodes and the first
$min(j_T,b)$ weak nodes following each strong
$T$. Call this ordered cycle $cal(U)$, omitting
$r$ nodes. For $T in cal(U)$ let $pi(T)$ be its
preceding strong node, using $T$ itself for a
strong node. Put
$
      Y_0=product_(T arrow.r T' "in" cal(U))
                 abs(frac(r_T+r_(T'),2r_(pi(T)))) .            quad (6)
$
Each factor is a holomorphic modulus locally.
For $d>=n^(-C L)$ any subproduct is at most
$n^(O(L'))$, with constants allowed to depend
on fixed $C$. Also
$
                    sum_"signs" Y_0^2<=2^r n^(O(L'))           quad (7)
$
at fixed position on this range.

To see this use $a_T=max(d,abs(Q(T))/S)$ on
the cycle. The variation of $log a_T$ is
$O(1+log^+(1/d))$ by integrating crossings of
each threshold, bounded in number by the fixed
degree of the real polynomial $abs(Q)^2$ on
the real axis and the one closing edge.
For each edge use
$
         M_T=frac(max(a_T,a_(T')),a_(pi(T))) .
$
Then
$
   sum_(T in cal(U)) log^+ M_T
     <=(b+1) "Var"(log a_T) .                                 quad (8)
$
Indeed use the variation from $pi(T)$ to $T'$
along the cycle. Each basic edge is used at
most $b+1$ times. Each squared factor in (6)
is at most $M_T$, and its average over the two
relative signs is at most $M_T/2$. As in #cu,
independent edge signs cost a factor two for
the cycle relation, proving (7).

#pagebreak()
= Upper and lower estimates

At the small quartets of page six we have
$
 Y_0<=P^(b+1) d^(-2(b+1)), quad
              R_0/S>=d^(4/N_s)/P .                             quad (9)
$
For the first estimate repeat (8) clipping at
the fixed exterior lower bound $1/P$, reducing
it if necessary. Replacing a strong denominator
below this value costs at most $d^(-1/2)$ per
use. There are at most four such nodes and
each occurs at most $b+1$ times. The same four
exceptional nodes suffice for the second estimate.

At any physical solution on the original positive
lift we have
$
                         Y_0>=P^(-(b+1)) .                    quad (10)
$
Here the physical lower bound for $d$ need not
hold at weak nodes individually. However there
is a fixed inverse polynomial $d_*$ below which
at most one normalized value $Q(T)/S$ can lie.
Indeed $S$ is comparable to $1+X^2+Y^2+Z^2$
and the sites lie in a bounded ball with the
specified gaps. For large norm all normalized
moduli are bounded below by an absolute constant.
In the remaining bounded ball use the triangle
inequality for any two sites.

Choose $d_*$ also below the physical lower bound
for $d$. Replace any smaller value by $d_*$,
using positive roots. Each changed numerator
in (6) increases by a factor at most two since
the other radical is at least $sqrt(S d_*)$,
and at most two numerators change. The denominators
are unchanged. On the clipped list arithmetic
and geometric means give a product at least
$
             product_(T in cal(U)) sqrt(a_T/a_(pi(T))) ,
                   quad a_T=max(d_*,Q(T)/S) .
$
Its logarithm is bounded in modulus by
$O((b+1)log n)$ using the same variation argument.
This proves (10).

#pagebreak()
= Moving the third coordinate

Adopt the cutoff order from #cu, page ten,
$
 d_0=n^(-F_0), quad r_*=n^(-F_*), quad d_1=n^(-F_1), \
          tau=n^(-F L), quad eta=n^(-G L)
$
with powers successively large. In the region
$u<=2eta$, $d>=tau/2$, use agreement
$
               abs(r_(i,+)/r_(i,-)-1)<1/2
$
at every level. Each level has a strong node,
so $abs(R_i)>=d S/2$ and the squares of both
radicals differ by $O(eta S)$. Thus agreement
has no boundary and holds at physical positive
lifts in this region.

For $i in J$ put
$
             beta_i=alpha_i (b'_i/b_i)^(2/3)
$
using the branch at one. This uses the *exact*
changed odd strengths. By the odd lower bound
on $J$ the motion is $O(P n^(-C_0 K))$. Take
$
            W=frac(1,Lambda) sum_(i in J)
                              beta_i frac(R'(u_i),R_i) .
$
Use pages six through nine of #cu on the labels
of $J$ with these moving weights. Their proof
uses only the level gaps, $O(n^2)$ points,
the cube condition and this bound on motion.
In particular the initial polynomials there
have derivative bounds $n^(O(K))$ along the
moving last coordinate, before choosing $C_0$.
Thus all cardinal polynomials exist holomorphically
on our disks. We summarize the resulting factor
next.


#pagebreak()
= The interpolated factor

For $p_(i j)(v)=(v-u_i)(v-u_j)$ take the family
$B_(z)(R,W)$ in (8) of #cu. It is homogeneous in
the coefficients of $R$ of degree $D_*<=C_1 L$,
of degree $O(L)$ in $W$, with coefficient sums
at most $n^(O(L))$. Its coefficients are holomorphic
in the parameters and continuous in $z$ on the
compact set there. We have
$
 B_(z)(p_(i j),frac(H_(i j)(beta),Lambda))=0
                            quad (i!=j " in " J) .             quad (11)
$
Here $H_(i j)(beta)$ uses just $J$. At physical
positions the maximum of the moduli over $z$
is at least $(c_0 S)^(D_*)$ for an absolute
$c_0>0$, whatever the value of $W$. For fewer
than two levels in $J$ take simply $R(2)$ for
the family, with $D_*=1$.

Put
$
               Z_*=max_z frac(abs(B_(z)(R,W)),R_0^(D_*)) .
$
It has logarithm subharmonic on holomorphic
solution disks in the agreeing region by the
same compact maximum argument as on page twelve
of #cu. We have
$
        Z_*>=n^(-O(L)) quad "at physical solutions", \
        Z_*<=n^(O(L)) quad "for" d>=d_1/2 .
$
Use $R_0<=O(S)$ for the first line, and
$R_0>=d S$, $abs(W)<=P max(1,1/d)$ for the second.

It remains to bound this factor near real
contacts down to $tau$, and to prove a scalar
lower bound at nonreal contacts. The rest of
the proof will apply those two estimates in
different distance ranges.

#pagebreak()
= Active levels at general amplitude

Consider solutions with agreement in the region
of page nine at $d<=2 d_0$. At the two incident
levels $i<j$ of page six we have
$
       d/P<=abs(R_i),abs(R_j)<=P d
$
since both levels contain a strong node and
$S<=P$. Use $t^2=R_i$ with $t$ near $r_(i,+)$
and take the square root $v$ of $R_j/R_i$ near
$r_(j,+)/t$ in relative value. Both $v$ and its
inverse are polynomially bounded. Write
$
       X=t^2 x, quad abs(x)<=P eta/tau<=abs(t)^3
$
for $G$ sufficiently large after $F$.

Multiply the first and third equations in (5)
by $t^3/2$. Using agreement gives
$
  sigma D'_i (1,u_i)+frac(sigma D'_j,v^3)(1,u_j)
                         =O(P abs(t)^3) .                     quad (12)
$
Indeed the internal radicals after division by
$t$ differ from $1,v$ respectively by $O(P abs(x))$
and exterior terms are polynomially bounded.
Invert the two columns by the level gaps. This
gives
$
      sigma max(abs(D_i),abs(D_j))<=
                            P(abs(t)^3+n^(-C_0 K))
$
at the original input whenever the chart is used
anywhere over the parameter disks. In particular
$i,j$ must belong to $J$. We can impose any needed
fixed inverse polynomial smallness here by taking
$F_0,C_0$ large.

These estimates on $D_i,D_j$ always contain the
factor $sigma$. In particular they do not imply
that $D_i,D_j$ themselves are small when $sigma$
is small.

#pagebreak()
= The two types of contact

The second equation of (5), multiplied by $t^3/2$,
gives
$
             a_i b'_i+a_j b'_j v^(-3)=O(P abs(t)^3).
$
Indeed the even charges within either incident
pair cancel in this row at $x=0$, at every
amplitude. Thus $v$ is close to one of the
separated cube roots $w^3=-A_j/A_i$. By factoring
the moved cubic, $v$ differs by $O(P abs(t)^3)$
from the corresponding moved root
$
                w (frac(b'_j b_i,b_j b'_i))^(1/3)
$
using the branch near one for the factor.
Together with the exterior choices at $p_(i j)$
this gives locally fixed charts.

If $w$ is real, the moved square is exactly
$beta_j/beta_i$, even when the signs of $b_i,b_j$
differ. Consequently
$
             abs(R_j-frac(beta_j,beta_i) R_i)<=P d^(5/2) .
$
Pages five and twelve of #cu now apply. In fact
the two internal poles in $W$ cancel and the
remaining terms have fixed polynomial bounds.
We obtain
$
              W=frac(H_(i j)(beta),Lambda)+O(P sqrt(d)) ,
                  quad R=p_(i j)+O(P d) .
$
Taylor comparison in (11) costs $n^(O(L))$
before the choices of $F,G$. By (9) this gives
$
                   Z_*<=n^(O(L)) d^(3/8)                      quad (13)
$
since $4 D_* /N_s<=1/8$ for $c$ sufficiently
small, using $N_s>=n/2$. Thus the same contact
gain holds with the strong denominators.
For nonreal $w$ we will only use $Z_*$ above
$d_1/2$.

#pagebreak()
= A uniform graph for nonreal choices

At a nonreal $w$ write
$
        R_j=t^2(w^2+z), quad p=t sum_T q'_T/r_T ,
$
where $z$ is a local variable independent of
the compact family index. At $i,j$ the radicals
divided by $t$ are the roots of
$1 minus.plus 2a_i x$, $w^2+z minus.plus 2a_j x$
near $1,w$. The exterior radicals start at
$s_l$ for both members of level $l$. The two
evaluations $R_i,R_j$ determine $R$ by monic
interpolation.

We use the graph of pages six through eight
of #pp. At $t=x=z=0$, before parameter changes
and with the two incident even charges set to
zero, $p_x=p_z=0$. The transverse Hessian has
zero diagonal and mixed entry $-3A_j/w^5$,
separated from zero by the odd margins on $J$.
All exterior terms have a factor $t$.
The inverse function argument there gives a
unique small holomorphic graph solving
$p_x=p_z=0$ on a fixed inverse polynomial disk
in $t$. On slightly reduced disks it and its
needed derivatives have polynomial bounds.

More explicitly one may allow the actual
incident even charges $e_i,e_j$ to vary in a
sufficiently small inverse polynomial disk,
the odd charges near the original ones, and
all exterior even charges bounded by three.
The same contraction works because the exterior
terms and their transverse derivatives are
$O(P abs(t))$ and the inverse Hessian has a
polynomial bound. These disks can be fixed
before $F_0,C_0$. Take those powers large to
include every chart in use with slack by (12)
and the estimate for the moved roots. In
particular over the entire parameter disks the
two incident even charges at a chart in use
remain small enough.


#pagebreak()
= The pole coefficient

On the graph write $p_*$ for the value of $p$
and set
$
                   cal(R)=frac(t p'_* -p_*,sigma) .
$
For $t!=0$ the last equation is $cal(R)=0$ as in
#pp, by differentiating the potential $p_(*)/t$.
Uniformly on slightly reduced disks we have
$abs(cal(R))<=P$ even when $sigma$ tends to zero.
Indeed hold the changed odd strengths fixed and
multiply all even charges by $theta$ from zero
to one. At zero the graph has $x=0$ and $p_*=0$
by oddness. The derivative of the stationary value
uses only the explicit derivative of the charges.
It is $O(P sigma)$. Integrate and apply Cauchy's
estimate in $t$.

At zero input changes put
$
                 a=max(abs(D_i),abs(D_j)) .
$
At $t=0$ the exterior terms disappear completely.
Taylor expansion in $e_i,e_j$ at zero, taking
$e_l=sigma D_l$ at the two incident levels, gives
$
              cal(R)(0)=-2(D_i+D_j/w)+O(P sigma a^2).
$
The constant term of $p_*$ vanishes at zero
incident even charges. Its first derivatives
there are $2,2/w$ by stationarity, and the
quadratic error bound follows from the analytic
disks on page thirteen.

As $D_i,D_j$ are real and $w$ is nonreal, the
modulus of $D_i+D_j/w$ is at least $a/P$.
Indeed the angle to the real axis is fixed and
$w$ and its inverse have polynomial bounds.
By (12) we may require $sigma a$ sufficiently
small to absorb the error. This gives
$abs(cal(R)(0))>=a/P$ with an adjusted power,
proving the needed lower bound whenever (2)
holds.

#pagebreak()
= Restoring small incident entries

If (2) fails, the maximum of the exterior
$abs(D_l)$ equals one. At the original input
first set $D_i=D_j=0$ without changing any odd
strengths or the amplitude. This does not require
the original charge margins at other levels in
the calculation. Their odd and even charges are
only used as bounded coefficients of analytic
exterior sums.

We spell out the input from pages eight through
fourteen of #pp. With the two entries zero the
stationary value has
$
      f(t)=frac(p_(*)(t),sigma t)
$
analytic, and $cal(R)=t^2 f'$. The axial function
in equation (2) there is exactly the sum in (3).
Its first four coefficients satisfy the indicated
margin. Consequently, on a fixed inverse polynomial
disk inside page thirteen,
$
                   sup abs(f-f(0))>=exp(-n^(M_0))
$
for a fixed $M_0$ depending on $A,B,E$ and the
fixed disk.

In that argument the exterior estimates use
the gaps of $s_l^2$ from zero, separation of
the numbers $1/((u_j-u_i)(u_l-u_j))$ from zero
and each other, and upper bounds on the strengths.
The transverse inverse uses the two incident odd
lower bounds. With the first appreciable axial
coefficient in degree $h<=3$ the two lists of
coefficients of $f$ of degrees $2l,2l+5+2h$
recover the two lists of moments there. The
successive thresholds on page fourteen there
absorb earlier small coefficients. Thus neither
a lower bound on any exterior odd term nor one
on the individual signed charges there is needed
in applying this local estimate.

#pagebreak()
= Lower bound on the band disk

By the maximum principle on $f'$ and integration
along radii, the lower bound on page fifteen
holds for $sup abs(cal(R))$ on the same disk,
with $M_0$ enlarged. Indeed for disk radius $R'$
the variation is at most
$sup abs(t^2 f')/R'$.

Restore the actual incident even charges at the
original input. The resulting change in $p_*$
is $O(P sigma a)$ by the analytic graph. Cauchy
estimates give a change $O(P a)$ in $cal(R)$,
taking the test disk inside slightly larger
graph disks. Choose $M$ sufficiently large after
$M_0$. Since $a<exp(-n^M)$, this proves
$
                 sup abs(cal(R))>=exp(-P)                      quad (14)
$
at the original input in this case as well,
now allowing polynomial powers after fixing $M$.

In particular (14) holds on $abs(t)<=r_* /2$
by three circles, with an increased polynomial.
Use an outer disk of twice the fixed test radius
for the upper bound. The logarithmic loss is
at most a factor $O(log n)$ for fixed $F_*$.
The bound persists up to a factor two at good
input centers arbitrarily close to the given
one, simultaneously for every nonreal chart
in use. There are only finitely many choices
for each array.

The choices here do not involve $L$ or $b$.
The graph disks can be chosen first, then the
power $M$ in (2). The distance exponents in the
cutoffs are fixed independently of the smaller
bound $exp(-n^M)$ on a normalized entry. The
inner parameter radius $n^(-C_0 K)$ suffices
throughout, since it is used for chart existence
and upper bounds. The lower bounds are taken
only at the input and sufficiently close centers.


#pagebreak()
= Inner logarithmic weight

We now adapt pages thirteen through twenty-one
of #cu, recording the costs of weak nodes. The
distance powers in $tau,eta$ still use $L$.
The logarithmic weight will have size proportional
to $L'$ before counting signs.

On $u<=eta$ with agreement set
$
                Y_*=n^(C_4 L') Y_0 Z_*^(16(b+1)) .
$
By (10) and page ten it is at least one on
physical positive lifts there, taking $C_4$
large. At $d<=2d_0$ in a real chart, (9) and
(13) give
$
                   Y_*<=n^(O(L')) d^(4(b+1)) .
$
Use the inner weight $V=(log Y_*+1/4)_+$ down
to $d=d_0$. In real charts continue it down to
$d=tau$. This gives zero near $tau$ for $F$
large since $L'=(b+1)L$.

In nonreal charts continue from $d_0$ down
to $d_1$ using
$
       (log Y_*+1/4-C_5 L'(log n) chi(abs(t)/r_*))_+ ,         quad (15)
$
where $chi$ is smooth nonnegative, one below
one and zero above two. By page eleven $abs(t)^2$
is between $d/P$ and $P d$, with powers fixed
before $F_0,F_*,F_1$. Thus $chi$ is zero near
$d_0$ and one near $d_1$. Take $C_5$ large after
$F_1$ so (15) gives zero near $d_1$, by (9)
and page ten.

Use zero off agreement, below the appropriate
cutoffs and at product zeros. This is continuous
on solutions in $u<=eta$, with a subharmonicity
error only from (15). Every product used on this
range has logarithm subharmonic along holomorphic
solution disks wherever its formula applies.

#pagebreak()
= The first outer weight

Take the positive part of the logarithm of
$
                n^(M_1 L') (abs(X)/R_0)^(4(b+1)) Y_0
$
above $d=n^(-F_3 L)$, with zero below and at
zeros of the product. Use it for all $u$ when
only complete levels occur in the quartet
hypothesis. Otherwise take it for
$u<=eta_0=n^(-G_0)$ with $G_0$ sufficiently
large and fixed.

For $eta/2<=u<=2eta$ this product dominates
$2Y_*$ wherever needed to compare the two
weights. Indeed $abs(X)/R_0>=eta/O(1)$ and
$Z_*<=n^(O(L))$ above the applicable inner
cutoff. Take $M_1$ sufficiently large after
$G,C_4$, using $log 2>1/4$. This also gives
weight at least one in its domain on physical
positive lifts with $u>=eta$, by (10).
Choose $F_3$ sufficiently large after $M_1,F$.

On its cutoff collar the quartet consists of
two complete levels and $u<=P d$ by page six.
By (9) the product is at most
$
      n^(M_1 L') P^(b+1) d^((2-16/N_s)(b+1)) .
$
Thus the formula gives zero near the cutoff.
The resulting weight is continuous subharmonic
on holomorphic solution disks wherever used.

If there is an angular condition, for
$eta_0/2<=u<=2eta_0$ we have $d>=1/P$ with
powers fixed after $G_0$. Indeed at smaller
$d$ the quartet would be complete and give
$u<=P d$. We use this bound at the interface
with the angular weight.

#pagebreak()
= Angular weight from strong nodes

In the angular case use the second test of
#am, pages twenty through twenty-two. Use
only strong nodes in its angular mean $R_a$
with nearest-angle weights. Its $J_p$ uses
all four roots of the polynomial $Q$. Take
$
      ell=(b+1) max(L,ceil(F_a)), quad
         p=ceil(K_1 ell (log n)/delta)
$
and use the positive part of the logarithm of
$
               n^(M_2 ell) (abs(X)/R_a)^ell Y_0 J_p
$
above $d=n^(-F_a)$ and zero below or at zeros.

We specify the inputs for that estimate. The
integral comparison from #ps on this collar
and above uses only the mesh for the sample
nodes and the minimum normalized modulus there.
It gives the logarithmic mean error at most
$delta/200$ for $C_*$ sufficiently large after
$F_a$. This uses exactly the strong mesh and
$d$ in this note. The continuous mean still
uses the full polynomial and is comparable
to $S$, so $R_a$ is also comparable to $S$.

Thus $J_p<=exp(O(p))$ and $J_p>=1$ for physical
positions or $u<=2eta_0$, by the same inverse
coordinate choices in #am. Indeed the upper
requirement $p<=n^3$ holds for large $n$ since
$ell=O(L')$, $L'<=n$ and $delta>=1/n$. The
lower estimate for small $u$ uses $G_0$
sufficiently large. Choose $M_2$ sufficiently
large after $G_0,M_1$. The second product then
dominates the first near $u=eta_0$ by page
eighteen, and gives weight at least one on
physical positive lifts with $u>=eta_0$, using
(10). The distance lower bounds in these two
comparisons are fixed before $F_a$.

#pagebreak()
= The second distance cutoff

On the collar $n^(-F_a)/2<=d<=2n^(-F_a)$ use
page six. The four roots are close to the
four selected signed nodes with the same
polynomial estimates as on page twenty-one of
#am, since the interpolated evaluation errors
are bounded by $P d$. Their lower bounds at
weak nodes are irrelevant. The sum of these
four nodes has modulus at most $n^(-B)$ for
$F_a$ sufficiently large. Thus on this collar
$
        J_p<=exp(2p delta), quad
        J_p<=exp(-p delta/16) quad "at angular quartets"
$
by the proof there with the stated strong mean.
At a complete quartet $abs(X)/R_a<=P d$.

Consequently by (9) the second product bounds
on angular and complete quartets respectively
are
$
 n^((M_2+C')ell+2(b+1) F_a-K_1 ell/16) , \
 n^((M_2+C''+2K_1-F_a)ell+2(b+1)F_a)
$
with fixed $C',C''$ independent of $K_1,F_a$.
Use $ell>=(b+1)F_a$. Take $K_1$ large after
$M_2$ and $F_a$ large after $K_1$, fixing the
mesh constant last. These bounds give vanishing
of the weight near the cutoff. Its subharmonicity
on solution disks follows as in #am by the
finite maximum and removal at ramification.

Glue by taking maxima of the weights wherever
used, including the angular weight everywhere
in the angular case. The result $Psi$ is continuous
on solutions by the cutoff and dominance estimates.
It is at least $1/4$ on the specified physical
lifts. All bounds and comparisons used the
original choice of strong nodes throughout the
parameter disks.


#pagebreak()
= A majorant and two sign bounds

The weight on solutions is bounded by the Borel
majorant on the full radical graph
$
        C' n^3 bold(1)_(d>=n^(-C' L), Y_0>=n^(-C' L'/delta)).  quad (16)
$
Indeed all factors multiplying $Y_0$ in the
products before taking logarithms have upper
bounds $n^(O(L'/delta))$, and the positive
logarithms have size $O((L'/delta)log n)$ by
page seven. The constants do not depend on
$b,r,L$. By (7) the pointwise sign sum in
(16) is at most $2^r n^(O(L'/delta))$.

If $L'=o(n delta)$ the sign sum is also bounded
by $2^r exp(o(n))$. To see this apply the
variation argument on page sixteen of #cu to
$cal(U)$. Even if some weak evaluations are
extremely small, outside $O(sqrt(n) log n)$
edges we have
$
                  abs(Q(T)/Q(T')-1)<=C'/sqrt(n) .
$
Indeed for each linear factor of coefficient
norm one with appreciable slope mark its nearest
node in $cal(U)$. Away from edges incident to
the marks and the closing edge the logarithms
of moduli have total variation $O(log n)$ by
the gaps and unimodality. The arguments have
bounded variation allowing jumps at real zeros.

On each remaining edge one relative sign gives
a factor in (6) at most $C' sqrt(M_T/n)$, while
every choice costs at most $sqrt(M_T)$. By (8)
there are at most $O(L'/delta)$ of the former
choices under (16). Their positions and the
exceptional edges cost only
$
    2^(O(1+sqrt(n) log n))
         sum_(j<=C' L'/delta) binom(n,j)=exp(o(n)).
$
The omitted signs cost $2^r$.

#pagebreak()
= Which charts can have an error?

On holomorphic solution disks the negative
part of the Laplacian of $Psi$ is bounded by
$
 C' L' (log n) frac(abs(dif t)^2,r_*^2)
     bold(1)_(r_*<=abs(t)<=2r_*, Y_0>=n^(-C' L'))              quad (17)
$
in the nonreal charts of (15). As on page
seventeen of #cu, add a multiple of
$L' (log n) abs(t/r_*)^2$ locally to every
term of the maximum. This yields the bound
on the band since the only error comes from
the smooth cutoff. Below the indicated sign
threshold the cutoff term gives zero locally
with slack by the bound on $Z_*$ there.

Across the entire parameter range at most
$2^r n^(O(L'))$ charts can contribute, and at
most $2^r exp(o(n))$ if $L'=o(n delta)$. We
prove these bounds using the retained positive
nodes only. Fix $i,j,w$. Take the edges between
consecutive positive nodes of $cal(U)$. Delete
edges having either endpoint or the denominator
node $pi(T)$ at an incident level. There are
$O(b+1)$ such deletions. Also delete factors of
(6) smaller than $1/n$ among the remaining
edges. There are $O(L')$ of these by (17) and
the subproduct estimate on page seven. The
choices cost $n^(O(L'))$ and also $exp(o(n))$
in the second range.

The remaining product is at least $n^(-O(L'))$.
Replace all these exterior radicals by their
values at the contact $p_(i j)$, using the
chart signs. Each factor changes by
$O(P r_*^2)<=n^(-3)$ by the exterior gaps,
so the product loses at most a bounded factor.
This comparison includes any negative node
used in a denominator.

#pagebreak()
= Counting the charts

Convert the remaining product at contact to
ordinary path factors
$
                       abs((1+r_(T')/r_T)/2)
$
using the contact radicals. This changes it
by a factor between $n^(-O(b+1))$ and
$n^(O(b+1))$. Indeed the extra ratio on each
used edge has modulus $abs(r_T/r_(pi(T)))$
or its inverse. The two corresponding squared
moduli are between fixed polynomial bounds
and their reciprocals. Clip all squared moduli
of $p_(i j)(T^2)$ below a fixed inverse power
smaller than the exterior lower bound, including
at the four incident zeros. As in (8) the
variation along all the arcs from $pi(T)$ to
$T$ is at most $O((b+1)log n)$, counting overlap.
This justifies the comparison even if some of
those arcs pass through the incident labels.

For the resulting paths the signs giving
product at least $n^(-O(L'))$ cost $n^(O(L'))$
and also $exp(o(n))$ under the sharper size
condition. Apply page sixteen of #cu to the
quartic $p_(i j)(T^2)$ on the exterior positive
nodes, or use the two proofs on pages seven
and twenty-one here with the ordinary path
denominators. The $O(1+L')$ initial signs of
components, including isolated vertices, cost
at most $2^(O(1+L'))$.

For the other positive nodes omitted in (1)
allow $2^r$ choices. Agreement determines the
negative exterior signs too. The ordered
incident labels and the choice of $w$ cost
only a polynomial. This proves both chart
bounds on page twenty-two.

In particular the omission factor $2^r$ occurs
once in each of two separate estimates, the
pointwise bound and the bound for the bands.
They will be added in averaging.

#pagebreak()
= Isolation and averaging

We use the last steps of #cu on pages nineteen
through twenty-one. At the given input (14)
precludes an open piece of an algebraic solution
curve on the active nonreal charts. Indeed $t$
would have to vary by uniqueness of the graph
and finiteness of the radical choices. Hence on
any such curve $Psi$ extends to a bounded
subharmonic function on its compact normalization.
It is constant. A ratio of two *strong* evaluations
varies, since $N_s>=n/2$ and proportional
evaluations on five distinct nodes determine
the monic quartic. At a pole of the ratio
$d$ tends to zero and the constant is zero.
This excludes a curve through a physical positive
lift, proving complex isolation. No assertion
about the minimum over weak nodes is required.

On a nonempty Zariski open set of inputs there
is a constant finite list size of simple solutions
of (5). Use the regular value and constructibility
argument of #pa. The $y$ columns allow independent
strengths since $sigma>0$. Take good centers
arbitrarily near the input so (14) holds on
$abs(t)<=r_* /2$ with the stated slack. Use
complex lines through the centers with directions
in disks about zero of radius $n^(-C_0 K)/4$,
allowing $abs(zeta)<=2$ for the line coordinate.

Let $nu$ sum the right side of (17) over solutions
on the good part of a line. The contribution of
any one chart to
$
             integral_(abs(zeta)<=1) log frac(2,abs(zeta))
                                                  dif nu(zeta)
$
is at most $P L' log n$ by the Jensen argument
there. For fixed $t$ outside a discrete set, the
sum of the logarithms for zeros of
$cal(R)(t,zeta)$ is at most
$log(P/abs(cal(R)(t,0)))$.

#pagebreak()
= Return to the input

Integration in $t$ accounts for $abs(dif t)^2$
by change of variables, since a given $(t,zeta)$
represents at most one solution on the chart.
The last logarithm has mean at most $P$ on
each band circle by (14) and the Poisson bound
from the half disk. This proves the contribution
estimate. The chart count gives an overall
cost bounded by $2^r n^(O(L'))$, and also
$2^r exp(o(n))$ if $L'=o(n delta)$.

Correct the trace of $Psi$ by the nonpositive
logarithmic potential of $nu$ on the unit disk
with kernel
$
                    frac(1,2pi) log frac(abs(zeta-w),2) .
$
It gives subharmonicity off the finite exceptional
list and extension by boundedness above.
As on page twenty-one of #cu, circle submean
bounds the trace at the center by the boundary
mean plus the preceding cost. Average directions
with independent uniform area laws, so the
boundary average uses a product of disks.

Use Theorem 1 of #pa with the parameters
$1+xi_i$ and $y_(i,plus.minus)$. Each column of
(5) in these parameters uses at most two radicals,
with bounded degrees and rank three overall.
The moduli of the parameters are bounded, and the
density cost is $n^(O(K))$. The weight (16) is
independent of these parameters. Page twenty-one
gives the two estimates for its sign sum and
$K log n<=L'$. Thus the averaged trace has both
bounds of the theorem, and so does the trace
at the good center.

By continuity and conservation of number near
the isolated physical lifts, the trace at close
enough good centers counts at least $1/8$ per
original local multiplicity in disjoint small
neighborhoods. Allowing two heights proves (4)
and the sharper estimate.


#pagebreak()
= Random odd strengths

Use the two fixed geometries on pages twenty-five
through twenty-seven of #cu. The first has
$u_i in [1/4,1/2]$ and only complete levels in
the quartet condition. The second has four
prescribed unpaired nodes with sum zero, and
$delta=n^(-gamma)/4$ for fixed $0<gamma<1/3$.
In both, the signed gaps are at least $n^(-2)$,
$B=10$ works and consecutive level gaps are
between $1/(8n)$ and $8/n$.

Take independent $v_i$ uniform on $[1/8,1/4]$
and
$
      alpha_i=lambda v_i, quad abs(b_i)=frac(alpha_i^(3/2),a_i)
$
with $lambda=1$ in the first geometry and
$lambda=n^(-1/3)$ in the second. We take $J$ to
contain all levels, and $A=4$, $E=2$.

Page twenty-four of #cu
uses the growing forest size
$
 d_*=floor(sqrt((log n)/(log log n))), \
    K=d_*(d_*+1), quad
    rho=n^(-2/3) exp(-8 sqrt((log n) log log n)) .
$
It gives $L=n^(2/3+o(1))$ with cube failure
probability at most $n^(-3)$ by the logarithmic
estimate there.

For (3) it suffices to test the constant term.
The failure probability for a fixed $i,j$ and
fixed exterior signs is at most
$
                      16 n^(3/2) exp(-n^2) .
$
In fact hold all variables fixed except one
exterior $v_l$. Its term moves monotonically on
a fixed line with speed
$3lambda^(3/2) sqrt(v_l)/abs(s_l)^3>=n^(-3/2)$.
The interval in a disk of radius $exp(-n^2)$
has length at most twice the radius in that
line, and the input density is eight.

#pagebreak()
= Simultaneous quantifiers

The odd signs can be absorbed into the exterior
choices $s_l$ for the constant term. Thus
$n^2 2^m$ choices suffice for all sign patterns
and all pairs. No condition on $w$ is needed
in this part. The combined failure probability
for the cube and (3) is at most
$
           n^(-3)+16 n^(7/2) 2^m exp(-n^2).
$
Below we include one more event and still have
probability at least $1-n^(-2)$ for all conclusions
together for sufficiently large $n$.

In the first geometry $1/16<=abs(b_i)<=1/4$.
In the second
$
       n^(-1/2)/8^(3/2)<=abs(b_i)<=1/8
$
since $1/n<=u_i<=1$. Hence for *all* odd signs
and all $sigma,D$ on page one the upper bound
two works, $J$ is admissible and at least one
node in each level is strong. More precisely
$
 max_(plus.minus) abs(q_(i,plus.minus))=abs(b_i)+sigma abs(D_i), \
 min_(plus.minus) abs(q_(i,plus.minus))=
                           abs(abs(b_i)-sigma abs(D_i)) .
$
Thus the strong mesh is the only additional
geometric requirement. It is automatic in the
first geometry. There (4) with $b=0$ gives
$
             2^(n/2) exp(n^(2/3+o(1)))
$
for the maximum over all choices, including
arbitrary near cancellations.

On either geometry, when no node is weak,
the count is at most
$
                     exp(n^(2/3+o(1))/delta) .                 quad (18)
$
Indeed use $b=0$ with $r=0$. The full mesh in the
angular geometry is $O(n^(-1/2))$ as verified
in #cu.

#pagebreak()
= Amplitudes without weak nodes

For each normalized $D$, the set of amplitudes
where (18) needs a weak node correction has
length at most $O(n^(-5/2))$, uniformly in $D$.
Indeed a weak node at level $i$ requires
$
         abs(abs(b_i)-sigma abs(D_i))<n^(-4) .
$
This is impossible unless $abs(D_i)>=abs(b_i)/2$.
When possible the interval length is at most
$4 n^(-4)/abs(b_i)$. Sum over levels using
the lower bounds on page twenty-seven. The
intervals themselves can depend on $D$.

Conversely at every amplitude there are normalized
directions with no weak nodes. To see this we
use, in the first geometry, the event that some
$v_i>=7/32$ and some $v_j<=5/32$. Its failure
probability is at most $2(3/4)^m$. Then
$
      abs(b_i)>=sqrt(2) (7/32)^(3/2), quad
      abs(b_j)<=2(5/32)^(3/2)
$
so the magnitudes have a fixed positive separation.
In the angular geometry the first level is
at most $3/n$ and the last at least $1/2$.
Thus the first magnitude has an absolute positive
lower bound and the last is $O(n^(-1/2))$.

In either case choose one level whose magnitude
is separated from $sigma$ by at least half the
indicated gap. Take $D_i=1$ there and zero
elsewhere. All nodes are strong. This argument
and the preceding page concern the same event
on the odd weights. In particular (18) holds
on that event simultaneously for every input
without weak nodes, even when both $sigma$ and
$D$ are chosen after seeing all the odd weights.

#pagebreak()
= Cancellations on every level

If weak runs have length at most $b=(log n)^(O(1))$,
(18) still holds simultaneously on the same
event. Indeed $L'=n^(2/3+o(1))$ and $r=0$.
In the angular case, deleting runs of these
lengths gives a strong mesh at most $b+1$ times
the full mesh, including the endpoint gaps.
Hence $C_* h log n<=delta$ for large $n$.
More generally (4) gives the cost of deleting
a longer part of each run provided the strong
mesh condition holds.

For example choose any odd signs and take
$0<=epsilon<n^(-4)$. Put
$
        sigma=max_i abs(b_i)+epsilon, \
        D_i=(-1)^i "sgn"(b_i) frac(abs(b_i)+epsilon,sigma) .
$
Then $0<sigma<=1$ and $max_i abs(D_i)=1$.
At every level one signed strength has modulus
$epsilon$, the other $2abs(b_i)+epsilon$.
The weak node alternates sides from level to
level. In the cyclic order all weak runs have
length one, since at both ends the two nodes
of a single level are consecutive and only one
is weak. Thus (18) applies even for $epsilon=0$.
This statement counts the off-plane physical
equilibria of the remaining charges in that case.

Choosing the same side weak at
all levels gives a single run of length $m$.
The argument gives the larger cost on page
twenty-seven on complete geometries and may
lose the strong mesh on angular geometries.
It does not prove the subexponential estimate
for all such cancellations or for unrestricted
odd strengths.
