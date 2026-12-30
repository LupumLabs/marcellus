#set document(title: "Radial pressures and local counts for a harmonic moment")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let mp = link("maxwell-moment-pressure.typ")[moment pressure estimates]
#let tp = link("maxwell-tilted-pressure.typ")[tilted pressure argument]
#let pr = link("maxwell-pressure-rank.typ")[linear pressure theorem]
#let sf = link("maxwell-surface-pressure.typ")[surface criterion]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let grad = math.nabla
#let card = math.op("card")
#let avg = math.op("avg")

= Counting in relative cubes

Take at most $n$ positions $a_i$ in the closed
real unit ball in dimension three and positive
weights $w_i$ summing to one. Write
$
 M_k=sup_(z dot z=0,norm(z)=1)
                abs(sum_i w_i (z dot a_i)^k)
$
using complex bilinear products and Hermitian
norms. We give a count condition sufficient
for integers $k$ with
$
          1<=k=o(n), quad M_k>=exp(-o(n log n)).            quad (1)
$

Here is one version. Suppose for fixed $A>=1$
all radii $norm(a_i)$ lie in $[n^(-A),1]$.
Separate them into dyadic bins. In a bin of
$N$ labels with radii in $[r,2r)$ suppose
every cube of side $s r$ contains at most
$
                      C N s^d
$
of its labels, where $d>3/2$ and $C$ are
fixed. Only scales
$frac(1,log log(n+2))<=s<=1$ need be checked.
Then (1) holds.

The weights need no individual lower bounds.
The radii can span all the permitted scales.
The normalized mass can tend to zero on
every fixed annulus about the origin.
No spacing inside the smallest tested cubes
is required. These are paper results.

#pagebreak()
= The general test

Assume only that for some label, allowed
to change with $n$,
$
             norm(a_i)>=n^(-A), quad
                    w_i>=exp(-o(n log n)).                 quad (2)
$
Test just the nonempty bins
$
   I_l={i:2^l<=norm(a_i)<2^(l+1)}
                    quad (2^(l+1)>=n^(-A-1)).
$
Write $B_n$ for their number. It is $O(log n)$.
Take integers $J_n$ with
$
        J_n -> infinity, quad
                  2^(-J_n) log(B_n+2)=O(1).                quad (3)
$
For $i in I_l$ use the rescaled positions
$a_i/2^l$. At mesh $2^(-j)$ use the usual
half-open dyadic cubes $Q$ in these coordinates,
counting labels with multiplicity. Put
$
 N_(l,j,Q)&=card {i in I_l:a_i/2^l in Q}, \
 E_(j)(n)&=frac(2^j,n) sum_l
                   (sum_Q N_(l,j,Q)^3)^(1/3).               quad (4)
$
All bin sums are over the tested bins.

*Theorem.* Conclusion (1) holds if
$
         lim_(J -> infinity) limsup_(n -> infinity)
               max_(J<=j<=J_n) E_(j)(n) = 0 .              quad (5)
$
In particular the labels closer to zero
than all tested bins are unrestricted.
Both geometry and weights may vary with
$n$, including the subsets in each bin.
For bounded $B_n$ one can take $J_n$
tending to infinity arbitrarily slowly.

#pagebreak()
= Consequences of the test

Under the hypothesis on page one,
with $s=2^(-j)$ we have
$
       sum_Q N_(l,j,Q)^3
        <= C^2 s^(2d) (card I_l)^3.
$
Thus $E_(j)(n)<=C' s^(2d/3-1)$.
Use $J_n=floor(log_2 log log(n+2))$ for
large $n$. This choice satisfies (3), and
(2) follows from a largest weight.
The same argument works for a count
$o(N s^(3/2))$ with the little-oh uniform
at small tested meshes, taking limits as
in (5). By the triangle inequality in (4)
one can add $o(frac(n,log log n))$ unrestricted
labels to arrays obeying the count on page
one, keeping the normalized weight condition
(2). Their additional cost is at most
$2^j/n$ times their number.

In particular dimension two works. To give
one example, take $asymp log n$ dyadic bins
and $asymp frac(n,log n)$ labels in each bin.
In rescaled coordinates $[1,2)$ in radius,
use a square patch on a sphere strictly
inside the bin, with a fixed bi-Lipschitz
parametrization by a plane square. Use a
square grid of mesh comparable to
$frac(1,log log n)$ and put comparable numbers
of labels at each grid position. They may
instead be perturbed by up to a small
multiple of the mesh. The count is
$O(N s^2)$ on the tested range by the grid
bound. In particular the multiplicities at
the resolution $1/sqrt(n)$ can be unbounded.

#pagebreak()
= Limits and use in the Coulomb problem

Under (2) with bounded $B_n$, one can also
use limiting counts. For instance order the bins,
pass to subsequences of fixed bin count,
and take weak limits of the measures putting
mass $1/n$ per rescaled label in each bin.
If every such limiting list has a ball
bound $C s^d$ at small radii for some
$d>3/2$, (1) follows. The constants and
power may depend on the limit.

Indeed on a hypothetical failing subsequence
take such limits. At each fixed small mesh
use the closed-set bound on the closures of
the finitely many relevant cubes. The proof
on page three now bounds the limsup of
$E_(j)(n)$ by a quantity tending to zero
as $j$ grows. By diagonal choice of $J_n$
on this subsequence we have (5), a
contradiction. This observation does not
require rates of convergence to the limiting
positions.

For the #sl take the inverse positions
$a_i$ of its exterior labels. Normalize the
positive $c_i=q_i/d_i$ to obtain $w_i$.
The radii there are inverse polynomial
or larger, with a change of $A$, so a
largest weight gives (2). If
$sum_i c_i>=exp(-o(n log n))$, conclusion
(1) implies the moment hypothesis of that
theorem at $E=epsilon n log(n+2)$ for
any fixed $epsilon>0$. Indeed
$k=o(frac(E,log(n+2)))$. The chart, levels and
branch requirements in that theorem are
separate. No global count of equilibria is
deduced here.


#pagebreak()
= The proof in outline

Assume (1) fails. On a subsequence for
some $0<eta<=1$,
$
               M_k<=exp(-eta n log n)
                            quad (1<=k<=eta n).            quad (6)
$
Otherwise a diagonal choice with $eta$
tending to zero slowly gives (1).

As in the #mp, use an interval of orders
and follow the positions maximizing a mass
times a power of the radius. In a bin whose
maximizers account for an interval of length
$L$, the real Newton potential admits a
weight with exponent essentially
$
                 m log R + kappa L log^2 R
$
in a relative radius $R$. Here $m$ is a
central order comparable to $n$. Using a
different truncation order at each point
removes any ceiling on the rescaled masses.

We vary the exponent by adding small linear
tilts of size $L$. The weighted estimate
and the positive projected residues of the
#tp must now handle a negative radial
second derivative of size $m$, possibly
much larger than $L$. We keep the gain of
order $L$ in both arguments.

Two nearby maximizing positions force a
bound on the difference between the tilts
selecting them. Covering a three-dimensional
ball of tilts costs the *cube* of each
available diameter. This yields (4), with
only a short loss in mesh resolution even
when the number of bins grows with $n$.

All constants below are uniform for large
$n$ on the subsequence. They may depend on
$A,eta$. We also specify where a small
geometric scale must be fixed first.

#pagebreak()
= Following the winning powers

Choose fixed $0<alpha<eta/(100(A+2))$.
For real $t in [alpha n,2 alpha n]$ form
$
      H(t)=max_(a_i!=0) (log w_i+t log norm(a_i)).
$
Choose any one maximizing label, with a
fixed tie convention. Its log radius is
nondecreasing by comparison at two orders.
By (2) every winner has radius at least
$n^(-A-o(1))$ since $w_i<=1$. Thus every
winning bin is tested and each accounts for
an interval, possibly a single point.

Retain intervals of lengths
$
                 L>=frac(alpha n,2 B_n).
$
Their total length is at least $alpha n/2$.
Work in one such interval, from bin $l$.
There is a real $m$ in its middle half,
away from the breaks of $H$, with
$
 H(m+t)-H(m)-t H'(m)
                 <=C_0 t^2/L quad (abs(t)<=L/8) .          quad (7)
$
Indeed the total jump measure of $H'$
on the open interval has mass at most
$log 2$, since all slopes there are in
one bin. Choose a point in the middle
half where every centered interval of
radius $r<=L/8$ carries mass at most
$C_0 r/L$. By the fivefold covering lemma,
the violating set has length at most
$10 L log(2)/C_0$. Take $C_0$ large and
integrate the slope bound.

In particular
$
       alpha n<=m<=2 alpha n, quad
           1<=m/L<=4B_n, quad L>=c frac(n,log n) .                quad (8)
$

#pagebreak()
= Rescaling without a coefficient ceiling

Let $r_*$ be the winning radius at $m$,
$w_*$ the winning weight. Use
$
             y_i=a_i/r_*, quad c_i=w_i/w_*.
$
Add a balancing label at zero of weight
$-1/w_*$. For every nonzero position, (7)
gives
$
     log c_i+(m+t) log norm(y_i)<= C_0 t^2/L
                                      quad (abs(t)<=L/8).
$
For $abs(log R)<=1$ choose
$
 M="nearest integer to "m+beta L log R
$
with a small fixed $beta>0$.
Choose $beta<1/16$ and $2 C_0 beta<1/4$.
Putting $t=M-m$ and using the linear and
quadratic terms separately shows
$
 abs(c_i)(norm(y_i)/R)^M <= C exp(-W(R)),                  quad (9) \
 W(R)=m log R+8 kappa L log^2 R, quad kappa=beta/16.
$
Indeed the change in the exponent from
$-m log R$ is at most
$(-beta+2 C_0 beta^2) L log^2 R+O(1)$.
Zero positions satisfy (9) as well.

Let $Z_(k)(e,y)$ denote the homogeneous
zonal polynomial of degree $k$ about a
unit vector $e$, normalized at $y=e$.
Uniformly in $e$ and $0<=k<=3 alpha n$
we have
$
       abs(sum_i c_i Z_(k)(e,y_i))<=exp(-eta n log(n)/2).
$
The constant term cancels. For $k>=1$ use
the perpendicular circle average as on page
seven of the #tp. The loss on (6) is at
most $2^(k/2) r_*^(-k)/w_*$, and both
$r_*^(-1)<=n^(A+1)$ and
$1/w_*<=n^((A+1)m)$ hold by (2).

#pagebreak()
= A different truncation at each point

Consider
$
            U(x)=sum_i frac(c_i,norm(x-y_i)).
$
At $R=norm(x)$ with $abs(log R)<=1$,
away from all poles, we claim
$
 abs(U(x))<=C n^C exp(-W(R))
           (1+sum_i frac(1,norm(x-y_i))).                  quad (10)
$
Subtract from each summand its multipole
expansion through the chosen integer $M$.
The sum of all subtractions is exponentially
small even relative to $exp(-W(R))$, by
the preceding page. The terms used are
$
             c_i Z_(k)(x/R,y_i) R^(-k-1).
$
For $r_i=norm(y_i)/R<1-1/n$ the remaining
series has modulus at most
$C n abs(c_i) r_i^M$ by the geometric bound
and $abs(Z_(k)(e,y_i))<=norm(y_i)^k$.
For $r_i>=1-1/n$, each subtracted term has
modulus at most $C abs(c_i)r_i^M$ since
$M=O(n)$. The original summand is bounded
using $abs(c_i)<=C abs(c_i)r_i^M$ and its
actual distance denominator. Thus (9)
proves (10), also when individual
coefficients are very large.

Use the same smooth radial mollification
at radius $n^(-8)$ as in the #tp, writing
$V$ for the mollified potential. On
$abs(log norm(x))<=3/4$ we obtain
$
      abs(V)+norm(grad V)<= C n^C exp(-W(norm(x))).
$
Indeed $W$ varies by $O(n^(-7))$ on the
small ball. Integrating each singular
denominator against the mollifier or its
absolute first derivatives costs only a
power of $n$.

#pagebreak()
= A family of tests

Put
$
 S(x)&=m log norm(x)+kappa L log^2 norm(x), \
 F_(p)(x)&=S(x)+L p dot x.
$
For $norm(p)<=p_0$, with a small fixed
$p_0>0$ chosen below, define
$
 H_p=max_(abs(log norm(y_i))<=1) (log c_i+F_(p)(y_i)),
                   quad g_p=F_p-H_p .
$
Take any maximizing position $b_p$. It
has coefficient of log equal to $-g_(p)(b_p)$.
At a repeated position this assertion
uses a maximizing label. Write $b$ for a maximizing position at
the current tilt.

We have $H_p>=-L p_0$ from the original
winner. By (9) at $R=norm(y_i)$ the
maximized expression is at most
$
              C-7 kappa L log^2 norm(y_i)+e L p_0 .
$
Choose $p_0$ sufficiently small compared
with $kappa$. Then
$
         abs(log norm(b_p))<1/8, quad
         g_(p)(x)<= W(norm(x))-c L
                   quad (1/2<=abs(log norm(x))<=3/4).      quad (11)
$
These margins hold uniformly over all
retained bins and tilts.

Let $chi$ be a smooth cutoff, one through
$abs(log norm(x))<=1/2$ and supported in
$abs(log norm(x))<=3/4$. Our next claim is
$
             norm(e^(g_p) chi V)_2<=C n^C .                quad (12)
$


#pagebreak()
= Keeping the smaller curvature

Uniformly in $p$,
$
               norm(e^(g_p) Delta(chi V))_2<= C n^C .
$
For the derivatives of $chi$ use (11)
and (10) after mollification. The remaining
term uses the mollified point masses.
Those contributing on the support of the
cutoff have $abs(log norm(y_i))<=1$, and
$log c_i+g_(p)(y_i)<=0$ by definition.
The gradient of the exponent is $O(m)$ on
this annulus, so mollification preserves
this estimate up to a constant.

Write $g=g_p$, $T=grad^2 g$ and $v=grad g$.
At $R=norm(x)$ put
$
                   a=m+2 kappa L log R.
$
Then $v=a x/R^2+L p$ has norm comparable
to $m$. The Hessian eigenvalues are
$
       lambda_r=frac(-a+2 kappa L,R^2), quad
       lambda_t=frac(a,R^2)
$
in the radial and each tangential
direction respectively. In particular
the trace on any two-plane is at least
$c L$.

Put $f=chi V$, $u=e^g f$ and
$
     e^g Delta f &=(P+A_1)u, \
     P &=Delta+norm(v)^2, \
     A_1 &=-2 v dot grad - Delta g .
$
The radial eigenvalue is negative. We
will use a scalar correction of negative
sign and keep the full square of $A_1$.

#pagebreak()
= The weighted inequality

The commutator calculation on page ten
of the #tp, here with the exponent
already including its large parameter,
gives for a smooth real $l$ with first
two derivatives and value $O(m)$
$
  norm((P+A_1)u)_2^2
  &>=norm(A_1 u)_2^2-C m^2 norm(u)_2^2 \
  &quad + 4 integral (T+l I)[grad u,grad u] \
  &quad + 4 integral (T[v,v]-l norm(v)^2)u^2 .
$
Indeed $P$ is symmetric, $A_1$ skew,
the cross term uses $T$ and the lower
order term $-Delta^2 g$, and one bounds
$norm(P u)_2^2$ from below by expanding
$norm(P u+2l u)_2^2>=0$.

Use $l=(-a+kappa L)/R^2$. Since
$lambda_r$ is the smaller eigenvalue,
$
           T[v,v]-l norm(v)^2>=c L m^2 .
$
Let $e_r=x/R$, $e_v=v/norm(v)$. For
any vector $w$ we have
$
 (T+l I)[w,w]
     &>= c L norm(w)^2-C m abs(e_r dot w)^2 \
     &>= c' L norm(w)^2-C' m abs(e_v dot w)^2 .
$
Here $norm(e_r-e_v)<= C L p_0/m$ so
the incurred error in the first term
is at most $C L p_0^2 norm(w)^2$, absorbed
by decreasing $p_0$. All constants can
depend on $kappa$.

Now $norm(A_1 u)_2^2$ is at least
$c m^2 norm(e_v dot grad u)_2^2-C m^2 norm(u)_2^2$.
This absorbs the negative derivative
term. Since $L$ tends to infinity,
the resulting lower bound is
$c' L m^2 norm(u)_2^2$, proving (12).

#pagebreak()
= Two maximizing positions

Compare tilts $p,q$ in this ball and
take $b=b_p$, $b'=b_q$. Write
$
 D=norm(q-p), quad h=g_(p)(b), quad
 P_0=norm(grad g_(p)(b)), quad e=frac(grad g_(p)(b),P_0).
$
We have
$
 g_(q)(x)-g_(p)(x)
      =L ((q-p) dot (x-b)-d)
$
where $0<=d<=D norm(b-b')$. This follows
by comparing the maxima at the two
positions.

Fix a sufficiently small $s>0$, independent
of $n$. We will prove that whenever
$
                     norm(b-b')<=c_0 s                     quad (13)
$
with a small fixed $c_0>0$, then
$
 c L s(s+D)<=sum_(norm(y_i-b)<=3s)
              log frac(C,max(rho,norm(y_i-b)/s)),           quad (14) \
                   rho=c_1 frac(L,m) (s+D)
$
for some fixed positive $c,c_1,C$.
The estimate includes the choice $p=q$.
It holds for all large $n$ depending on $s$,
uniformly in the retained bin, both tilts
and the choice of maximizing labels.

The geometry of the two-plane trace and
of the linear difference both matter.
In particular a loss of order $m s^3$
in comparing points on a fiber could
exceed the entire desired gain if $m/L$
is unbounded. We give the details.

#pagebreak()
= Clearing a small real center

Use
$
    x_s=b+s e, quad Y_i=frac(y_i-x_s,s), quad
    d_i=norm(Y_i).
$
Delete the labels with $d_i<1/4$.
Their total absolute coefficient is at most
$
                  C n exp(-h-2 P_0 s/3).
$
Indeed $P_0$ is comparable to $m$, and
$g_p$ on this ball is at least
$h+3P_0 s/4-C m s^2$. Use the definition
of $H_p$ and the fact that all positions
there are in the tested annulus of the
maximization. The negative label stays out.

Let $U'$ denote the potential of the
remaining list. At $x$ within $3s$ of $b$
and with distance at least $n^(-4)$
from the retained poles, we have
$
    abs(U'(x))+norm(grad U'(x))<=C n^C exp(-T_(*)(x)), \
    T_(*)(x)=min(max(g_(p)(x),g_(q)(x)),h+P_0 s/2).            quad (15)
$
On the ball of radius $n^(-5)$ about
$x$, the mollified potential minus the
deleted mollified terms equals $U'$ and
is harmonic. Apply (12) for each of the
two tests, using that the exponents vary
by at most a constant on that small ball.
The deleted mollified terms are bounded
by their total absolute coefficient times
a power of $n$. Thus the local $L^2$ bound
gives (15) by harmonic interior estimates.

The estimate is relative to $h$, which
can be negative. No normalized individual
coefficient bound outside this annulus is
needed.

#pagebreak()
= Projection of the real estimates

For unit $v$ perpendicular to $e$ take
$u$ a unit normal to their plane. For the
retained labels put
$
 Z_i=frac(Y_i,d_i^2), quad z_i=(e+ii v) dot Z_i, quad
            G(z)=sum_i frac(c_i,d_(i)(z-z_i)).
$
For $B=e Re z+v Im z+u w$ and $z$ off
the projected locations we have
$
 G(z)=-frac(1,2) integral_RR (e-ii v) dot grad_(B)
       (frac(s,norm(B))U'(x_s+frac(s B,norm(B)^2))) dif w .
$
Indeed the potential in parentheses is
$sum_i c_i/(d_i norm(B-Z_i))$. Integrating
its indicated derivative gives the identity
as on page twelve of the #tp.

Take circles $abs(z+1)=r$, $1/16<=r<=1/8$,
with clearance $n^(-2)$ from the $z_i$.
Set
$
   Y=e+frac(B,norm(B)^2), quad
   Y_0=e+frac(e Re z+v Im z,abs(z)^2).
$
The point in $U'$ is $b+s Y$ with
$norm(Y)<3$. Its distances to the retained
labels are $s d_i norm(B-Z_i)/norm(B)$.
These are at least $c s n^(-2)$ for
$norm(B)<=8$, and at least $s/8$ otherwise
since $d_i>=1/4$.

Thus (15) applies. Differentiating in the
integral costs at most a constant times
$(1+w^2)^(-1)$ multiplying that bound.
An estimate for $T_(*)(b+s Y)$ from below,
uniform in real $w$, gives the same
rate for $G$ up to a polynomial factor.


#pagebreak()
= The missing coordinate

Write $a_0=abs(w)/sqrt(1+w^2)$. In the
plane of $e,v$ the displacement $Y-Y_0$
has norm at most $C a_0^2$ and its component
along $e$ is at least $c a_0^2$. Indeed that
component equals
$
       frac(-Re z dot w^2,abs(z)^2 (abs(z)^2+w^2)).
$
The missing component along $u$ has
modulus at most $C a_0$.

At $x_0=b+s Y_0$ the gradient of $g_p$
differs from $P_0 e$ by $O(m s)$, but
its $u$ component is only $O(L s)$.
To see this, write
$
   grad g_(p)(x)=f(norm(x)) x + L p, quad
   f(R)=frac(m+2 kappa L log R,R^2).
$
The component vanishes at $b$, so
$abs(u dot b)<=C L/m$. Since $u dot x_0=u dot b$
and $f'=O(m)$ near this annulus, the
claim follows.

Taylor expansion at $x_0$ therefore gives
$
    g_(p)(b+s Y)>=g_(p)(x_0)+c m s a_0^2-C L s^2 a_0 .
$
Indeed errors $O(m s^2 a_0^2)$ are absorbed
by the positive displacement term. For
the maximum of both tests add the positive
part of their difference. Its variation
on the fiber from $w=0$ is bounded by
$C L D s a_0$. Completing the square
absorbs both linear errors at cost
$
             C frac(L^2,m) s (s^2+D^2).
$

#pagebreak()
= The gain on a circle

With $[t]_+=max(t,0)$ define
$
 R(z)&=g_(p)(b+s Y_0)
           +L s [(q-p) dot Y_0-d/s]_+ \
     &quad -C frac(L^2,m) s(s^2+D^2).
$
Then $T_(*)(b+s Y)>=R(z)$. The cutoff
$h+P_0 s/2$ still works because
$norm(Y_0)=abs(1+1/z)<=1/7$ and
$g_(p)(b+s Y_0)<=h+P_0 s/7+C m s^2$.
Take $p_0$ small and then $s$ small.

On every circle as above,
$
        avg g_(p)(b+s Y_0)>=h+c L s^2 .
$
The coordinates of $Y_0$ in the plane
are the real and negative imaginary
parts of $1+1/z$. This is a conformal
change up to reflection, with derivative
bounded below in modulus throughout the
disk and $Y_0=0$ at $-1$. Thus the planar
Laplacian of the composition is at least
$c L s^2$ by the trace bound on page ten.
Apply submean after subtracting a small
multiple of $L s^2 abs(z+1)^2$.

Restrict $v$ to those directions for which
the projection of $q-p$ onto the plane has
norm at least $D/2$. These directions have
at least a fixed positive fraction of the
circle measure. The variable
$X=(q-p) dot Y_0$ has mean zero, second
moment at least $c D^2$ and modulus
at most $C D$. This follows by expanding
$1+1/z=-sum_(k>=1)(z+1)^k$. In particular
$avg [X]_+>=c' D$.

#pagebreak()
= Retaining the gain after projection

By (13) we have $d/s<=c_0 D$. Take $c_0$
small so the positive part still gives
a fixed multiple of $D$ on average.
By $L<=m$ and $D<=2p_0$ we can take
$p_0,s$ so small, in terms of the fixed
constants, that
$
                   avg R>=h+c L s(s+D).
$
All estimates above use constants valid
uniformly for sufficiently small $p_0,s$.
First fix $kappa$ on page seven, then
$p_0$ and $c_0$, then the allowable
upper bound on $s$.

Use
$
                 Q(z)=product_(d_i<=2) frac(z-z_i,8)
$
over retained labels. Then $Q G$ is
holomorphic on $abs(z+1)<=1/8$, since the
other $z_i$ have modulus below $1/2$.
Also $abs(Q)<=1$ there by $d_i>=1/4$.
For each allowed $v$ there is a circle
of radius $r in [1/16,1/8]$ with the
required clearance, as the forbidden
intervals have total length $O(1/n)$.

On that circle (15) and the projection
give $log abs(Q G)<=-R+C log n$.
Use subharmonicity with the Poisson
kernel. The nonconstant variation of
$R$ is $O(m s)$. At $abs(z+1)<=r/2$
the kernel differs from its central value
by $O(abs(z+1))$. Hence
$
        abs(Q G)<=exp(-h-c L s(s+D))                         quad (16)
$
on $abs(z+1)<=rho=c_1 (L/m)(s+D)$ for
a small fixed $c_1>0$, ensuring $rho<=1/32$.
Here $L s^2$ dominates $log n$ by (8) for
large enough $n$ at each fixed $s$.

#pagebreak()
= Positive residues and the count

For some allowed $v$ and some radius
$t in [rho/2,rho]$, the circle about $-1$
of radius $t$ avoids all projected locations
and satisfies
$
         -log abs(Q)<=sum_(d_i<=2)
                  log frac(C,max(rho,norm(y_i-b)/s)).
$
Indeed first bound each cost on the circle
by $log(8/abs(t-abs(z_i+1)))$. Its mean in
$t$ is at most $log(C/max(rho,abs(z_i+1)))$
by scaling if $abs(z_i+1)<=2rho$, and
directly otherwise.

Next average over the allowed directions.
We have
$
 z_i+1=(e+ii v) dot (Z_i+e), quad
 norm(Z_i+e)=frac(norm(y_i-b),s d_i).
$
The longitudinal or the transverse component
of $Z_i+e$ has at least half its norm.
In the transverse case the projection
costs at most a constant more on average,
by integrability of the negative log of
the absolute cosine and the uniform
positive fraction of allowed directions.
This gives the bound, also retaining the
separate bound with denominator $rho$.

The label at $b$ has $d_i=1$, $z_i=-1$
and coefficient $exp(-h)$. Every residue
inside is positive, even when projected
locations coincide. The negative label
at zero is outside the real ball and
has $d_i>2$. Thus the integral of $G$
on the circle divided by $2 pi ii$ is
at least $exp(-h)$. Combining with (16)
proves (14), since each $d_i<=2$ gives
$norm(y_i-b)<=3s$. Increase $C$ to make
all the added costs positive.


#pagebreak()
= Covering the tilts

Fix $s=2^(-J)$ sufficiently small and take
$n$ large, in particular $J_n>=J$.
Partition the region of possible maximizing
positions in $y$ coordinates into half-open
cubes of side $c_0 s/4$. In each cube $P$
meeting a maximizing position select one
such position $b(P)$ and a tilt selecting it.
Only finitely many cubes occur.

Write
$
 A_P=sum_(norm(y_i-b(P))<=3s)
      log frac(C,max(c_1 s L/m,norm(y_i-b(P))/s)).
$
By (14), every tilt with a maximizing
position in $P$ is within $C A_P/(L s)$
of the selected tilt. Indeed (13) holds
and we have only decreased the denominator
inside the log. These balls cover the
whole fixed ball of tilts, including when
maxima are not unique. Thus by volume
$
                      L s <= C (sum_P A_P^3)^(1/3).        quad (17)
$
No regularity of a choice of maximizers is
used.

Put
$
 M_(P,j)=card {i:norm(y_i-b(P))<=4 dot 2^(-j)}.
$
A dyadic sum of the logarithms gives
$
 A_P <= C sum_(j=J)^(J_n) M_(P,j)
         + C (log(B_n+2)+J) M_(P,J_n).
$
Indeed for distances beyond $4 dot 2^(-J_n)$
the number of included scales controls the
log cost up to a fixed factor. In the last
ball the cost is at most
$C+log(m/L)+log(1/s)$ by (8), and
$log(1/s)=J log 2$.

#pagebreak()
= The last mesh

We thus have
$
 A_P <= C sum_(j=J)^(J_n) M_(P,j)
         + C log(B_n+2) M_(P,J_n)
         + C J M_(P,J_n).                                 quad (18)
$
We keep the $J$ term explicitly, since
$B_n$ may be bounded even with $J$ large.

In the bin under study let
$
             U_(l',j)=(sum_Q N_(l',j,Q)^3)^(1/3).
$
We have for all $J<=j<=J_n$
$
          (sum_P M_(P,j)^3)^(1/3)
                    <= C sum_(abs(l'-l)<=2) U_(l',j).       quad (19)
$
All contributing relative radii are between
$1/2$ and two, for sufficiently small $s$
by (11). Hence the bins are as indicated,
and they are tested bins since the original
winning radius is at least $n^(-A-o(1))$.
Indeed even a fixed fraction of this radius
exceeds $n^(-A-1)$ for large $n$.

After conversion from $y$ coordinates to
the coordinates of $l'$, each ball in
$M_(P,j)$ meets at most a fixed number of
mesh cubes. Conversely each mesh cube is
used by at most a fixed number of the balls,
since their centers belong to distinct
cubes of side $c_0 s/4$ and $2^(-j)<=s$.
The conversion factors are bounded above
and below. Cubing the sums with boundedly
many terms and adding proves (19).

#pagebreak()
= Summing the order intervals

Combine (17) to (19) by the triangle
inequality for the cubic norm. Sum over
all the retained intervals. Each bin has
at most one such interval and each nearby
bin is charged at most five times. The
total length is at least $alpha n/2$, so
after division by $n$,
$
    c s &<= sum_(j=J)^(J_n) 2^(-j) E_(j)(n) \
        &quad + (log(B_n+2)+J) 2^(-J_n) E_(J_n)(n).         quad (20)
$
If the tail supremum of $E_j$ merely tends
to zero as in (5), the first term divided
by $s$ tends to zero in the specified order
of limits.

For the last term take the limit in $n$
with $J$ still fixed. From $J_n -> infinity$
and (5) we have $E_(J_n)(n) ->0$.
The other factor is bounded by (3) with
a vanishing contribution from $J 2^(-J_n)$.
Thus the last term vanishes even after
division by this fixed $s$.

Now let $J$ tend to infinity. The left side
divided by $s$ is fixed and positive, a
contradiction. This proves the theorem.

The last term explains the resolution in
the test. It costs a logarithm of the
number of radial bins, regardless of the
numbers of sites per bin or the strength
ratios. There is no test at a finer mesh
than $2^(-J_n)$.

#pagebreak()
= What the moment test adds

The theorem allows the full asymptotic
number of labels on two-dimensional patches,
with arbitrary positive masses and no
control on the number of labels per ball
of radius $1/sqrt(n)$. The normalized
probability mass can concentrate at much
smaller inverse radii than the positions
carrying most of the count.

The #sf treats a different regime. For
instance it can handle arbitrary count
distributions on a sphere with a lower
second radial moment. The #pr and the #tp
can detect particular limiting pressures,
even if the cube condition fails. Here
we impose no regularity on the limiting
pressure or on the dependence of strength
on position. The range of radial orders is
used before applying any tilt.

There is still an obstruction to this proof
when the relative counts are concentrated
at small dimension. For instance a limiting
uniform distribution along a straight line
segment in one annulus can have order
$2^j$ occupied cubes of comparable mass
at mesh $2^(-j)$. Its scaled quantity in
(4) then has order $2^(j/3)$, so (20)
does not contradict such counts.
Other tests can succeed for lines. The
example concerns the cubic estimate itself.

The proof uses positivity for the final
residues and gives no unconditional result
for general signed ratios. Even for all
positive ratios, the unrestricted moment
and equilibrium count questions remain
open here.
