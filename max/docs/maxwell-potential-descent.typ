#set document(title: "Potential descent and exceptional strengths for planar Coulomb arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let gp = link("maxwell-green-poles.typ")[the Green estimate]
#let ic = link("maxwell-infinity-chart.typ")[the inverse-distance chart]
#let pc = link("maxwell-plane-chart.typ")[the planar estimate]

= An estimate without a potential threshold

Vary one strength in a planar array of signed Coulomb
charges, keeping all others fixed. We give an exponential
tail for the number of off-plane equilibria over a real
strength interval. The estimate includes isolated roots
at zero potential and arbitrarily close to that level.
It uses area in a complex strength disk and then a
logarithmic potential to return to the real interval.

For example, take $n>=5$ sites $(t_i,t_i^2,0)$ with
$abs(t_i)<=1$ and gaps at least $n^(-A)$, and real
charges $n^(-A)<=abs(q_i)<=1$, for fixed $A>=1$.
Choose any one label $j$ and replace $q_j$ by $z q_j$.
There are constants $C_A$ and $C$ such that for $T>=1$
outside a subset of $[3/4,5/4]$ of length at most
$C exp(-T)$ the total number of isolated physical
equilibria is at most
$
                     T exp(C_A (log n)^3).                    quad (1)
$
This includes the roots in the plane by #pc.

For any fixed $c>0$, inputs with at least $exp(c n)$
isolated equilibria thus occupy at most
$exp(-exp(c n/2))$ in length for large $n$, on every
such interval of multipliers. No restriction is put on
how the other strengths were chosen within their margins.
The same statement holds for a fixed ellipse with the
corresponding pair separation.

This is a paper argument. It does not exclude exceptional
values of the multiplier, including the original value one.

#pagebreak()
= The general statement

Use the hypotheses and notation of #gp. Take
$n>=5$ sites $(p_i,0)$, $p_i in RR^2$, with
$
 H>=log(n+2), quad norm(p_i)<=2, quad
                      e^(-H)<=abs(q_i)<=1
$
and double triangle areas at least $e^(-H)$.
Take $1<=kappa<=n$ bounding the number of crossings
of all the thresholds of page two there, in one cyclic
order. Test a triangle of circumcenter $c$ and radius
$R$ when some other site satisfies
$
           abs(norm(p_i-c)^2-R^2)<=exp(-C_0 H)
$
for the same sufficiently large absolute $C_0$.
Require $m<=R<=M$ for the tested triangles, with
$0<=m<=M$, $1<=M<=e^H$. For $s>=0$, $s^2+m^2>0$,
put
$
 d=max(1,ceil(2 M/sqrt(s^2+m^2))), quad
 K=kappa d^2 H^2, quad E=exp(C K H).
$
All constants in $E$ are absolute and may increase.

*Theorem.* Fix a label $j$. For real $z$ let $N(z)$
count off-plane equilibria with $abs(Z)>=s$, where
$Z$ is the normal coordinate, for strengths $q_i$
except $z q_j$ at $j$. Count isolated complex zeros
on the physical branches with their multiplicities.
There is a positive measure $nu$ of mass at most one
on $abs(w-1)<=1/2$ such that for every
$z in [3/4,5/4]$
$
 N(z)<=E (1+integral log frac(2,abs(z-w)) dif nu(w)).          quad (2)
$
The right side may be infinite. Outside disks of total
radii $C exp(-T)$ one has $N(z)<=T E$ for $T>=1$,
with a possible increase of $C$ in $E$. On page
twelve we include isolated real roots even when complex
isolation is unknown.

#pagebreak()
= The variable and the trace

We may suppose $d<=n$. For larger $d$, the crude
isolated complex count $2^n n^(O(1))$ of #gp suffices,
with the last page still applying to real isolation.
Write $P$ for a bound $exp(C H)$ with an absolute
constant allowed to increase. In particular $K<=P$.

Allow complex strengths $b_i$ for $i!=j$ sufficiently
near the given $q_i$ and use $b_j=z q_j$,
$abs(z-1)<=1/2$. All of these have relative moduli
between $1/2$ and $2$. With $x in CC^2$, the equations
for one projected lift are
$
 Q_i=D-2 p_i dot x+norm(p_i)^2=r_i^2!=0, \
 sum_i frac(b_i,r_i^3) (1,p_i)=0, quad V=sum_i b_i/r_i .     quad (3)
$
Here $Z^2=D-x dot x$. At off-plane roots this last
square root costs a factor at most two.

First take the fixed other strengths generic. Except
at finitely many $z$ all lifts are simple, finite in
number, and follow local holomorphic branches. These
are the good inputs of #gp, page thirteen. One can
choose this line through a good point by density,
or project the generic exceptional set to all
coordinates except $j$ and exclude lines contained
in it. Indeed the complement of a nonempty Zariski
open set cuts every line meeting the open set in
finitely many points.

On these branches
$
       dif V=q_j v dif z, quad v=1/r_j .                      quad (4)
$
As in #ic all position derivatives drop out by (3).
In particular zeros of $V$ are isolated on a good
branch. The lift sums below are taken over good inputs
and ignore the finitely many exceptional parameters
when integrating. No minimum on the distance to these
parameters is used.

#pagebreak()
= A detector independent of the potential

Use pages four to seven of #gp. We recall the inputs
to make the dependence of the estimates explicit.
Put $S=norm((1,x,D))$, $u=min_i abs(Q_i)/S$ and take
$u>=tau$ with $tau=exp(-C H)$ as there. All physical
lifts have $u>2 tau$. On this region
$
       abs(V)<=P, quad abs(V)<=P abs(v)^3 .                  quad (5)
$
Indeed $V=sum_i b_i norm(p_i)^2/r_i^3$ and all
radical ratios are bounded by $P$. Write
$R=abs(V)/P_0<=1$ with a fixed $P_0=exp(C H)$
large enough also for
$V_*=abs(V) max(1,max_i abs(r_i)^3)$ of #gp.
Indeed the second identity just used for $V$ gives
this bound as well.

Take the two numerators and the same averaged pole
as there, one numerator at a time. In the notation
$J_*=log abs(N)-a J(Q_k)$ use
$
     B=frac(log abs(Y),C_1 kappa H)+J_*-1/2 ,
     quad Y=product_(i arrow.r l) frac(1+r_i/r_l,2).
$
Thus $B<=C d H$, and on $tau<=u<=2 tau$ one has
$B<=-1/3$ by fixing $C_1$ sufficiently large. We set
$B=-infinity$ for $u<tau$ or at zeros of $Y$ or $N$. At a physical root with
$abs(Z)>=s$ at least one numerator gives $B>=1$
since $J_*>=log 5$ and $abs(Y)>=1$.

These estimates and the sign trace bound used next
are uniform in the strength disk. For instance one
may take the input margins in #gp with $H$ increased
by an absolute constant and one common normalization
of the strengths by a factor two. This only shrinks
the set of tested triangles. The auxiliary constants
in $tau$, the pole radius and $P_0$ can be fixed for
this whole range before varying $z$.

#pagebreak()
= Two uniform bounds

First, for an absolute $C$ and $p_0=ceil(C K)$,
$
                sum_(B>0) R^(p_0)<=E .                       quad (6)
$
Use the trace bound on the last step of #gp, with
$1/2$ in its detector replaced by $1/4$. This change
keeps the cutoff zero on the collar by page four.
The upper bound there and the two lower bounds on
the error set in #gp change only by absolute factors
in their constants. The proof applies at complex good
inputs too. It uses no reality up to the transfer to
physical points. For $B>0$, $R>=exp(-L)$, $L>=1$,
the modified test of that note is bounded below by
one after fixing its absolute constants sufficiently
large, since $V_*>=abs(V)$. Thus the number of such
points is at most $exp(C K (L+H))$. Summing over
integer bands of $-log R$ proves (6). This is the
pointwise estimate with a potential weight. The same
proof gives (6) with $R$ replaced by $V_* /P_0$,
but (6) alone suffices for our descent.

Second, on the parts of branches with $B>=0$,
the negative part of $Delta B$ is bounded by measures
whose sum projected to the strength disk is a positive
measure $mu$ with
$
                       mu("disk")<=E .                       quad (7)
$
We give details since here we need *no* potential
threshold. Laplacians include the usual area element
in a local holomorphic coordinate. With $l=1/Q_k$,
$rho=exp(-C H)$ as in #gp, the measure per branch
is bounded by
$
 C d rho^(-2) bold(1)_(rho<=abs(l)<=2rho) abs(dif l)^2 .
$
This is the averaged pole calculation there. Restrict
to $B>=0$ and the stated outer region. We next
verify that the area cost stays bounded even if
$V$ vanishes throughout a limiting component.

#pagebreak()
= Unweighted pole area

Over the pole band use the normalized curves of #ic.
There $abs(v)<delta/2$ after the choice of $rho$ by
(8) of that note, and $l$ extends holomorphically
with $abs(l)<=P$ over $abs(v)<2 delta$. Write $Y_j$
for the path product omitting the two edges at $j$.
On the relevant band $abs(Y)<=P abs(Y_j)$.
The condition $B>=0$ implies
$
                abs(Y_j)>=exp(-C kappa d H^2)
$
by the bounds on $J_*$ and the detector definition.
On the whole cover
$
      sum_("fiber over "v) (abs(Y_j)^2+abs(l Y_j)^2)
                                <=exp(C kappa H)
$
by (3) of #ic. These sums count local degrees.

For either holomorphic function $f=Y_j,l Y_j$, integrate
$Delta abs(f)^2=4 abs(dif f)^2$ against a smooth
cutoff of $v$ equal to one on the half disk of radius
$delta/2$, between zero and one, and supported in
$abs(v)<delta$. Its Laplacian in modulus is at most
$C delta^(-2) abs(dif v)^2$ on the cover. By integration
by parts and the fiber bound,
$
   integral_(abs(v)<=delta/2) abs(dif f)^2<=exp(C kappa H).
$
Using $Y_j dif l=dif(l Y_j)-l dif Y_j$ and the lower
bound on $abs(Y_j)$ proves (7). Indeed every simple
branch to be counted is represented on this cover.
Change of variables counts repetitions over $z$
and there is no need for a ramification bound.

On good inputs all our branch sums are locally smooth
where $B>0$ and $V!=0$. The measure just bounded
controls the error when using a positive part at the
edge of this region. It requires no bound on its
logarithmic potential at the central strength.

#pagebreak()
= A convex function of two arguments

For $0<t<=1/4$, define on $b>0,L<=0$
$
       Phi_t (b,L)=b^2 exp(t L/b), quad a=-t L/b .
$
Give it value zero for $b<=0$ or $L=-infinity$.
On the smooth part its $b$ derivative is
$b(2+a)e^(-a)$, between zero and $2b$. Its Hessian is
$
     e^(-a) mat(
        2+2a+a^2, t(1+a) ;
        t(1+a), t^2
     ).
$
This is positive definite. In particular on any two
real increments $h,k$ its quadratic form is at least
$
                     frac(t^2 e^(-a),2+2a+a^2) k^2
$
by minimizing in $h$. The extension through $b=0$
is convex, since the first derivatives go to zero
there. At a logarithmic zero in $L$ the composition
below is continuous.

On a good branch take $b=B$, $L=log R$ and
$F_t=Phi_t (B,log R)$. By the chain rule, (4) and
the Hessian bound, on $B>0$, $V!=0$,
$
 Delta F_t >=
      frac(t^2 e^(-a),2+2a+a^2)
      abs(frac(q_j v,V))^2 dif A_z - P dif mu_"branch".       quad (8)
$
Here $dif A_z$ is planar area, and $mu_"branch"$
is the measure of page five. The log of $R$ is
harmonic with squared gradient $abs(q_j v/V)^2$.
By (5), $abs(q_j v/V)^2>=P^(-1) R^(-4/3)$.
Since
$
  B^2 (2+2a+a^2)<=2(B+t abs(log R))^2<=P R^(-1/3),
$
the positive density in (8) is at least
$P^(-1)t^2 F_t/R$.

#pagebreak()
= An area inequality

Sum (8) over the fiber. As an inequality of measures
on the strength disk this gives
$
 Delta sum F_t >= P^(-1)t^2 sum_(B>0) frac(F_t,R)
                           dif A_z -P dif mu .                quad (9)
$
Take the positive densities only on the open set
where they were calculated. Passing through $B=0$
creates no negative measure by the vanishing first
derivatives and convexity there. On neighborhoods
of logarithmic zeros in $Y$ or the numerator the
function is identically zero.

To justify extension through other exceptional points,
one can first add a local continuous function whose
Laplacian is $P dif mu$. Such a potential exists for
the chosen generic line. As on page fourteen of
#gp the measure is dominated by the projection of a
bounded smooth density on a compact part of normalized
curves. Keep just components nonconstant over $z$.
A power map of order $e$ gives a density at worst a
constant times $abs(z-z_*)^(-2+2/e)$, locally in some
$L^p$, $p>1$. This gives a continuous logarithmic
potential by Hölder's inequality. No uniform bound
on it is used.

The resulting subharmonic sum is bounded above
for fixed data by the crude count and the bound on
$B$. It extends through the isolated exceptions
by removability. In doing this one may take the
finitely many bad inputs first as punctures and
work locally at zeros of $V$ on the good branches.
The lower bound by the positive density on the
complement persists by positivity of the extended
Laplacian. This proves (9).

The gain over (6) is that a derivative of the
potential has appeared with a favorable sign.
The next step uses this gain to absorb small $R$
without iterating the estimate.

#pagebreak()
= Descending in one step

Set $t=1/4$, $p=2p_0+4$, and put
$
       X=((7/16)^2-abs(z-1)^2)_+, quad chi=X^p .
$
This is a compactly supported twice continuously
differentiable cutoff in the disk, with
$abs(Delta chi)<=C p^2 X^(p-2) dif A_z$.
Testing (9) and using (7) gives
$
 integral X^p sum_(B>0) frac(F_t,R) dif A_z
       <= E + P integral X^(p-2) sum F_t dif A_z .           quad (10)
$
The second factor $P$ absorbs $p^2$ since $d,kappa<=n$.
For $0<R<=X^2/(2 P)$ absorb the corresponding terms
on the right into half the left side, with this same
fixed $P$. For larger $R$ and $X>0$, use $F_t<=P'$
for another bound $P'=exp(C H)$. By (6) we have
$
 X^(p-2) sum_(R>X^2/(2P)) F_t
   <= P' (2P)^(p_0) X^(p-2-2p_0) E <= E
$
after increasing the constant in $E$. The power of
$X$ is nonnegative even arbitrarily close to the
boundary. This bounds (10) by $E$.

On $B>=1/2$, $F_t/R>=1/4$ since $t/B<=1/2$.
The cutoff is bounded below by $exp(-C p)$ on
$abs(z-1)<=3/8$. We obtain
$
       integral_(abs(z-1)<=3/8)
                 sum_(B>=1/2) 1 dif A_z <= E .               quad (11)
$
Here and in area integrals below, omitting the isolated
zeros of $V$ changes nothing. At no point was the
strength line assumed unramified on a disk of any
specified radius.

#pagebreak()
= Negative moments as well

Use the same argument (8) with $B$ replaced by
$B-1/2$, now with any $0<t<=1/4$. Test against a
smooth nonnegative cutoff supported on $abs(z-1)<3/8$
and equal to one on $abs(z-1)<=1/3$, with bounded
second derivatives. The area term involving the
Laplacian of the cutoff is bounded by (11), since
$Phi_t<=P$ and it can be nonzero only on $B>1/2$.
The pole measure still costs at most $E$.

On $B>=1$ the variable $a$ in (8) is at most
$2t abs(log R)$. Hence
$
 frac(e^(-a),2+2a+a^2)>=c exp(-2a)>=c R^(4t).
$
Taking $t=epsilon/4$, for every $0<epsilon<=1$ we
obtain
$
 integral_(abs(z-1)<=1/3)
     sum_(B>=1) abs(v)^2 R^(-2+epsilon) dif A_z
              <= E epsilon^(-2) .                           quad (12)
$
In particular (5) gives the same estimate with
$R^(-4/3+epsilon)$ in place of $abs(v)^2 R^(-2+epsilon)$.
This is an estimate on a complex disk. We do not
claim these exponents for integration on the real
interval.

The inverse-power estimates also apply to isolated
complex zeros at arbitrary fixed other strengths,
using the strict condition $B>1$ if taking a limit.
Indeed perturb those strengths to the generic ones.
A finite collection of isolated roots at any given
parameter persists in disjoint neighborhoods with
its full multiplicities, by conservation of number.
The weights converge there, tending to infinity at
a zero of $V$. Take lower limits and use Fatou's
lemma off the countable union of exceptional parameters.
The counts of isolated points with open conditions
and nonnegative continuous weights are lower
semicontinuous by the same persistence argument.

#pagebreak()
= A pointwise majorant

For a generic line set
$
               f(z)=sum (B-1/2)_+^2 ,
$
summing over both numerators and all projected lifts.
By (11) its integral on $abs(z-1)<=3/8$ is at most
$E$. As on page eight we have $Delta f>=-P dif mu$,
adding the measures for both numerators. This uses
only the convex nondecreasing square of the positive
part, with first derivative bounded by $P$ on the
range in question. Thus
$
        f(z)-frac(P,2pi) integral log frac(2,abs(z-w))
                                      dif mu(w)
$
extends subharmonically over the open half-radius disk.
The logarithmic potential subtracted here is nonnegative.
By the submean inequality on fixed small disks we get
at every good $z$ with $abs(z-1)<=1/3$
$
        f(z)<=E(1+integral log frac(2,abs(z-w)) dif nu(w)),
$
with a positive measure of mass at most one. We used
(7) to absorb its normalization in $E$.

Now let the fixed other strengths tend to any prescribed
ones along a sequence of generic choices. Pass to a
weak limit of the measures $nu$ on the closed half-radius
disk. For each real $z$ in the desired interval and
any finite sample of isolated physical roots, the
corresponding projected multiplicities persist at all
nearby inputs. At each projected root some $B>=1$,
so $f$ is at least a fixed positive constant times
the sampled count at all good nearby inputs. Include
the factor two for $Z$ in that constant.

Average the majorant on a sufficiently small disk
about $z$. The disk average of the logarithmic kernel
is continuous in $w$, and bounded above by its central
value by superharmonicity. Passing to the weak limit
and using this inequality gives (2), after increasing
the constant in $E$. This procedure allows atoms
in the limiting measure.

#pagebreak()
= Exceptional strengths

If the potential of $nu$ in (2) exceeds $T+1$, some
disk centered at $z$ of radius $r<=2 e^(-T)$ has
mass exceeding $r e^T/2$. Indeed integrate disk
masses against $dif r/r$ from zero to two.
The larger radii cost at most $T$ and the asserted
bound at all smaller radii would cost at most one.
From this family select disjoint disks whose fivefold
enlargements cover the centers by the standard
covering lemma. Their enlarged radii sum to at
most $10 e^(-T)$. This gives the claimed exceptional
set and hence (1) by the examples in #gp and #pc.

We finish by allowing isolated real roots even if
complex isolation is unknown. For fixed other strengths,
there are only finitely many multipliers $z$ with a
positive-dimensional fiber of (3). To see this,
eliminate $z$ and use $v=1/r_j!=0$ as on page three
of #ic. The incidence has dimension at most one.
Indeed a component of dimension at least two with
varying $v$ would have positive-dimensional fibers
for generic $v$, impossible on the punctured disk of
that note. For fixed nonzero $v$ the other two
coordinates $y$ there give the base of a finite
radical cover. The distance forms $g_i$, $i!=j$,
are affine in $y$ with pairwise independent linear
parts by the area hypothesis. Their distinct line
divisors give independent square classes. Thus this
cover away from the lines is irreducible and the
two remaining rows cannot vanish identically,
by changing the sign at one nonzero column in (4)
of #ic. A surface component is impossible here too.

Only constant projections of curve components to $z$
can give positive-dimensional fibers. Add atoms at the
finitely many such parameters in the interval and
rescale the measure by a factor at most two. The
majorant then allows all isolated real roots. The
argument gives no bound at an atom and no uniform
pointwise count at a prescribed strength.
