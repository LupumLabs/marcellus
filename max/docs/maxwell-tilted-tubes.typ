#set document(title: "Tilted harmonic tests in shrinking tubes")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let ac = link("maxwell-axial-contact.typ")[axial contact theorem]
#let aj = link("maxwell-axial-jets.typ")[harmonic jets]
#let tw = link("maxwell-transverse-width.typ")[transverse width theorem]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let grad = math.nabla

= A test at any shrinking width

Take at most $n$ real positions $a_i$ in
the three-dimensional unit ball with
positive weights $w_i$ of sum one. Use
the complex bilinear product and Hermitian
norm. Put
$
 M_j=sup_(z dot z=0,norm(z)=1)
                    abs(sum_i w_i (z dot a_i)^j).
$
We seek integers
$
             1<=j=o(n), quad M_j>=exp(-o(n log n)).       quad (1)
$

Suppose some position stays away from
zero with weight at least $exp(-O(n))$.
The #ac allows a tube of width $C/n$.
The #tw allows $o(1/sqrt(n))$ with a
condition on transverse concentration.
Here we allow *any* width $h->0$ with
$n h->infinity$ under a local count
condition. One version asks
for bounded counts in balls of radius
$sqrt(h/n)$ away from zero. There is also
a result without counts for points close
to a graph with vanishing slope.

Our test uses high powers of affine
functions with complex null gradient.
A small fixed tilt lets angular averaging
control oscillation along the axis. A
second, varying tilt separates points
that would otherwise give the same
angular frequency. These are paper results.

#pagebreak()
= The lists and the conclusion

Write $a_i=(t_i,X_i)$ in orthonormal
coordinates allowed to depend on $n$.
Use $e_0$ for the axial unit vector and
identify the transverse plane with $RR^2$.
Take a tube list with
$
               norm(X_i)<= C h, quad 1/n<=h=h_n->0 .       quad (2)
$
On the remaining list allow $norm(a_i)<=r_n$
where $r_n->0$, or $w_i<=exp(-L_n n)$
where $L_n->infinity$. There must be a
tube label with
$
             abs(t_i)>=c, quad w_i>=exp(-C' n)              quad (3)
$
for all large $n$. Take $C,C'>=1$, $0<c<=1$
fixed. Set
$
                sigma=sqrt(h/n), quad N=n sigma=sqrt(n h).
$

*Theorem.* Under either of the following
conditions, for each fixed $0<beta<=1$
there are $kappa>0$ and $B<infinity$ such
that for all large $n$
$
           max_(kappa n<=j<=beta n) M_j >=exp(-B n).         quad (4)
$

+ *Local counts.* Take $N->infinity$.
  For each fixed $d>0$ assume a bounded
  number of tube labels with $abs(t_i)>=d$
  in every ball of radius $sigma$. The
  weaker test on the next page suffices.
+ *Graphs.* For every fixed $d>0$ and
  pairs of tube labels with $min(abs(t_i),abs(t_l))>=d$
  assume, uniformly,
  $
      norm(X_i-X_l)<=o(1) (abs(t_i-t_l)+1/n).                quad (5)
  $

Taking $beta$ down to zero sufficiently
slowly gives (1). The proof gives $kappa,B$
depending only on $beta,c,C,C'$.

#pagebreak()
= Counts in cylinders and weight intervals

Here is the weaker test. For each $d>0$
restrict the tube list to $abs(t_i)>=d$.
Allow a partition of the restricted list
into groups of diameter uniformly $o(1/n)$.
Use one representative $a$ from each
group, with mark
$
              tau=-frac(1,n) log W
$
for the group's total weight $W$. Singleton
groups are always allowed.

In a ball of radius $sigma$, count
representatives subject to
$
 abs(tau-F dot a-b)<=H_n/n, quad
                 norm(Pi_D (a-x))<=s sigma .                 quad (6)
$
Here $H_n->infinity$ can grow arbitrarily
slowly and $Pi_D$ projects orthogonally onto
the plane perpendicular to $D$. Use
any vector $F$ of bounded norm, real $b$,
point $x$, unit direction $D$ within angle
$1/10$ of $±e_0$ and $0<s<=1$.
The axis of this cylinder need not meet
the center of the ball.

Require, uniformly, an upper bound
$
             K(1+m_n s^alpha), quad alpha>0,                quad (7)
$
where $K$ may depend on $d$ and the norm
bound for $F$, and $m_n>=0$ satisfies
$
 m_n times cases(
 N^(-1/2) quad & alpha>1/2,
 N^(-1/2) log(2N) quad & alpha=1/2,
 N^(-alpha) quad & 0<alpha<1/2
 ) -> 0 .
$
The parameters may be chosen anew for
each fixed $d$ and norm bound. The first
test in (6) can be dropped if the geometry
alone gives (7). Bounded counts on page
two give (7) with $m_n=0$.

#pagebreak()
= A joint regular grid

For any $h->0$ with $N->infinity$ fix
$0<=theta<1/2$ and take
$
 J=floor(frac(1,2 sigma N^theta)), quad
                      H=floor(N^(1+theta)).
$
Both tend to infinity since $sigma=h/N$.
Use $J H<=n/2$ labels with
$
 t=frac(j,2J), quad X=h(y,y^2-1/3), quad y=frac(l,H)
$
for $1<=j<=J$, $1<=l<=H$. The norm bound
holds for large $n$. Any ball on page
three meets a bounded number of axial
rows since their spacing is at least
$sigma N^theta$. Within a row the projection
$Pi_D$ contracts distances by a factor
no smaller than $cos(1/10)$. Hence in the
cylinder, differences of $y$ are at most
$O(s sigma/h)=O(s/N)$. The count is
$
               O(1+H s/N)=O(1+N^theta s).
$
This gives (7) with $alpha=1$ for *all*
weights. For $theta>0$ one can have
$asymp N^theta$ labels in a ball of radius
$sigma$, by taking an interior segment
of a row. This rules out even the bounded
ball count on page two.

Grouping allows $n$ labels on an arc of
diameter $o(1/n)$ as one representative. More generally the
weights alone can separate a tight group
of labels. For instance if the diameter
is $O(1/n)$, consecutive sorted log weights
have gaps tending uniformly to infinity and
we take singleton groups, choosing $H_n$
below the smallest gap
ensures only $O(1)$ of these labels can
pass the first test in (6).

#pagebreak()
= Scope of the examples

Take $h=n^(-a)$ for $0<a<=1/2$ in the
grid, and weights
$
                      exp(-n(1+p t))
$
for fixed $p>0$. Put the rest of the mass
within $n^(-gamma)$ of zero for fixed
$gamma>0$. These data meet (3). One can
even cancel all positive harmonic moments
through $floor(sqrt(n)/3)$ exactly. Apply
the positive sphere construction on page
five of the #tw, which needs only the
grid weight bound $exp(-n)$, unit position
bound and space for at most
$(floor(sqrt(n)/3)+1)^2$ extra labels.

The grid goes beyond the widths in both
earlier tube results. Away from any
bounded number of shrinking axial intervals
it still has rows of transverse diameter
comparable to $h$. Even a change of axis
cannot fit the grid into a tube of width
$o(h)$ with finitely many shrinking balls
removed. An axis fitting it must approach
the axial direction by considering points
with $t$ bounded away from zero. Projection
perpendicular to that axis then preserves
row diameters up to a factor tending to
one. The limiting axial count on the grid
has constant density on an interval, with
weight roots $exp(-1-p t)$. A singular
axial count as in #aj is unavailable.

For (5) one can instead place the labels
within $o(1/n)$ of $X=f_(n)(t)$ at the same
axial coordinate with $sup norm(f_n)->0$
and Lipschitz constant tending to zero.
For example take $f_(n)(t)=h(t^2,t^3)$,
$0<=t<=1/2$. No condition on multiplicities
or axial gaps is required. The two results
here do not subsume the earlier ones,
which allow other large populations near
axial centers.

#pagebreak()
= A real function to select the test

Fix $beta$ and put
$
        k=floor(beta n), quad b_0=c exp(-2 C'/beta-1).
$
Choose $d=b_0^4/10^5$ and restrict the
tube list to $abs(t)>=d$. All sums on this
list will use the original weights.

Take a fixed transverse unit vector $q$.
With $s=1/t$ and $Y=X/t$ use
$
 psi(a)=log abs(t)+epsilon s^2+rho q dot Y+frac(delta,h) norm(Y)^2.
                                                               quad (8)
$
All three coefficients are positive
constants. Choose $epsilon$ sufficiently
small depending only on $d,C$, then $rho$
small depending also on $epsilon$, then
$delta$ small depending also on $rho$.
We give the required estimates below.
In particular
$
 abs(psi-log abs(t))<=1/4, quad norm(grad psi)=O(1),
                         quad norm(grad^2 psi)=O(1/h).
$
These follow by differentiation and
$norm(Y)<=C h/d$. They also hold on the
convex hull of either sign half of our
restricted list.

Give label $i$ the value
$
                     p_i=w_i exp(k psi(a_i)).
$
By (3) some $p_i>=b_0^k$ for large $n$.
In the count proof choose a group of
largest sum of values. In the graph
proof use groups in axial intervals of
length $1/n$, from a partition of the
real line. Write $P$ for the largest sum
and $a_*=(t_*,X_*)$ for a representative
of a maximizing group. For graphs take
any member of that group.

#pagebreak()
= The tilted gradients

The chosen group has diameter $O(1/n)$
in both proofs by (5) or the count
hypothesis. Thus
$
 P>=b_0^k, quad
                  P<=exp(k psi(a_*)+O(1)), quad abs(t_*)>=b_0/2
$
for large $n$, using the total weight
bound. Write $A=grad psi(a_*)$, $E=(0,q)$,
and $A_lambda=A+(lambda/N) E$. We use
$abs(lambda)<=rho/10$ real, and only zero
in the graph proof. The gradient satisfies
$
 t_* A_t &=1-2epsilon s_*^2-rho q dot Y_*
                              -2 frac(delta,h) norm(Y_*)^2, \
 t_* A_X &=rho q+2 frac(delta,h) Y_* .
$
Take $2 delta C/d<=rho/10$, $rho<1/100$
and $epsilon<d^2/100$. Then for large $n$
$
 abs(t_* A_t-1)<=1/10, quad
         norm(t_* (A_lambda)_X-rho q)<=rho/5 .
$
In particular $abs(E dot A)>=rho/2$.
The directions $D_lambda=frac(A_lambda,norm(A_lambda))$
are within angle $1/10$ of $±e_0$ and at
an angle at least $rho/2$ from the axis.

Let $v$ be any unit vector perpendicular
to $A_lambda$. Put
$
 Z=A_lambda+ii norm(A_lambda) v, quad
                       L(a)=1+ Z dot (a-a_*).
$
Then $Z dot Z=0$, $norm(Z)<=5/b_0$. Also
$
             abs(L(0))<=frac(2 epsilon,d^2)+O(rho+h),
$
since $1-A dot a_*=2 epsilon s_*^2$ and
$abs(v dot e_0)=O(rho)$. All constants
here may depend on $d,C$. We take the
coefficients small enough that
$abs(L(0))<=b_0^4/10^4$ for large $n$.

#pagebreak()
= The envelope estimate

For a restricted position write $Delta t=t-t_*$
and likewise for $X,s,Y$. The real part
$u$ of $t_* L(a)/t$ is
$
 u=1+2 epsilon s_* Delta s+
       (rho q+2 frac(delta,h) Y_*) dot Delta Y
                    +frac(lambda t_*,N t) q dot Delta X .
$
Indeed $a/t=(1,Y)$, giving the formula
by the gradient identities. The imaginary
part is
$
  t_* norm(A_lambda)
          (v dot (0,Delta Y) - (v dot a_*) Delta s).
$
We have $u>=1/2$ by the smallness choices,
decreasing $epsilon$ if needed. The
imaginary part is bounded by
$C_(1)(norm(Delta Y)+rho abs(Delta s))$ for
large $n$, with $C_1$ depending only on
$d,C$. Thus the log modulus of $t_* L/t$
is at most
$
             u-1+C_(2)(norm(Delta Y)^2+rho^2 abs(Delta s)^2).
$
Take $C_2 rho^2<=epsilon/2$ and then use
$C_2 h<=delta/2$ for large $n$. Comparing
with (8) shows
$
 log abs(L(a)) - Delta psi
 &<=-frac(epsilon,2) abs(Delta s)^2
                -frac(delta,2h) norm(Delta Y)^2
                +C_3 frac(norm(Delta X),N), \
 Delta psi &=psi(a)-psi(a_*).
$
Since $abs(Delta s)>=abs(Delta t)$ and
$Delta X=t Delta Y+Y_* Delta t$ with
$norm(Y_*)=O(h)$, the two negative terms
control a positive multiple of
$abs(Delta t)^2 + norm(Delta X)^2/h$.
Multiply by $k$ and absorb the linear
error by completing a square, using
$n/N=1/sigma$. For constants $C_4,c_4>0$,
$
 abs(L(a))^k e^(-k Delta psi)
 <= C_4 exp(-c_4 (n abs(Delta t)^2+
                       norm(Delta X)^2/sigma^2)).             quad (9)
$

#pagebreak()
= The small sum forced by moments

We can choose $0<kappa<beta/4$ small
and $B$ large, depending only on
$beta,c,C,C'$, so that failure of (4) on
a subsequence implies there
$
       sum_i frac(p_i,P) e^(-k Delta psi_i) L(a_i)^k=o(1)     quad (10)
$
uniformly in the tilted tests. Here the
sum is on the restricted list only.

In fact the left side equals the weighted
sum of powers on that list times
$e^(k psi(a_*))/P<=(e/b_0)^k$. On the full
list expand powers of $L(0)+ Z dot a_i$.
The terms with degree $j>=kappa n$ in the
positions have total modulus at most
$
                     (1+5/b_0)^k exp(-B n)
$
before this last normalization. This uses
$Z dot Z=0$ and $k<=beta n$. The remaining
terms, including degree zero, have total
modulus bounded by
$
               2^k abs(L(0))^(k/2) (5/b_0)^(kappa n)
$
since $kappa n<=k/2$. Choose $kappa$ so
that the last factor is at most $2^k$
for large $n$. Both bounds then vanish
after normalization for $B$ large.

At omitted tube positions, $abs(t)<d$
and (2) imply $abs(L(a))<=b_0/10$ for
large $n$ by our choices. This also holds
on the shrinking ball of extra positions.
The remaining extra weights have sum
at most $n exp(-L_n n)$ while $abs(L)$
stays bounded. All these terms are
negligible after normalization. This
proves (10).

#pagebreak()
= Angular averaging

Write $Pi_lambda=Pi_(D_lambda)$, and set
$
 u_1=frac(Pi_lambda e_0,norm(Pi_lambda e_0)), quad
             u_2=D_lambda times u_1, quad
                 v=u_1 cos theta+u_2 sin theta ,
$
using the real cross product. Use smooth
test functions $g$ supported in the arc
$abs(theta-pi/2)<1/4$. Put
$
       y=a-a_*, quad R=norm(y)/sigma, quad
             U_lambda=norm(Pi_lambda y), quad
             I= integral g(theta) e^(-k Delta psi) L(a)^k dif theta .
$
We give uniform estimates on the restricted
positions. Take $c_5>0$ sufficiently small
depending on $rho$. For any fixed positive
integer $l$,
$
 abs(I)<=cases(
    C_l (1+n norm(y))^(-l)
             & norm(Delta X)<c_5 norm(y),
    C_6 exp(-c_6 R^2) (1+n U_lambda)^(-1/2)
             & "otherwise".
 )                                                        quad (11)
$
Constants in (11) can depend on $g$.

To prove this write $f(theta)=Im L(a)$.
On the axial cone in the first case,
$abs(f')>=c' norm(y)$ throughout the arc,
since $abs(u_1 dot e_0)>=sin(rho/2)$ and
$u_2 dot e_0=0$. Higher derivatives are
$O(norm(y))$. Use
$
  L^(k+j)=frac(partial_theta L^(k+j+1),ii (k+j+1) f')
$
and integrate by parts $l$ times. This
costs $O((n norm(y))^(-l))$ in the resulting
amplitude by the derivative bounds. The
powers left under the integral are
controlled by (9) and boundedness of $L$.
Use (9) directly for $n norm(y)<=1$.

#pagebreak()
= The other angular directions

Outside the axial cone (9) gives
$O(exp(-c_6 R^2))$. If $n U_lambda>1$,
the function $f$ is a sinusoid with
amplitude $norm(A_lambda) U_lambda$.
Remove intervals of radius
$r=(n U_lambda)^(-1/2)$ about the two
stationary angles, losing at most
$O(r exp(-c_6 R^2))$. Integrate by parts
once elsewhere. If the distance to the
nearest stationary angle is $s$, then
$
      abs(1/f')<=frac(C,U_lambda s), quad
             abs((1/f')')<=frac(C,U_lambda s^2).
$
The endpoint and integral bounds together
cost at most
$
          frac(C,n U_lambda r) exp(-c_6 R^2).
$
This proves (11), including $y=0$ by
the direct bound.

= Graphs

First assume (5) and $lambda=0$. Index
the intervals of length $1/n$ relative to
the maximizing interval, giving it index
zero. The sum in (10) may be integrated
against any of the indicated $g$. For
interval index $j$ with $abs(j)>=2$, all
positions are in the axial cone for
large $n$ by (5). Since the sum of $p_i/P$
on each interval is at most one, these
intervals cost at most $C_l abs(j)^(-l)$
each, uniformly.

In the remaining argument we use a test
chosen independently of $n$. For any
fixed cutoff on the indices, $n Delta t$
is bounded and $n norm(Delta X)=o(1)$.
Taylor expansion gives uniformly there
$
 e^(-k Delta psi) L(a)^k
  =exp(ii beta norm(A) norm(Pi_0 e_0) n Delta t cos theta)+o(1).  quad (12)
$

#pagebreak()
= Positivity on the graph

For (12) the error after subtracting
the linear part from $Delta psi$ is
$
           O(abs(Delta t)^2+norm(Delta X)^2/h)
$
by (8). In fact the second derivatives
involving $t$ are bounded since $X=O(h)$.
Multiplication by $k$ thus gives $o(1)$,
using $h>=1/n$. The complex logarithm
of $L$ near one has remainder
$O(norm(y)^2)$. The real linear part
cancels, proving (12).

Choose $g$ so that under $s=cos theta$
on the arc its measure becomes
$
        (chi ast tilde(chi))(s) dif s, quad
                        tilde(chi)(s)=chi(-s),
$
with convolution on the line and $chi$
smooth, nonnegative of integral one
supported sufficiently near zero. This
gives a smooth test on the arc. The
integral of $exp(ii u s)$ against this
measure equals
$
                   abs(integral e^(ii u s) chi(s) dif s)^2>=0
$
for every real $u$. By choosing the
support small enough we can ensure the
value is at least $1/2$ for $abs(u)<=5/b_0$.

In the maximizing interval $abs(n Delta t)<=1$.
Thus the real part of its integral in
(10) is at least $1/2-o(1)$ by (12) and
the definition of $P$. For any fixed
finite list of other indices, their
combined real part is at least $-o(1)$
by the same formula. Take $l=3$ on page
eleven and a large fixed cutoff, making
the sum outside cost less than $1/4$.
This contradicts (10) and proves (4)
under (5).

#pagebreak()
= Group values in the count proof

Assume now the conditions on page three
and $N->infinity$. For a group $G$ write
$a_G$ for its representative. Put
$
           e^(-b_G)=sum_(i in G) p_i/P, quad b_G>=0 .
$
By the diameter hypothesis and bounded
gradient, uniformly
$
    b_G=n tau_G-k psi(a_G)+log P+o(1).                      quad (13)
$
In particular (7) applies to groups in
any single band $j<=b_G<j+1$ in a ball of
radius $sigma$ with a cylinder as in (6).
It also applies to $0<=b_G<=J$ for
arbitrary fixed $J$, with the same
parameters for all $J$ and sufficiently
large $n$ depending on $J$.

Indeed pick one representative in that
ball, if nonempty, and linearize $psi$
there. The signs of $t$ agree for all
the representatives for large $n$.
The error in $k psi$ is $O(n sigma^2/h)=O(1)$.
Consequently (13) puts all the desired
representatives in (6), with
$F=(k/n) grad psi$ at the linearization
point, a suitable offset, and room for
the fixed enlargement since $H_n->infinity$.
The slope is bounded independently of
the ball and the band.

For the estimates to follow use $y,R,U_lambda$
at the representative. Within each group
$n y$ changes by $o(1)$, so any powers of
$1+n norm(y)$ and $1+n U_lambda$ in (11)
are comparable. In Gaussian bounds one
can reduce the constant in the exponent
to transfer from members to representatives,
since $R$ changes by $o(1)$. When both
cases in (11) occur within a group it
suffices to add the two bounds.

#pagebreak()
= A projected tail estimate

Fix a ball of radius $sigma$, a band of
width one and an allowed $lambda$. By
(7), taking $D=D_lambda$ and $x=a_*$,
$
 sum_G (1+n U_lambda)^(-1/2)=O(1), \
 sum_(G:n U_lambda>T) (1+n U_lambda)^(-1/2)
              <= C T^(-1/2)+o(1)                          quad (14)
$
for $T>=1$, the sums restricted to this
ball and band. For the total number
$O(1+m_n)$ in the ball use (6) with the
cylinder centered at the ball center,
$s=1$. Thus $n U_lambda>N$ costs at most
$O((1+m_n)/sqrt(N))=o(1)$.

For $n U_lambda<=1$ the count is $O(1)$.
For a dyadic interval $r<n U_lambda<=2r$
with $1<=r<N$, capping its upper endpoint
at $N$, the contribution is at most
$
             C r^(-1/2)(1+m_n (2r/N)^alpha).
$
The constant part sums to $O(1)$ in all
and $O(T^(-1/2))$ over $2r>T$. The second
part costs at most
$
           C m_n N^(-alpha)
                  sum_(r " dyadic", 1<=r<N) r^(alpha-1/2)=o(1)
$
by the three ranges on page three.
This proves (14).

Another consequence is that on this
ball, for *any fixed* $J,T>=1$, the
number of representatives with
$
              b_G<=J, quad n U_0<=T
$
is at most $2K$ for large $n$. Indeed
$m_n (T/N)^alpha->0$ and we may use
one interval of marks for all these
groups by page thirteen.

#pagebreak()
= Restricting the angular sums

Integrate (10) against a fixed $g$ as
on page ten. The following estimates
apply to sums of absolute values *after*
integration of individual terms. Use
shells $j<=R<j+1$ for integers $j>=0$,
covered by $O((1+j)^3)$ balls of radius
$sigma$. Each band $l<=b_G<l+1$ supplies
a factor at most $e^(-l)$ per group by
the definition of $b_G$.

For the second bound in (11), (14) gives
a shell contribution at most
$
             C e^(-l)(1+j)^3 exp(-c' j^2).
$
Restricting to $n U_lambda>T$ gains the
additional factor $O(T^(-1/2))+o(1)$.
For the axial bound in (11) take exponent
eight. When $j>=1$ the shell costs at most
$
              C e^(-l)(1+j)^3 (1+m_n)(1+N j)^(-8).
$
These bounds are summable uniformly in
both indices. In the first shell use
$(1+n norm(y))^(-8)<=(1+n U_lambda)^(-1/2)$
and (14) again.

Thus we lose arbitrarily little in the
limit by restricting $b_G$ and $R$ to
large fixed bounds, then $n U_0$ to a
sufficiently large fixed bound. Indeed
$
             n abs(U_lambda-U_0)<= C R
$
by the change of direction $O(1/N)$,
so the projected tails just estimated
suffice. These estimates permit a
single extraction for all the angular
tests and all fixed allowed $lambda$.
The constants for $g$ can depend on
its derivatives.

#pagebreak()
= Extracting the points

Take a subsequence on which $A->A^0$.
Keep the same transverse vector $q$ in
our coordinates. Mark every group by
$
 r=frac(A dot y,sigma norm(A)^2), quad
 z=n Pi_0 y, quad b_G, quad
 gamma_G=e^(-b_G-k Delta psi) max(1+A dot y,0)^k,
$
using the representative as before.
The nonnegative $gamma_G$ are bounded
by (9) at $lambda=0$. We have
$
                  y=sigma r A+z/n, quad z dot A=0.          quad (15)
$
Hence bounded $r,z$ imply bounded $R$.
Conversely bounded $R,n U_0$ imply
bounded $r,z$. On compact sets of the
marks the counts are bounded by page
fourteen and the shell coverings.

Pass to a further subsequence giving a
locally finite limiting list of points
$(r,z,b,gamma)$, retaining multiplicities.
For instance order by $abs(r)+norm(z)+b_G$,
putting the maximizing group first on
ties. Use a dummy symbol at infinity if
the list ends. Extract each entry on
compact sets or tending to infinity by
a diagonal subsequence. Bounded portions
in this ordering have uniformly bounded
counts, so this gives convergence on
every bounded box avoiding limiting
points on its boundary. The point
$(0,0,0,1)$ survives from the maximizing
group.

In fact the limiting list has at most
$C (1+S)^3$ points with $abs(r)<=S$,
independently of $z,b$. First restrict
$norm(z),b$ by any common fixed bound.
Then $R<=C'(1+S)$ eventually since
$N->infinity$ in (15). Use the last
bound on page fourteen on each covering
ball, enlarging all cutoffs by one, and
then let the common bound grow.

#pagebreak()
= The limiting phases

At any converging entry, (9) and (15)
give
$
         0<=gamma<=C exp(-b-c' r^2), quad z dot A^0=0 .     quad (16)
$
Indeed $frac(Delta X,sigma)->r (A^0)_X$ with
$norm((A^0)_X)>=rho/2$. For a fixed
allowed real $lambda$, denote by $v^0$
the angular vector obtained on page ten
with gradient $A^0$. The actual $v$ tends
to $v^0$ uniformly on the arc. Since
$v dot A=-(lambda/N) v dot E$, (15)
gives exactly
$
 n (L(a)-1-A dot y)
   = lambda E dot (y/sigma)
       +ii norm(A_lambda) (v dot z-lambda r v dot E).
$
Also $1+A dot y->1$. Thus
$
 (frac(L(a),1+A dot y))^k
   ->exp(ii beta norm(A^0) v^0 dot z+lambda r c(theta)), \
 c(theta)=beta (E dot A^0-ii norm(A^0) v^0 dot E).            quad (17)
$
This holds uniformly in angle. Replacing
the representative by any member of the
group changes $k Delta psi$ and $k log L$
by $o(1)$ uniformly here, using the
logarithm near one. Consequently the
whole group's contribution in (10)
tends to $gamma$ times the exponential in (17).

For each fixed $g$ and $lambda$ take
the limit in the integrated sum (10).
Use bounded boxes in the marks with
$abs(r),norm(z),b$ cut off at arbitrarily
large values, avoiding limiting boundary
points. The omitted integrated sums are
arbitrarily small by page fifteen since
$abs(r)<=C R$ and $norm(z)=n U_0$.
This argument uses no new subsequence.

#pagebreak()
= Separating the axial displacements

By the count on page sixteen and (16),
the series
$
  sum gamma exp(ii beta norm(A^0) v^0 dot z+lambda r c(theta))
                                                               quad (18)
$
over the limiting list converges
absolutely and uniformly on the arc
for $lambda$ in any complex compact set.
Indeed its terms have a Gaussian bound
in $r$ times an exponential of at most
linear growth in $abs(r)$. For each
allowed real $lambda$ the integral against
every $g$ vanishes by page seventeen.
By continuity (18) vanishes throughout
the arc.

Now fix an angle in the arc. The series
is entire in $lambda$ by local uniform
convergence, hence zero identically.
Also $Re c(theta)!=0$ since
$abs(E dot A^0)>=rho/2$. Take
$lambda=ii u/c(theta)$ with $u$ real and
average over $-T<=u<=T$. Absolute
summability of the $gamma$ gives dominated
convergence in the sum as $T->infinity$.
We obtain
$
        sum_(r=0) gamma exp(ii beta norm(A^0) v^0 dot z)=0   quad (19)
$
for every angle in the arc.

This extra real tilt in the original
test is useful even under the bounded
counts on page two. Gaussian decay in
the variable $r$ allows a countable
collection of angular waves. The extra
parameter lets us retain just those
with $r=0$, where the list is finite and
contains the maximizing point. The tilt
is transverse so the error in (9) can
be absorbed on scale $sigma$ even if the
axial Gaussian there is much wider.

#pagebreak()
= Finite waves and consequences

Combine equal $z$ in (19) and drop all
zero coefficients. All remaining $z$ are
in the plane perpendicular to $A^0$,
and at least one positive coefficient
remains. The finite sum is entire in the
angle $theta$, so vanishing on the arc
would give an identity. Choose a real
angle $theta_0$ at which the values
$
                 partial_theta v^0 (theta_0) dot z
$
are all distinct. This avoids only
finitely many angles modulo $2 pi$ for
each pair of distinct $z$. At
$theta=theta_0+ii u$, the imaginary part
of $v^0$ equals
$sinh(u) partial_theta v^0 (theta_0)$.
Divide by the exponential for the
smallest displayed value and let
$u->infinity$. Every other term tends
to zero, contradicting positivity of
the surviving coefficient. This proves
(4) and the theorem.

Under the separation and weight hypotheses
on page two of #aj, either range of rival
axes is allowed if the chosen positive list
satisfies our theorem. Indeed failure of
(1) for the whole list implies (6) there
on a subsequence for some $eta>0$. Take
$beta=eta/2$ in (4). Estimates (7) and
(8) there with our fixed $kappa$ give
a contradiction.

For the #sl use the inverse positions and
weights proportional to $q_i/d_i$ on the
positive list, with normalization sum at
least $exp(-o(n log n))$. Then (1) supplies
its moment input for any fixed
$E=epsilon n log(n+2)$, $epsilon>0$.
The chart hypotheses are still required.
We have no conclusion here for unrestricted
concentrations in arbitrary shrinking
tubes or for general positions.