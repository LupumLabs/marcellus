#set document(title: "One precision doubling can separate the whole Maxwell count")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.85em)
#show heading: set text(fill: rgb("#18494a"))
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let res = link("maxwell-resolution.typ")[precision argument]
#let attain = link(pm+"Challenge/Height.lean")[integer attainment]
#let occ = link(pm+"Occupancy.lean")[occupancy theorem]
#let KK = math.cal("K")
#let RRd = math.cal("R")

= One doubling can separate the whole count

For $n$ distinct sites $p_i in RR^3$ and nonzero signed real charges $q_i$
put $d_i=norm(x-p_i)$, $d=min_i d_i$ and, away from the sites,
$
 K(y)=y/norm(y)^3, quad F=sum_i q_i K(x-p_i), quad
 S=sum_i abs(q_i)/d_i^3, quad f=frac(norm(F),d S).
$
Write $M(n)$ for the maximum number of isolated equilibria.
Call an input _restricted_ if the sites and charges are integral,
their entries are bounded by $2^(2^(500n^2))$ in absolute value,
the total charge is nonzero and every zero of $F$ is regular.
By #attain the maximum occurs in this class. Put
$
  tau_j=2^(-2^j), quad U_j={x:f(x)<tau_j}, quad J(n)=500n^2+4n+25.
$

*Theorem 1.* Take $n>=2$ and any integer
$
  J(n)+15 <= j <= 500(n+1)^2-21.
$
There is a restricted input with $n+1$ sites and exactly $M(n)+1$
zeros. The set $U_j$ is connected. The set $U_(j+1)$ has exactly
$M(n)+1$ components, each containing one zero.

In particular, if $D(N,j)$ is the maximum number of children
containing a zero of one component at level $j$ on restricted
$N$-site data, then
$
             M(n)+1 <= D(n+1,j) <= M(n+1).                  quad (1)
$
A polynomial or subexponential bound for this maximum, even
at the first displayed choice of $j$, gives the same kind of bound
for the unrestricted real problem. The converse follows from
the upper inequality. The #occ controls packing into one component
with four extra sites. Here one extra site also realizes the separation
at the very next level, with the height cutoff in force.

These are paper results. We also give counterexamples to the
uniform equal-share test of the #res.

#pagebreak()
= Prescribing a succession of splits

*Theorem 2.* Start with any restricted $n$-site input, $n>=2$,
with $m>=1$ zeros. Let $k>=1$, $N=n+k$ and choose integers
$
 J(n)+15<= j_k < j_(k-1) < dots < j_1
      <=500N^2-20-ceil(log_2 (k+1)).                         quad (2)
$
There are restricted $N$-site data with exactly $m+k$ zeros,
comprising a group of $m$ and single points $x_1,...,x_k$.
For $J(n)+5<=j<=j_1$, put $i=max{l:j<=j_l}$. The components
of $U_j$ are as follows.

+ One component contains the group and $x_1,...,x_i$.
+ Each of $x_(i+1),...,x_k$ has its own component.

For $j>j_1$ there is one component per zero. At earlier levels
$j<J(n)+5$ all zeros are together, with no assertion about
other components. Collinear inputs can stay collinear when
the line is a coordinate axis. Taking $k=1$ proves Theorem 1 since
$M(n)>0$. Equal positive charges on a line give a zero in each gap
by the intermediate value theorem, with nonzero axial derivative
and both transverse derivatives equal to minus half of it.

== How equal shares fail

Call a component occupied if it contains a zero. Let $b_j (x)$ count
occupied children of the component through a zero $x$ and let
$B(x)=sum_(j=0)^(J(N)-1) log b_j (x)$. The same lower bounds hold
if one counts all retained children as in the #res.

For $N>=3$ start with two unit charges one unit apart on an axis. They have one
regular zero. Taking $k=N-2$ gives exactly $N-1$ regular zeros, with
$
 B(x_l)=(k-l+1) log 2, quad B("original continuation")=k log 2 .
$
Thus even the mean cost is at least $(k/2) log 2$. This example has
only binary splits, with arbitrary intervening delays allowed by (2).
Starting with a maximizer instead gives a cost
$(k-1) log 2 + log(M(n)+1)$ at every one of its continuations.
The issue persists when empty branches are discarded.

#pagebreak()
= A gap away from all the original roots

We first strengthen the #res. Suppose the original entries are
integers of absolute value at most $H=2^h$, with integer $h>=n+1$.
Assume nonzero total charge and global regularity. Set
$
  a=n+3, quad W=512a h 5^a, quad B=2^(4n+24) h,
  quad t=2^(-10 W).
$
We have $B>100W$. Fix a site $p$ and let
$
 KK={x:norm(x-p)<=H^10, d(x)>=H^(-10)}.
$
It is path connected, a closed ball with disjoint open balls removed.
Every zero is in its interior. In fact for $d<=2H^(-10)$ the nearest
pole gives $norm(F)>=1/(2d^2)$ by separation of the sites. For
$r=norm(x-p)>=H^10/2$ the total charge gives
$norm(F)>=1/(2r^2)$, since
$
 norm(F-(sum_i q_i) K(x-p))<=64 n H^2/r^3
$
by the derivative bound $norm(D K(y))<=2/norm(y)^3$. Outside
$KK$ we have $f>=1/(32n H)$. On $KK$, the field, its first two
derivatives and $d S$ are bounded by $H^60$, using
$norm(D^2 K(y))<=24/norm(y)^4$.

At each root $z$ the #res gives $S(z)>=2^(-W)$ and
$sigma_min (D F(z))>=2^(-5W-2)$. On its ball of radius $4t$
the derivative varies from its central value by less than one
hundredth of that lower bound. These balls lie in $KK$. Integration
along segments gives injectivity there, so the closed radius-$t$
balls are pairwise disjoint. On their boundaries $norm(F)>=2^(-16W)$.

*Gap.* On $KK$ outside the open radius-$t$ balls,
$
                     norm(F)>=2^(-B/2).                    quad (3)
$
In particular no component, even one missing all roots, survives
there at the final precision. We prove (3) without any regularity
assumption on the set of minima.

#pagebreak()
= A penalty for the physical sheet

On the compact set in (3), let $mu$ be the positive minimum of
$norm(F)^2$. If the minimum occurs on the boundary, the estimates
above suffice. Otherwise use $a$ variables $z=(x,u)$, restricting $x$
to that compact set and $u_i$ to $[H^(-20),H^20]$. Define polynomials
$
  P=sum_(l=1)^3 (sum_i q_i u_i^3 (x_l-p_(i l)))^2, quad
  Q=sum_i (u_i^2 norm(x-p_i)^2-1)^2.
$
Here squares of vector norms in polynomials mean sums of squares.
In the indicated ranges $Q=0$ selects exactly the physical lift,
with all $u_i$ interior. For $s>0$ minimize
$
                Q+s P+s^2 sum_(l=1)^a z_l^9 .
$
The last term divided by $s$ tends uniformly to zero on the compact
domain. Comparison with a lift realizing $mu$ gives $Q -> 0$ and
$limsup P<=mu$ at the minimizers. Every limit point is a lift of a
minimizer with $P=mu$. Thus for all sufficiently small $s$ the
minimizers are interior and satisfy
$
         9s^2 z_l^8=-partial_l (Q+s P), quad 1<=l<=a.        quad (4)
$

Use size equal to the sum of absolute coefficients. Both $P$ and
the right sides of (4) have size at most $2^(16h)$. Indeed the
sizes of $P,Q$ are at most $3(n H(1+H))^2$ and
$n(1+3(1+H)^2)^2$ respectively, and differentiation costs at most
eight. Their degrees in $z$ are at most eight before differentiation.

List all $8^a$ monomials with individual exponents below eight
in a vector $v$. As in the #res, use (4) to reduce $P v$. Each
replacement lowers total degree. In $b=7a+8$ rounds, multiplying by
$9s^2$ also on terms already reduced, we obtain
$
                    (9s^2)^b P v=A(s)v .
$
In any row of the integer polynomial matrix $A$ the sum of sizes
is at most $2^((b+1)16h)$.

#pagebreak()
= Terminal components and stability

The determinant of $(9s^2)^b T I-A(s)$ is nonzero by its leading
term in $T$. Its size is at most $2^E$ with
$
 E=8^a (3a+1+(b+1)16h)<=160 a h 8^a < B .
$
It vanishes at $T=P$ at every interior minimizer since $v$ includes
one. Divide out the highest common power of $s$ and specialize
$s=0$. Passing to the limit gives a nonzero integer polynomial of
size at most $2^E$ vanishing at $mu$. The reversed polynomial
bounds $1/mu$ by that size, proving (3).

== Two consequences of the gap

For $0<tau<=2^(-B)$, the set ${f<tau}$ has exactly one component
per root, each star-shaped about its root. Indeed it lies in the
radius-$t$ balls. On a ray at distance $u$ from the center,
$F/u$ and the radial derivative of $F$ both differ from the
central linearization on the unit direction by less than one
hundredth of its norm. Thus
$
       u (log norm(F))' > 1/2, quad
       u abs((log(d S))')<=4u/d < 1/4
$
almost everywhere on the punctured segment. For the second
bound use the distance derivatives, allowing changes of nearest
site. The functions are locally absolutely continuous there.
Consequently $f$ increases strictly along these rays. This applies
at $J(n)$ with $h=2^(500n^2)$.

Also, on $KK$, an additive perturbation of $F$ with value and
first derivative of norm at most $2^(-B)$ leaves precisely one
regular root in each ball of radius $t$ and no others. For the
perturbed field $G$, the map $y mapsto y-D F(z)^(-1) G(y)$ on the
ball about $z$ has Lipschitz constant below $1/10$ and moves its
center by less than $t/10$. This gives existence, uniqueness and
regularity. The same radial argument for the numerator applies
out to distance $2t$ from this new root by the derivative bound
on the original radius-$4t$ ball.

#pagebreak()
= Splitting one charge at several scales

Now put $h=2^(500n^2)$ and use (2). By a common sign change
take the strength at $p$ to be $q>0$. Write
$
 L_i=2^(j_i) " for " 1<=i<=k, quad L_(k+1)=0, quad U=L_1, \
 A_i=q 2^(3(U-L_(i+1))/2) " for " 0<=i<=k, quad
 delta_i=2^(-64 i U).
$
Thus $A_0=q$, $L_k>=2^16 B$, $A_k<=2^(2 U)$ and successive
ratios $alpha_i=A_(i-1)/A_i<=2^(-3L_i/4)$ are tiny.
For a coordinate unit vector $e$ replace the charge at $p$ by
$
  A_k " at " p, quad A_(i-1)-A_i " at " p+delta_i e
                                   quad (1<=i<=k).          quad (5)
$
These sites are distinct. The net charge is unchanged. All charges
are integral. At the end multiply all site coordinates by
$2^(64k U)$. Since $64k U+h+1<=2^(500N^2)$ by (2), this gives the
required height. Common spatial dilation preserves $f$ at the
corresponding points, as well as regularity and connectivity.

Write $G,d_*,S_*,f_*$ for the new quantities before dilation.
With $y=x-p$, $r=norm(y)$ and $c_i=A_i-A_(i-1)$,
$
        G-F=sum_(i=1)^k c_i (K(y)-K(y-delta_i e)).
$
For $r>=2delta_1$ the norm of this difference plus $r$ times
the derivative norm is at most $512 A_k delta_1/r^3$.
In $KK$ this is more than enough for the stability estimate,
also after division by $r$ for the derivative. The old $m$ roots
therefore continue. The estimates at infinity and near the other
original poles still exclude roots, as does the nearest-pole
estimate for $2^(-8U)<=r<=H^(-10)$. Only a neighborhood of $p$
remains to be examined.

#pagebreak()
= The field on the successive annuli

For $1<=i<=k$ let
$
 Z_i={x:2^(-8U) delta_i<=r<=2^(-8U) delta_(i-1)}, quad
 s_i=delta_i/alpha_i.
$
Here $delta_0=1$. In $Z_i$ write
$
 G=A_i (K(y)-(1-alpha_i) K(y-delta_i e))+E_i, \
 r^2 (norm(E_i)+r norm(D E_i)) <= 2^(-8U).                quad (6)
$
Indeed the original charges other than $q$ and the new negative
charges with index below $i$ contribute at most
$64(n H+A_(i-1))(r/delta_(i-1))^2$ to the scaled error. For the
remaining differences with index above $i$, the bound is
$512 A_k delta_(i+1)/r$, using zero for an absent tail.
Inside $r<2^(-8U) delta_k$ the central pole dominates directly,
by the first of these estimates with $i=k+1$.

Fix $i$ and abbreviate $alpha=alpha_i$, $v=y/r$, $beta=delta_i/r$.
We show that outside the ball
$
        T_i={x:norm(y-2s_i e)<2^(-20) s_i} subset Z_i
$
we have, throughout $Z_i$ away from the sites,
$
  d_*^2 norm(G)>=2^(-50) A_i min(1,max(alpha,beta)).        quad (7)
$
When $norm(v-beta e)<1/4$ the negative pole dominates, with
$d_*=r norm(v-beta e)$, giving (7). Otherwise $d_*>=r/4$.
For $w=v-beta e$ put $u=norm(K(v)-(1-alpha)K(w))$.
If $u<1/4$, then
$
  abs(1-(1-alpha)/norm(w)^2)<=u, quad
  norm(v-w/norm(w))<=2u.
$
These imply $beta<=5(u+alpha)$ by the triangle inequality.
Thus for $beta>=16alpha$, (7) follows from (6) in both cases
$u<1/4$ and $u>=1/4$.

#pagebreak()
= Only one small ball per annulus

For $beta<16alpha$ Taylor expansion in (6) gives, with $z=beta/alpha$,
$
 frac(r^2 G,A_(i-1))=v+z(e-3(v dot e)v)+R, quad
            norm(R)<=2^16 alpha+2^(-8U).
$
If (7) fails, the norm of the two displayed main terms together
is below $2^(-40)$, since $d_*>=r/4$ and $z<=16$.
The component along $v$ gives $abs(1-2z(v dot e))<2^(-40)$.
The orthogonal component gives $z norm(e-(v dot e)v)<2^(-40)$.
Hence $z>1/3$, $norm(v-e)<2^(-36)$ and $abs(1/z-2)<2^(-35)$.
This puts the point inside $T_i$.

In $T_i$ use $w=y/s_i$. Then
$
 frac(s_i^2 G(p+s_i w),A_(i-1))
       = K(w)+D K(w)e + R_i (w), quad
          norm(R_i)_(C^1)<=2^14 (alpha+2^(-8U)).
$
Indeed the leading pair now gives
$(K(w)-K(w-alpha e))/alpha+K(w-alpha e)$.
Taylor's formula applies also to its derivative, using
$norm(D^3 K)<=204$ outside the unit ball by differentiation.
The main field vanishes at $2e$ with derivative $1/8$ along $e$
and $-1/16$ transversely. Its second derivative has norm at
most $228$ there and throughout the ball. The derivative of the
scaled field therefore differs from that central matrix by less
than $1/1000$.

As in the stability argument there is exactly one root $x_i$,
regular and within $2^(-22) s_i$ of the center. On every segment
from it in $T_i$, $f_*$ increases strictly. Indeed the logarithmic
radial derivative of the numerator times the distance from $x_i$
is above $1/2$, and the denominator contributes at most
$4 dot 2^(-19)$ in absolute value since $d_*>=s_i$.
This proves the complete root count.

#pagebreak()
= Choosing the threshold

Write
$
   a_i=A_(i-1)/A_k=2^(-3L_i/2) quad (1<=i<=k+1).
$
Since the sum of absolute charges is below $3 A_k$, we have
$
         f_* >= frac(d_*^2 norm(G),3 A_k).                 quad (8)
$
For $r>=2^(-8U)$ outside the old radius-$t$ balls the estimates
on $KK$, at infinity and at the poles give
$
                          f_* >= 2^(-B) a_1 .
$
Indeed on $KK$ we have $d_*>=H^(-10)/2$ and
$norm(G)>=2^(-B/2)/2$, and off it the pole and infinity estimates
give $d_*^2 norm(G)>=1/32$ in this range.
On $Z_l$ outside $T_l$, (7) and (8) give
$
 f_*>=2^(-52) min(a_(l+1),max(a_l,a_(l+1) delta_l/r)).    quad (9)
$
Inside the innermost annulus boundary we have $f_*>=1/6$.

If $j>j_1$, then $tau_j<=2^(-U/2) a_1$. The only parts of
$U_j$ are inside the old balls or the $T_l$. They are star-shaped
by the radial estimates, using $d_*>=H^(-10)/2$ on the old balls.

Now let $J(n)+5<=j<=j_1$, $i=max{l:j<=j_l}$ and $tau=tau_j$.
Then
$
   frac(a_i,tau)<=2^(-L_i/2), quad
   frac(tau,a_(i+1))<=2^(-32 B).
$
The second inequality uses $2^j>=2 L_(i+1)$ for $i<k$.
In all $Z_l$ with $l>i$, only the star-shaped pieces inside $T_l$
remain. The transition in $Z_i$ occurs at radius
$
             b=delta_i a_(i+1)/tau=s_i a_i/tau .
$
Thus $H^(-100) b$ is much larger than $delta_i$, and $H^100 b$
much smaller than $s_i$. By (9) there are no points of $U_j$ in
$Z_i$ at or below $H^(-100) b$.

#pagebreak()
= Passage through the transition

In the collar $H^(-100)b<=r<=H^100 b$ we show that $f_*$
decreases strictly on each ray away from $p$. Put $RRd=r partial_r$,
holding the direction $v$ fixed. In this collar
$
  beta<=H^100 tau/a_(i+1), quad
  alpha_i/beta<=H^100 a_i/tau, quad r/delta_(i-1)<=2^(-8U).
$
For the last bound use $s_i<=2^(2U) delta_i$. The first two
quantities are below $2^(-16 B)$. By (6),
$
   frac(r^3 G,A_i delta_i) = D K(v)e + R, quad
      norm(R)+norm(RRd R)<1/100 .                            quad (10)
$
The main pair
on the left contributes
$
     integral_0^1 D K(v-u beta e)e dif u + (alpha_i/beta) K(v-beta e).
$
The bounds on the first two derivatives of $K$ and $RRd beta=-beta$
give error and logarithmic derivative together at most
$2^12 (beta+alpha_i/beta)$. The remaining error and derivative
cost at most $4 dot 2^(-8U)/(A_i beta)$ by (6), with
$A_i beta>=A_(i-1)$.

The nearest site is among $p$ and the sites at radii $delta_l$
for $l>=i$. Each corresponding distance divided by $r$ differs
from one by at most $beta$, also with logarithmic derivative
bounded in absolute value by $2beta$. Hence
$abs(RRd log(d_* /r))<=2beta$ almost everywhere.
For $r^3 S_*$ the same inner terms have relative derivative
at most $6beta$. All outer terms combined, including their
derivatives, are at most
$128(n H+A_(i-1))(r/delta_(i-1))^3$, while $r^3 S_*>=A_k$.
Since $norm(D K(v)e)>=1$, (10) now yields
$
                     RRd log f_* < -1/2
$
almost everywhere. This proves the strict decrease, including
through changes of nearest site.

#pagebreak()
= Joining the exterior

For $r>=H^100 b$ remove the following open balls, called holes
in this argument.

+ About each original site other than $p$ remove radius $H^(-10)$.
+ About $p+delta_l e$ for $l<i$ remove radius $H^(-10) delta_l$.

Their closures are pairwise disjoint and lie beyond the collar.
We claim the whole remaining exterior belongs to $U_j$.
For $r>=H^(-10)$, outside the holes, we have $d_*>=H^(-21)r$
and $r^2 norm(G)<=H^81$ by the estimates on $KK$ and at infinity.
Thus $S_*>=A_k/r^3$ gives $f_*<=H^102 a_i<tau$.

For $H^100 b<=r<=H^(-10)$ outside the holes, $d_*>=H^(-11)r$.
Indeed earlier sites of radius below $r/2$ are at least $r/2$ away.
Larger ones have holes of radius at least $H^(-10)r/2$. The original
other poles are far and the sites of index at least $i$ are inside
$r/2$. We have
$
 r^2 norm(G)<=H^24 A_(i-1) + 64 A_i delta_i/r .
$
To see this, use the original field and the differences in (5).
The earlier differences have total weight below $A_(i-1)$.
For the rest use the first derivative bound along segments and
$sum_(l>=i) c_l delta_l <= A_i delta_i + A_k delta_(i+1)
<=2 A_i delta_i$, omitting an absent tail. Consequently
$
 f_* <= H^35 a_i + 64 H^11 tau b/r < tau .
$
This exterior is path connected. At intermediate radii in the
transition collar every point below threshold joins it by moving
radially outward. The old continuations and all $x_l$ for $l<=i$
belong to the exterior, by their locations in the original balls
and the $T_l$. It remains to exclude detached components inside
the holes.

#pagebreak()
= Moving out of the holes

Write $P$ for the center of a hole, $Q$ for the absolute charge
there and put $R=1$ at an original pole or $R=delta_l$ at a new
one. On a ray $x=P+u v$ with $0<u<=H^(-10) R$, write
$
     G=plus.minus Q v/u^2+E, quad S_*=Q/u^3+T, quad d_*=u.
$
Here $T>0$, $abs(T')<=8 T/R$ and
$
        norm(E)+R norm(E')<=2^12 n H Q/R^2.                quad (11)
$
At an original pole the combined new charges can be replaced
by the original one plus the bounded difference on page six.
At a new pole with index $l<i$, terms with earlier indices have
total magnitude of strengths below $A_(l-1)$ and are distant.
The central charge and all later indices combine to $A_l$ at $p$
plus differences costing at most $2^12 A_k delta_(l+1)/R^3$
in (11) before summing the other terms. This is negligible since
$delta_(l+1)/R=2^(-64U)$ and $A_l<=2 Q$. The bound for $T'$
uses only that the other poles are at distance at least $R/2$.

It follows directly that
$
 f_*=frac(g,1+u^3 T/Q), quad g=norm(plus.minus v+u^2 E/Q), \
              abs(g-1)+u abs(g')<1/100.
$
Where $f_*<=tau$ we have $u^3 T/Q>1$. Hence $u(log f_*)' < -1$
there. Any point in the hole below threshold stays below on moving
radially to its boundary. This completes the proof of Theorem 2.

== What remains possible

The construction places a large count at one split and makes
many other splits charge the same continuing group. It gives no
exponential lower bound on the count. A proof by sharing mass
could still distinguish the small branches by geometry. Even with
such a rule, (1) requires a bound on the number of simultaneous
occupied children, or a separate argument transferring the count
to inputs on which that number is controlled.
