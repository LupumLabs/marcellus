#set document(title: "A linear count on a short cubic arc with one change of sign")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let sgn = math.op("sgn")
#let dist = math.op("dist")
#let ext = link("maxwell-cubic-exterior.typ")[the exterior theorem]
#let pos = link("maxwell-positive-cubic.typ")[the positive case]
#let matched = link("maxwell-matched-cubic.typ")[a local matching condition]

= A linear count with one change of sign

Put $p(t)=(t,t^2,t^3)$. At distinct real parameters take $m>=1$
core charges and $s>=0$ further charges. We count all distinct
zeros off the sites of the Coulomb field
$
           F(x)=sum_i q_i (x-p(t_i))/norm(x-p(t_i))^3 .
$
All strengths are nonzero and real.

*Theorem.* Fix $K>=1$ and an integer $J>=1$. There exist large
$H=H(K)$, $C=C(K,J)$ and small $delta_0=delta_(0)(K,J)>0$ with
the following property. Let $abs(tau)<=K$, $0<delta<=delta_0$.
On the core require
$
 0<abs(t_i-tau)<=delta, quad q_i (t_i-tau)>0 ,
$
allowing a common sign reversal. Every parameter interval of
length $delta^2$ contains at most $J$ core labels. Then the number
of zeros is at most
$
                       C m + s + 1 ,
$
provided the further charges satisfy the weakness condition on
page two. In particular this holds with the core alone, without
any restriction on its strength ratios. The core can also have
one sign throughout by placing $tau$ outside its parameter range.

The occupancy condition acts at the scale of the deviation of the
arc from its tangent. A spacing of at least $delta^2$ suffices
for $J=2$, even with closed intervals, and $m$ can be of order
$1/delta$. For $J=1$ the spacing must exceed $delta^2$. For
$J>=2$ no positive lower bound on pair spacing is required.

#pagebreak()
= Arbitrary signs away from the arc

Translate $p(tau)$ to the origin, and use the common sign reversal
if needed so $q_i (t_i-tau)>0$ on the core. Set
$
  P_i=p(t_i)-p(tau), quad
  D=norm(sum_("core") q_i P_i), quad
  L=delta^(-1) sum_("core") abs(q_i) abs(t_i-tau).
$
We will see that $D asymp_K delta L>0$.

*Weakness condition.* Each further label, called weak, must have
$abs(t_i-tau)>=4 H delta$. For these labels put
$
   r_i=norm(P_i), quad
   rho_i=min(delta^2 r_i, frac(1,4) min_(j!=i " weak") norm(P_i-P_j)),
$
ignoring the inner minimum if empty. Require
$
      sum_("weak") abs(q_i) r_i (r_i/rho_i)^3 <= delta D . quad (1)
$
The left side is zero when $s=0$. The weak labels may have
arbitrary signs and positions subject to these requirements.
Each ball $B(P_i,rho_i)$ at a weak site contains *exactly one*
zero, which is regular. There is at most one further zero with
$norm(x)>=H delta$. The interior bound counts even singular zeros.

*Polynomial scales.* Let $n=m+s$, $A>=1$, $delta>=n^(-A)$.
If $abs(t_i-tau)<=n^A$ at weak labels and their parameters are
mutually separated by $n^(-A)$, then $r_i<=C_K n^(3A)$ and
$r_i/rho_i<=C_K n^(4A)$. Thus $abs(q_i)<=n^(-20(A+1)) L$ at
each weak label suffices for (1) for large $n$. One may use the
total absolute core strength instead, for example by increasing
the exponent by $A+1$ when every core parameter stays at least
$n^(-A)/2$ from $tau$.

#pagebreak()
= Geometry and plan

Write $e=frac(p'(tau),norm(p'(tau)))$. For a parameter $tau+t$ decompose
$
       P(t)=p(tau+t)-p(tau)=a(t)e+b(t), quad b(t) perp e .
$
On $abs(t)<=delta$ we have
$
      a'(t) asymp_K 1, quad norm(b'(t))<=C_K delta .
$
We use $a$ also as the local parameter and write $b=b(a)$.
Write $a_i,b_i$ for these coordinates on the core. Since
$q_i a_i>0$,
$
 D asymp_K sum_("core") q_i a_i asymp_K delta L, quad
 norm(sum_("core") q_i P_i /D -e)<=C_K delta .
$
We also have, for *all* real $t!=0$,
$
  frac(norm(b(t)),norm(P(t))) >= c_K min(1,abs(t)). quad (2)
$
Indeed $P(t)$ is a uniformly invertible linear image of
$(t,t^2,t^3)$. The tangent line is the image of the first axis.

First we treat the exterior by a monopole and a dipole, using
(2) to separate a possible dipole-scale root from every weak
site. This gives a linear exterior count in the present one-change setting.
It requires no occupancy hypothesis.

Inside the ball, a root lies in a narrow cone about the tangent
line. At distances large compared with its width, we assign it
injectively to an axial zero. At smaller distances the signed
field reduces locally to positive axial atoms and an affine
field. A compactness argument related to #pos bounds each scale.
A separate balance argument removes dependence on the number
of scales, including at arbitrarily close groups of core sites.
The sign condition is independent of #matched.

#pagebreak()
= Approximating the exterior

Write $F_c$ for the core field, $r=norm(x)$, $v=x/r$ and
$Q_c=sum_("core") q_i$. For $r>=H delta/2$ with $H$ large we have
$
   frac(r^3,D) F_(c)(x)
      = (Q_c /D)x + 3(v dot e)v-e+E(x),
$
$
   norm(E(x))+r norm(D E(x)) <= C_K (delta+delta/r). quad (3)
$
Here $D E$ denotes the derivative, distinguished from the scalar $D$ by its argument. Indeed expand the vector
$(v-u)/norm(v-u)^3$ to first order at $u=0$ with $u=P_i/r$.
The quadratic remainder and its first derivatives in $v$ are
$O(norm(u)^2)$ on the unit sphere, and its radial derivative
times $r$ has the same bound. Use
$sum_("core") abs(q_i) norm(P_i)^2 <= C_K delta D$ and the
direction estimate on page three.

The angular error can be made smaller. Projecting to $v^perp$
annihilates the radial terms *exactly*. Up to its minus sign the
remaining vector is the projection of
$
       U(x)= frac(1,D) sum_("core") q_i P_i
                         (r/norm(x-P_i))^3 .
$
All factors in parentheses are bounded above and below. Since
$q_i a_i>0$, we have
$
       U(x) dot e >= c_K, quad
       norm(U(x)-(U(x) dot e)e)<=C_K delta . quad (4)
$
The angular error therefore has order $delta$ even when $r$ is
a fixed multiple of $delta$.

#pagebreak()
= Removing the weak poles temporarily

Replace $(x-P_i)/norm(x-P_i)^3$ at each weak label by a smooth
vector $k_i$ which agrees outside $B(P_i,rho_i)$ and has bounds
$norm(k_i)<=C rho_i^(-2)$, $norm(D k_i)<=C rho_i^(-3)$.
One can simply cut it off to zero on the ball of half the radius.

For all $x!=0$ the difference $R_(i)(x)=r^3 k_(i)(x)-x$ satisfies
$
  norm(R_(i)(x))+r norm(D R_(i)(x)) <= C r_i (r_i/rho_i)^3 .
$
For $r<=2r_i$ use the cutoff bounds. For $r>=2r_i$ expand as
on page four, retaining only the constant term. By (1) the sum
of these errors times $q_i/D$ is bounded by $C delta$ in the
same norm. Thus (3) holds for the smoothed field with $Q_c$
replaced by the total strength $Q$. It also holds with any weak
label omitted, using the corresponding total.

For large $H$ and small $delta$ there is at most one smoothed
root with $r>=H delta$. Indeed $norm(3(v dot e)v-e)>=1$.
If $Q=0$ this excludes a root. Otherwise put
$y=abs(Q) x/D$ and $sigma=sgn Q$. The comparison field
$
            sigma y + 3(v dot e)v-e, quad v=y/norm(y),
$
has the sole zero $-2sigma e$, with derivative eigenvalues
$sigma,-sigma/2,-sigma/2$. All possible zeros lie in a fixed
small ball about it by (3) and compactness in $1/2<=norm(y)<=4$.
On that ball the derivative is close to the fixed invertible
matrix, hence the field is injective. If there is a candidate
root, the ball may be taken small enough that it stays in
$r>=H delta/2$, where we have the derivative estimate.

#pagebreak()
= One root at each weak pole

Inside the closed ball of radius $rho_i$ at a weak site let $G$
denote the field with just that label omitted. The other weak
poles agree with their cutoffs there. Set $V=r^3 G/D$ and
$alpha=(Q-q_i)/D$. Uniformly in that ball,
$
 norm(V) >= c_K delta (1+abs(alpha)r), quad
 r norm(D V)<= C_K (1+abs(alpha)r). quad (5)
$
Indeed (3) proves both when $abs(alpha)r$ is large and always
proves the derivative estimate. For the remaining lower
bound, (2) gives the sine of the angle with the tangent at least
$c_K min(1,abs(t_i-tau))-O(delta^2)$. Use this in (4), then
subtract the $O(delta)$ error from the other weak labels on page
five. Taking $H$ sufficiently large in terms of $K$ gives (5).

In particular
$
   norm(G)>= c_K delta D/r_i^3, quad
   norm(D G) <= C_K norm(G)/(delta r_i).
$
A zero in the ball is exactly a fixed point of
$
      x |-> P_i - sgn(q_i) sqrt(abs(q_i)) G(x)/norm(G(x))^(3/2).
$
Its displacement from $P_i$ is bounded by
$C_K sqrt(rho_i^3/r_i)<=C_K delta rho_i$, by (1).
The derivative norm is at most
$C_K sqrt(rho_i^3/r_i)/(delta r_i)<=C_K delta^2$.
Thus the map contracts the closed ball into its interior and its
fixed point is off the site. The root is regular because the
radial map $y |-> y/norm(y)^3$ is a local diffeomorphism there,
and the fixed point equation has invertible derivative after
subtracting the identity. This proves the exterior conclusions.

#pagebreak()
= A signed budget at an interior root

Take $norm(x)<=H delta$ with $F(x)=0$. All sums on pages
seven to eleven are over the core. Write $x=T e+V$, $V perp e$.
Put
$
 d_i=norm(x-P_i), quad R=min_i d_i, quad
 nu_i=q_i/d_i^3, quad S=sum_i nu_i, quad
 A=sum_i abs(nu_i) abs(a_i).
$
In particular $A=sum_i nu_i a_i >= c_(K,H) L/delta^2$.
Let $W$ be the genuine weak field. By (1),
$sum_("weak") abs(q_i)<=C_K delta^7 L$ since
$rho_i/r_i<=delta^2$ and $r_i>=4H delta$.
Consequently
$
  norm(W)+delta norm(D W)<=C_(K,H) delta^7 A
$
in $norm(y)<=2H delta$, allowing adjustment of the constant.
The same bounds hold holomorphically in a complex neighborhood
of comparable radius about $x$, by the convergent local powers
of the squared distances. All constants below may depend on
$K,H$.

The equations give $S T=A-W dot e$ and
$S V=sum_i nu_i b_i-W+(W dot e)e$. Hence
$
 S T>0, quad norm(V)<=C delta abs(T), quad R<=C abs(T),
$
$
 beta_i=nu_i/S, quad sum_i beta_i=1, quad
 sum_i abs(beta_i) abs(a_i/T)=1+O(delta^7). quad (6)
$
For the bound on $R$, some $abs(a_i)<=2abs(T)$ by the last
identity and $sum abs(beta_i)>=1$. In particular the signed
normalization is always defined. There is no bound asserted for
$sum abs(beta_i)$.

#pagebreak()
= Controlling the cancellation

Call the labels with $abs(a_i)<abs(T)/2$ central, and all others
outer. The outer sum of $abs(beta_i)$ is bounded by three by (6),
so the *signed* central sum is bounded by four. For any function
$g$ on the central parameter interval we can therefore use
$
 norm(sum_("central") beta_i g(a_i))
 <= 4 norm(g(0)) + 2 abs(T) sup norm(g'). quad (7)
$
The parameter interval here is the intersection with the actual
range of the coordinate $a(t)$ for $abs(t)<=delta$.

For $y(a)=x-a e-b(a)$, set
$
  u(a)=y(a)/norm(y(a)), quad z(a)=R/norm(y(a)).
$
On the central interval $norm(y(a))>=abs(T)/2$, and
$
 norm(u(a)-sgn(T)e)<=C delta, quad
 abs(T) norm(u'(a))<=C delta, quad
 abs(T) abs(z'(a))<=C R/abs(T).
$
For the middle estimate differentiate the normalized vector,
projecting $-e-b'(a)$ perpendicular to $u(a)$.

Consider the holomorphic rescaling
$
           G_(x)(w) = frac(F(x+R w)-F(x),R S) .
$
It is bounded by an absolute constant depending on $K,H$ on a
fixed small complex ball around zero. Indeed, the contribution
from each core label before multiplication by $beta_i$ is
$
  B(u,z,w)= frac(1,z)
    ( frac(u+z w,((u+z w) dot (u+z w))^(3/2))-u )
$
at $u=u(a_i)$, $z=z(a_i)$. Use the power near one. At $z=0$
the expression extends to $(I-3u u^top)w$. It and its first
derivatives in real unit $u$ and bounded $z$ are uniformly
bounded for sufficiently small $w$. Use (7) on the central
sum, the absolute bound on the outer sum, and page seven on
$W$. Cauchy estimates also bound all fixed derivatives on
smaller balls.

#pagebreak()
= Projection beyond the curvature scale

Fix a large constant $B_0$ to be chosen. We first count roots with
$
                  R > B_0 delta abs(T) . quad (8)
$
Write $epsilon=delta (1+abs(T)/R)$. This is as small as desired
by taking $B_0$ large and then $delta$ small.

For all labels,
$
 norm(V-b_i)<=C delta (abs(T)+abs(a_i))<=C epsilon d_i,
$
so $abs(T-a_i)>=d_i/2$ and $u(a_i)$ is within $C epsilon$ of
one of $plus.minus e$. Consequently
$
            D G_(x)(0)= I-3 e e^top + O(epsilon).
$
Here the derivative is at zero in $w$. Use the formula on page
eight and the absolute outer bound. On the central terms apply
(7) to the difference from the constant matrix, using the
angular derivative estimate there. The weak derivative divided
by $S$ is $O(delta^7)$. By the uniform second derivative bound,
the root is the unique zero in $B(x,c R)$ for some fixed small
$c>0$. Indeed the scaled derivative is uniformly close there to
the displayed invertible matrix.

To find an axial zero put
$
              f(y)=sum_i q_i (y-a_i)/abs(y-a_i)^3 .
$
We claim
$
  abs(f(T))<= C epsilon^2 R abs(S),
  quad abs(f'(T)+2S)<= C epsilon^2 abs(S), quad (9)
$
$
      sup_(abs(y-T)<=R/8) abs(f''(y))<=C abs(S)/R .
$
We verify the errors before assigning the roots. Replacing
the signed central sum by absolute values in these estimates
would require a strength comparison.

#pagebreak()
= The projection errors

Write $h(a)=norm(V-b(a))^2/(T-a)^2$ and
$k(a)=(1+h(a))^(3/2)-1$ away from $T$. The difference of $f(T)$
from the axial component of the core field is
$
             S sum_i beta_i (T-a_i)k(a_i) .
$
For outer labels $abs(k(a_i))<=C epsilon^2$ and
$
   abs((T-a_i)k(a_i))
     <= C delta^2 (abs(T)+abs(a_i))^2 / abs(T-a_i) .
$
Since $abs(T-a_i)>=R/2$,
$(abs(T)+abs(a_i))/abs(T-a_i)<=1+4abs(T)/R$.
Now (6) bounds the outer error after division by $abs(S)$ by
$C delta^2 (1+abs(T)/R) abs(T)<= C epsilon^2 R$.
Centrally $abs(k)+abs(T k')<=C delta^2$, using
$norm(b')<=C delta$. So (7) gives the same bound.
Finally $norm(W(x))/abs(S)<=C delta^7 abs(T)<= C epsilon^2 R$,
proving the first part of (9).

Since $f'(T)=-2S sum_i beta_i (1+k(a_i))$, the second part
follows from the same bounds. For the last estimate use
$
     f'(y)=-2S sum_i beta_i frac(d_i^3,abs(y-a_i)^3).
$
The $y$ derivative of the ratio is $O(1/R)$ at every label.
On the central interval the same derivative and its $a$ derivative
are $O(1/abs(T))$ and $O(1/T^2)$, respectively, for
$abs(y-T)<=c_0 R$ with $c_0>0$ sufficiently small, since
$R<=C abs(T)$. One may use $1/8$ here. Indeed the argument
after (6) gives $R<4abs(T)$ for small $delta$, and one may
choose the witnessing label with $abs(a_i)<3abs(T)/2$, giving
$R<3abs(T)$. Thus the interval stays at least $abs(T)/8$
from central parameters. Apply (7) once more.

#pagebreak()
= An injective assignment

For small enough $epsilon$, (9) gives a zero $y$ of $f$ with
$
                  abs(y-T)<=C epsilon^2 R .
$
Indeed the derivative has constant sign and magnitude at least
$abs(S)$ throughout a fixed small interval of radius $c_1 R$
at $T$. Use the intermediate value theorem there. This zero is
off the projected sites. The original root satisfies
$
                   norm(x-y e)<=C epsilon R
$
by (6). If two original roots have the same $y$, write $R_*$
for the larger of their two nearest distances. They are within
$2C epsilon_* R_*$ of each other, with $epsilon_*$ the larger
error parameter. This contradicts uniqueness in $B(x,c R_*)$
at the root with larger distance. We fix $B_0$ large and $delta$
small so that all these inequalities hold.

There are $O(m)$ possible axial zeros. At every such zero
$
 y sum_i q_i / abs(y-a_i)^3 = sum_i q_i a_i / abs(y-a_i)^3 > 0 .
$
In particular $y!=0$ and $f'(y)$ is nonzero with sign opposite
to $y$. In each interval cut out by the sites and zero, two
zeros would require opposite crossing directions somewhere,
which is impossible. This proves the linear bound under (8).

== The range still to count

Henceforth
$
            R<=B_0 delta abs(T)<=B_0 H delta^2 . quad (10)
$
We first bound the number at each position and scale. We then
show that only boundedly many substantially different scales
can occur at the same nearest label. Constants may now depend
on $B_0,J$ as well.

#pagebreak()
= Limits at the nearest distance

Take any sequence of interior roots satisfying (10) with
$delta ->0$. Rotate the axes to keep $e$ fixed. We examine the
rescaled fields $G_x$ of page eight near $w=0$. In the translated
coordinates
$
    Z=w dot e, quad U=w-Z e + U_0, quad U_0=(V-b(T))/R ,
$
use the limiting $U_0$ after taking a subsequence. More precisely
extend the graph $b$ to $abs(a)<=2H delta$ by the same curve.
At any nearest label $i$,
$
        norm(V-b(T))<=R+C delta abs(a_i-T)<=(1+C delta)R,
$
so $U_0$ has a limit of length at most one. The root has coordinates
$(Z,U)=(0,U_0)$ in the limit.

Call a label local along a subsequence if $d_i/R$ stays bounded.
In every fixed bounded range of these ratios the number of labels
is uniformly bounded by (10) and the occupancy assumption, since
the parameter interval has length $O(R)$. Order by distance
and take a diagonal subsequence. Every fixed rank then has a
limiting ratio in $[1,infinity]$, treating absent labels as infinite.
At each finite rank with finite limit we may arrange
$
  (a_i-T)/R -> s_j, quad
  d_i/R -> D_j=sqrt(s_j^2+norm(U_0)^2)>=1, quad beta_i -> alpha_j>=0.
$
Indeed $a_i/T -> 1$, so the sign agrees with $S$ and (6) bounds
the weight. Also $(b_i-b(T))/R ->0$. Summing over any finite
part gives $sum alpha_j<=1$ in the limit. We may combine
coincident atoms and omit zero weights. The remaining support
is locally finite. It need not be finite.

#pagebreak()
= An affine field and axial atoms

Write
$
  m_0=1-sum_j alpha_j, quad Q_j=alpha_j D_j^3,
  quad X=norm(U), quad c=norm(U_0),
$
$
  d_j^*=sqrt((Z-s_j)^2+X^2).
$
Then $G_x$ converges locally at the root, with all derivatives, to
the field with transverse part $A U-U_0$ and axial part $B$,
where
$
 A=m_0+sum_j Q_j/(d_j^*)^3, quad
 B=-2m_0 Z+sum_j Q_j ( (Z-s_j)/(d_j^*)^3 + s_j/D_j^3 ). quad (11)
$
Here the symbols $d_j^*$ refer only to the limiting coordinates.

For the proof let $B_(e)(w)=(I-3 e e^top)w$. Subtract $B_e$
from each normalized contribution on page eight. By (6) we
can restore it once at the end. The central sum of differences
is $O(delta+R/abs(T))$ by (7) and the bounds on $u',z'$.
On the outer labels with $d_i/R>=L_0$, a nearest site and
$norm(b')<=C delta$ give
$
     norm(V-b_i)/d_i <= C(delta+1/L_0).
$
Thus each difference is $O(delta+1/L_0)$ uniformly on a small
complex ball, by the formula on page eight. The absolute outer
weight is bounded. Letting $L_0 -> infinity$ leaves just the
local terms, taken relative to their value at $(0,U_0)$.
The weak derivative contributes $o(1)$ by page seven.
This gives (11), including $A=1$ at $(Z,X)=(0,c)$. Normal convergence
and Cauchy's estimates justify the derivatives. The same
difference formula gives locally analytic sums near every
finite point off the limiting sites, since $sum alpha_j<=1$.

#pagebreak()
= When the affine term disappears

If $c=0$, the limiting zero is on the axis and its derivative is
$I-3 e e^top$. We now show
$
          c>0, quad m_0=0 quad ==> quad
          "there are at most " J " atoms." quad (12)
$
If $R/delta^2 ->0$, any fixed number of local labels lies in a
single interval of parameter length $delta^2$ for large indices.
Thus it suffices to treat a subsequence with $R>=c_1 delta^2$
for some fixed $c_1>0$.

Take a finite initial set $I$ of local labels before merging them.
Using the transverse equation on page seven,
$
 V-b(T) = sum_(i in I) beta_i (b_i-b(T)) + sum_(i in.not I) beta_i b_i
   - b(T) (1-sum_(i in I) beta_i) - W_perp/S .
$
The first term is $O_I (delta R)$, and the last term has size at
most $C delta^7 abs(T)=o(R)$. The middle terms have total norm
bounded by
$
 C delta abs(T)
   (sum_(i in.not I) abs(beta_i) abs(a_i/T)
          + abs(1-sum_(i in I) beta_i)).
$
By (6) the expression in parentheses tends to twice the remaining
mass $1-sum_(j in I) alpha_j$. When $m_0=0$ this tends to zero as
$I$ exhausts the local labels. Since $delta abs(T)/R$ is bounded,
$c=0$ follows. This proves (12).

This step prevents a countably infinite array of axial atoms with
no residual affine term and a nonzero transverse bias. The bound
on the number of labels in fixed windows alone would allow such
an infinite array in the limit.

#pagebreak()
= Isolating the limiting root

Suppose $c>0$. Then $A>0$ and near a zero $U$ must point along
$U_0$. We are reduced to two equations in $X>0,Z$,
$
                   X A-c=0, quad B=0 .
$
They form the gradient of
$
  Phi = m_(0)(X^2/2-Z^2)-c X
      +sum_j Q_j (-1/d_j^*+1/D_j+s_j Z/D_j^3).
$
The sum converges locally with derivatives by subtracting at the
root and using $sum alpha_j<=1$. Its planar Laplacian including
the affine contribution is $-A<0$.

*Critical points at one fixed value of $Phi$ are compact in the
open half-plane.* If $m_0=0$, (12) gives only finitely many atoms
and $X A$ tends to zero at infinity. If $m_0>0$, then $X<=c/m_0$
at a critical point. Uniformly for that bounded $X$ we have
$
                    Phi <= -m_0 Z^2 + o(Z^2) quad (abs(Z) -> infinity).
$
For $abs(s_j)<=2 abs(Z)$ drop the negative term $-Q_j/d_j^*$.
The remaining upper bound per atom is $C alpha_j Z^2$ for
$abs(Z)>=1$, and for each fixed atom it is $o(Z^2)$.
Use dominated convergence on the resulting upper bounds.
For $abs(s_j)>2abs(Z)$ expand on the segment from $(c,0)$.
The Hessian norm of $-Q_j/d_j^*$ is at most $C alpha_j$
there. The constant and axial linear terms cancel and the
transverse linear coefficient is $c alpha_j$, so the tail is
$o(Z^2)$ by summability. Finally no bounded sequence of critical
points approaches $X=0$. Off the atoms $X A$ tends to zero
there, and near an atom its own field dominates.

#pagebreak()
= From isolation to a count in one band

The planar Hessian has rank at least one wherever the equations
hold, since its trace is $-A$. By the analytic implicit function
theorem the critical locus is locally either an isolated point
or a smooth arc without endpoints. Each arc has constant value.
A nonisolated component would be a compact one-dimensional
manifold by the preceding compactness argument. A resulting
simple closed curve bounds a domain in $X>0$ with zero outward
flux and strictly negative integral of the divergence, impossible.

Thus the three-dimensional limiting zero is isolated. Its
derivative has rank at least two, since the angular direction
contributes the additional eigenvalue $A$. This also holds when
$c=0$ by page fourteen.

*Local counting principle.* Along the convergent subsequence
there is a ball about $w=0$ with a uniform finite bound on the
number of real zeros there. Indeed solve two equations for two
coordinates by the implicit function theorem in fixed small
boxes, using convergence with derivatives. In detail one may
multiply by the inverse limiting minor and use the contraction
mapping theorem uniformly in the third coordinate. The resulting
graphs converge with every fixed number of derivatives by
implicit differentiation. On the limiting graph the third
equation is analytic with a finite order $k$ at the root by
isolation. Its $k$th derivative stays nonzero on a smaller interval
for the sequence. Repeated Rolle gives a bound of $k$.

*One band.* For every core label $i$ and every $r>0$ there is
a uniform bound on the number of roots satisfying (10), having $i$ as a
nearest label, with $r<=R<=2r$. Otherwise take a sequence with
$delta ->0$ and counts tending to infinity. In the bounded
coordinates $(x-P_i)/r$ choose a cluster of unboundedly many
roots of diameter tending to zero, by partitioning into cubes
with side tending to zero sufficiently slowly. Center the rescaling
at a root of this cluster. The local principle gives a contradiction
after taking the subsequence above.

#pagebreak()
= Intervals without a comparable site

We must still rule out arbitrarily many well separated bands at
one nearest label $i$. Take a sequence of roots as in (10) with
$delta ->0$. Suppose the core splits into two sets $I$ and $I^c$,
possibly varying along the sequence, with $i in I$ and
$
      max_(j in I) frac(norm(P_j-P_i),R) ->0, quad
      min_(j in I^c) frac(norm(P_j-P_i),R) -> infinity .
$
Use an infinite minimum for an empty complement. Let $G$ be
the field of the weak charges and the core complement. Set
$
 q=sum_(j in I) q_j, quad b=G(P_i), quad
 l=sum_(j in I^c) q_j/norm(P_i-P_j)^3, quad y=x-P_i .
$
All charges in $I$ have the sign of $S$ for large indices,
because $a_j/T ->1$ uniformly. Thus $q!=0$. Their contribution
at $x$ is $q y/R^3 + o(abs(q)/R^2)$ and their scalar sum of
$nu_j$ is $q/R^3+o(abs(q)/R^3)$, with $abs(q)/R^3=O(abs(S))$
by (6).

We claim the following two estimates, the second uniformly on
the segment from $P_i$ to $x$.
$
 sum_(j in I^c) nu_j = l + o(abs(S)), quad
 D G = l (I_3-3 e e^top)+o(abs(S)). quad (13)
$
Here $I_3$ denotes the identity matrix. In particular a near
cancellation of the signed background will not invalidate the
normalization of the error.

#pagebreak()
= Background and three balances

For each outer label in the complement the distance along the
segment is $(1+o(1))d_j$ and the direction is within $o(1)$ of
one of $plus.minus e$. This is uniform by the graph slope bound
and $R/d_j ->0$. Sum using the absolute outer bound.

Every central label is in the complement. To evaluate at
$x'=x+h$ on the segment, multiply $nu_j$ by
$
          g(a_j)=frac(norm(y(a_j))^3,norm(y(a_j)+h)^3)
$
with $y(a)$ as on page eight. On the central interval
$
        abs(g-1)+abs(T g')<= C R/abs(T)=o(1).
$
This follows by differentiating the ratio, or by the mean
value theorem after dividing vectors by $abs(T)$. The denominators
stay bounded away from zero in that scaling. As
$norm(h)<=R=O(delta abs(T))$, the unit direction there is
$sgn(T)e+O(delta)$ and its $a$ derivative is $O(delta/abs(T))$.
Apply (7) to $g-1$ and to the difference between $g$ times
the directional derivative matrix and $I_3-3 e e^top$.
The weak derivative is $o(abs(S))$ by page seven. This proves (13).

Consequently $abs(S)<=2(abs(l)+abs(q)/R^3)$ for large indices,
and the field equation becomes
$
       b+l(I_3-3 e e^top)y+q y/R^3
                    = o(abs(l)R+abs(q)/R^2).
$
Since the singular values of $I_3-3 e e^top$ lie in $[1,2]$,
at least two of
$
                  norm(b), quad abs(l) R, quad abs(q)/R^2 quad (14)
$
are nonzero and within a fixed factor of the largest term.
For example a factor of ten suffices.

#pagebreak()
= Finishing the linear count

If the number of roots under (10) at a single nearest label
were unbounded for arbitrarily small $delta$, take a sequence
with that count tending to infinity. The one-band estimate
allows us to choose $6J+10$ such roots with increasingly ordered
distances whose successive ratios tend to infinity. Indeed the
number of occupied dyadic bands tends to infinity. One can
choose a fixed number with successive band indices increasingly
far apart.

Discard the largest chosen distance. All others are $o(delta^2)$
by (10). The labels within Euclidean distance $delta^2/2$ of
$P_i$ number at most $J$ since the first coordinate is the
original parameter up to translation. After taking a subsequence
these labels can be listed in order of distance from $P_i$, with
fixed list length. Assume that every ratio between a listed
distance and a selected radius has a limit in $[0,infinity]$.

Discard any selected radius comparable to a nonzero listed
distance. This costs at most $J-1$ radii. For each remaining
radius the labels at distance $o(R)$ form a prefix $I$ of the
list. All other distances are much larger than $R$, including
those outside the list. There are at most $J$ prefixes containing
$i$. At least four of our radii therefore have the same prefix.
For these four the coefficients $b,l,q$ on page seventeen are
the same within each array. But each of the three possible
pairs in (14) can be comparable at only one of four mutually
separated scales, since the powers $0,1,-2$ differ. This is a
contradiction.

Summing the uniform bound over nearest labels and adding the
injection on page eleven proves the interior estimate. The
argument by sequences yields constants valid for every
sufficiently small $delta$, with no implicit dependence on $m$
or $s$. Adding the exterior count proves the theorem.

#pagebreak()
= Why the occupancy question remains

The local argument uses occupancy in two different places.
It gives a locally finite limiting axial support, and it bounds
the number of prefixes in the scale argument. The latter cost
might be reorganized by using a tree of clusters. For the former,
arbitrary positive limiting measures really can exhibit a critical
curve in the presence of a transverse bias.

For a concrete local model take the measure $abs(t) dif t$ on
the whole axis. Its transverse force on the ray $X>0,Z=0$ is
$
      integral_RR frac(X abs(t),(X^2+t^2)^(3/2)) dif t = 2 .
$
The axial force vanishes by symmetry with symmetric cutoffs.
Equivalently subtract the field at $(1,0)$ before integration,
as in (11). The difference is absolutely integrable at infinity
and vanishes on the entire ray along the chosen transverse
direction. In the normalization of (11) take half the density,
$c=1$ and $m_0=0$.
The weight $abs(t)/(2(1+t^2)^(3/2))$ has total mass one.
Truncation followed by symmetric atomic approximation gives
convergence locally with all derivatives off the axis.

This example concerns the limiting axial equations. It does not
assert that a prescribed twisted cubic array realizes the model,
or that any finite array has many isolated roots. A proof without
occupancy would have to restrict or analyze these kinds of limits,
or use different estimates.

*Scope.* The exterior estimate in this note relies on a single
interface and the directional bound (4). The argument in
#ext reaches arbitrary fixed cancellation orders outside an arc.
Neither conclusion covers unrestricted signed arrays on the
integer twisted cubic. All arguments in this note are on paper.
