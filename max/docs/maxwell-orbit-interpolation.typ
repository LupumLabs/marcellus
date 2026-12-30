#set document(title: "Orbit interpolation for reflected Coulomb arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pa = link("maxwell-pivot-area.typ")[largest minor estimate]
#let ii = math.upright("i")
#let diag = math.op("diag")

= Removing the common involution

Consider the signed Coulomb problem for sites
$(T,T^2,0)$ with $T=plus.minus a_l$, $0<a_1<...<a_m<=1$.
Write
$
   n=2m, quad u_l=a_l^2, quad A_l=a_l b_l, \
   q_(l,plus.minus)=plus.minus b_l+sigma D_l,
          quad max_l abs(D_l)=1, quad 0<sigma<=1.
$
At small amplitude a contact in the complexified
equations can exhibit a pairing of all $m$ levels
$u_l$. The estimate in #pl allows a common
pairing, or several pairings generating groups of
bounded size on the levels. This note removes that
restriction completely.

The difficulty concerns variation of the input.
Each matching asks us to vary the strength scales
together on its pairs, whereas the area argument
requires columns involving only a bounded number
of radicals. We make the parameter coefficients
depend on position. Near each contact the variation
has the required symmetry to the precision needed
there. At ordinary positions the interpolation is
controlled by sampling a trigonometric polynomial
along an orbit of the generated group.

We retain the geometric margins and the other
coefficient tests. In particular this is a paper
bound for a range of small pair sums. It does
not give a general count for signed charges on
the parabola.

#pagebreak()
= Statement

Use pages two and three of #pl with $A,B>=1$
fixed and at most a fixed $k$ omitted levels.
Thus gaps of the signed nodes are at least
$n^(-A)$ and $n^(-A)<=abs(q_(l,plus.minus))<=1$.
For each quartet of distinct nodes with sum at
most $n^(-B)$ in modulus require two complete
levels or the angular gap and mesh hypothesis of
that paper, with parameter $delta$. As there take
$delta=1$ if only complete levels occur.

Use the charts $i,j,w,(s_l)$ and series
$H_0,J$ and constant $J_0$ on page two there.
In particular $w^3=-A_j/A_i$, $c=w^2$ and
$s_l^2=(u_l-u_i)(u_l-u_j)$ on the exterior.

*Theorem.* Take $sigma<=exp(-n^(C_0))$. For each
chart at two nonomitted levels require at least
one of the following.
$
 max(abs(J_0),abs([U] J),abs([U^2] J)) &>=exp(-n^A), \
                  max(abs(D_i),abs(D_j)) &<=exp(-n^(C_0)), \
              max_(0<=p<=n) abs([U^p] H_0)&<exp(-n^(C_1)).
$
For suitable large mesh constant $C$ and large
$C_1,C_0$ depending only on $A,B,k$, and $n$
sufficiently large, the physical equilibria off
the site plane are complex isolated on the positive
lifts and the count with local multiplicities is
$
                       n^(O_(A,B,k)(1/delta)).               quad (1)
$
Indeed use the first test of #pl when possible.
For the second displayed alternative use its second
test if the moment maximum is large enough. In
all remaining cases use its third test, now with
no compatibility requirement between charts.

#pagebreak()
= What changes in the proof

Use monic coordinates $X,Y,D$ and write
$
 R(v)=v^2+(1-2Y)v+D, quad Q(T)=R(T^2)-2 X T, \
 r_T^2=Q(T)!=0, quad S=max(1,abs(X),abs(Y),abs(D)), \
 d=min_T abs(Q(T))/S, quad u=abs(X)/S .
$
With variable strengths $q'_T$ the equations are
$
             sum_T frac(q'_T,r_T^3)(1,T,T^2)=0 .              quad (2)
$
The usual positions have $D=X^2+Y^2+Z^2$, with a
regular change and at most two heights off the plane.

Use $P$ for polynomial bounds with powers allowed
to increase, fixed in terms of $A,B,k$ unless
specified. Since $delta>=1/n$, a fixed number of
factors $n^(O(1/delta))$ costs at most
$exp(O(n log n))$.

Call a chart in which the third test of #pl is
used a matching chart. In *every* chart we already
have the lower estimate (5) of that paper at the
original input. This uses no compatibility of
matchings. In the matching charts the scalar
equation is divided by $sigma theta$ with $theta$
from page fourteen there. It is the upper estimate
at varying parameters on page twenty-seven that
uses the common matching.

We will retain both scalar estimates, and the
pointwise sign sum bound on a suitable test.
The new test will count physical lifts with small
$u$. Those with larger $u$ will use just the old
outer test, in a separate variation of the inputs.

#pagebreak()
= A finite permutation group

Put $epsilon=exp(-n^(C_1))$. In this paper “small
error” means bounded by $exp(P) epsilon$, with the
power in $P$ fixed before $C_1,C_0$. This can
absorb in particular products of $O(n)$ fixed
polynomial costs, by increasing $P$. Take $C_1$
sufficiently large after the estimates involving
these errors, and $C_0$ as in #pl thereafter.

Each matching chart gives a permutation exchanging
the two levels at each pair. By pages twelve
and thirteen of #pl this reverses the cyclic
order, and on the real projective line there is
a fractional linear involution taking each level
to its partner with small error. In particular
$c>0$. In the coordinate
$y=(v-u_j)/(v-u_i)$ the involution is $y mapsto c/y$.
Its representing matrix, normalized to determinant
$-1$, and its inverse have norm at most $P$.

Let $Gamma$ be the group of permutations generated
by the matchings. We may assume at least one
matching occurs. The order preserving permutations
form a cyclic group of order $N<=m$ consisting of
shifts of the sorted list. The remaining permutations
are its products with one given reflection.
Thus $abs(Gamma)=2N$. Every orbit of the cyclic
subgroup has $N$ distinct levels.

If $N$ is bounded by a sufficiently large absolute
constant, page twenty-eight of #pl applies since
the orbit sizes for the whole group are at most
$2N$. We therefore assume $N$ larger than this
constant.

#pagebreak()
= Simultaneous normalization

For each $g in Gamma$ take a word of length at
most $2m$ representing $g$, using the identity
matrix for the identity. Let $M_g$ be its product
of normalized matrices. Its projective map takes
every $u_l$ to $u_(g(l))$ with small error.
Indeed at the input levels each generating map
has denominator bounded below by $1/P$ since
the determinant has modulus one and the target
is bounded. Its derivative is bounded by $P$ in
a fixed inverse polynomial neighborhood. Induct
through the word at cost at most $exp(O(n log n))$.

Every $M_g$ and its inverse actually have norm
at most $P$, and
$
                   M_g M_h=plus.minus M_(g h)
                             +"small error".                  quad (3)
$
To see both assertions use any three levels as
inputs. For a triple $a,b,c$ of bounded separated
numbers, the map
$
                   v mapsto frac((v-a)(b-c),(v-c)(b-a))
$
takes it to $0,1,infinity$. The entries and
inverse entries of this matrix are polynomially
bounded, with the same true on a small fixed
inverse polynomial neighborhood. The same holds
after normalization to determinant of modulus
one, also for derivatives in the three inputs.
Composing two such maps, one inverted, gives the
unique matrix up to sign carrying one triple to
the other with that normalization. The output
triples in (3) differ by small errors. This proves
the claims and applies also to any original
generating map representing the given permutation.

#pagebreak()
= Angular coordinates

Average $M_g^top M_g$ over $Gamma$ to get a positive
matrix $G$. Its eigenvalues and their reciprocals
are bounded by $P$. By (3) for each $h$,
$
                 M_h^top G M_h=G+"small error".
$
Up to a positive scalar the associated quadratic
form at $(v,1)$ is
$
                  W(v)=(v-a)^2+b^2, quad b>0,
$
with $abs(a),b,1/b<=P$. Use the projective coordinate
$
          v=a+b tan phi, quad
          zeta(v)=e^(2 ii phi)=frac(b+ii (v-a),b-ii (v-a)).
$
In this coordinate the maps are within small
errors of rotations or reflections of the unit
circle, uniformly on the real projective line.
Indeed conjugate by the linear map taking
$(v,1)$ to $(b,v-a)$. Its norm and inverse norm
cost at most $P$. The conjugated matrices have
Gram matrix within small error of the identity.
Orthonormalizing their columns gives the claim
also for the doubled angles.

Write $zeta_l=zeta(u_l)$. Their separations are at
least $1/P$, by the coordinate formula. A generator
of the cyclic subgroup takes these points to their
permuted values within small errors by one rotation.
Its $N$th power fixes them to that precision, so
we can round to an exact $N$th root of unity at
cost of a small error. The order is $N$ since
the orbit has $N$ separated points. Consequently
each cyclic orbit is a regular $N$-gon up to
small errors.

#pagebreak()
= The center and the reflection phases

Fix one cyclic orbit $I$ of levels and write
$omega=e^(2 pi ii/N)$. The reflections act on
the $zeta_l$, up to small errors, by
$
         zeta mapsto eta/zeta, quad
         eta in cal(A)={eta_0 omega^j:0<=j<N}
$
for a unit scalar $eta_0$. Indeed choose one
reflection and compose with rotations. We label
each reflection by its resulting phase $eta$.

We will use the bounds
$
                    b<=C'/N, quad
                    -C'/N^2<=a<=1+C'/N^2                     quad (4)
$
for an absolute constant $C'$. In fact the chosen
orbit has angles $phi$ modulo $pi$ within $O(1/N)$
of the vertical direction on either side of it,
by page six. The two tangents have opposite signs
and moduli at least a constant times $N$.
All levels lie in $[0,1]$, so their difference
gives the first estimate. An orbit point with
$abs(phi)<=O(1/N)$ then gives the second.

For each matching chart with phase $eta$ the
active levels $i,j$ have
$
      zeta_i zeta_j=eta+"small error", quad
      W(u_j)/W(u_i)=c+"small error".                          quad (5)
$
For the latter equality use the generating matrix
of page four in the invariance of the quadratic
form on page six, justified by page five.
The ratio of the quadratic values at the two
affine points equals the absolute derivative of
the fractional linear map, up to a small error.
Indeed both involve division by the square of
the denominator. At $u_i$ the derivative of
the involution has modulus $c$ by its formula.


#pagebreak()
= Two Laurent polynomials

Write $z=zeta(v)$ and $tau=a+ii b$. Then
$
         v=frac(overline(tau) z+tau,z+1),
        quad W(v)=frac(4 b^2 z,(z+1)^2).
$
The two Laurent polynomials
$
   frac(R(v),W(v)) &= P_+ z+P_0+P_- z^(-1), \
   frac(R(v)^2-4v X^2,W(v)^2)
                   &=V(z)=sum_(j=-2)^2 V_j z^j               quad (6)
$
have coefficients bounded by $P S$ and $P S^2$,
respectively. We use $P$ without a subscript for
changing polynomial bounds as before. In particular
$
 P_+=frac(R(overline(tau)),4b^2), quad
 P_-=frac(R(tau),4b^2), \
 V_2=P_+^2-frac(overline(tau) X^2,4 b^4), quad
 V_(-2)=P_-^2-frac(tau X^2,4 b^4).
$
The second polynomial uses the actual squared
distances. Its values
$
             V(zeta_l)=frac(Q(a_l) Q(-a_l),W(u_l)^2)
$
never vanish on (2). The absence of terms linear
in $X$ in $V$ will be important at the contacts.

A matching line at $X=0$ satisfies
$R(u_j)=c R(u_i)$. In the ideal angular model
this says $P_-=eta P_+$, by subtracting the first
formula of (6) at $u_i,u_j$ and using (5).
A small error in the ideal line can still be much
larger than the profile scale $theta$. We therefore
build interpolation factors using actual lines.

#pagebreak()
= Corrected linear factors

For each phase $eta$ used by a matching select
one chart inducing it, with active pair $i,j$.
Form the affine function of the monic coefficients
$
       T_eta=frac(R(u_j)-c R(u_i),
                       W(u_j)(zeta_j^(-1)-zeta_i^(-1))).
$
By (5) and (6),
$
           T_eta=P_- -eta P_+ + "small error"                 quad (7)
$
in coefficient norm. The inverse of the constant
denominator costs only $P$.

This particular choice has the required accuracy
at *all* charts of this matching. Indeed the same
pair of levels is a matched pair in each such chart.
The ratio $c=abs(A_j/A_i)^(2/3)$ is fixed by the
two strengths. In the notation of pages eight
and fourteen of #pl, (7) there gives at $Z_*=0$
$
         abs(R(u_j)-c R(u_i))<=P theta
$
on the fixed small chart disk. This also holds
if the representative was taken in reverse order,
by dividing by the fixed ratio. At general $Z_*$
it follows that
$
                 abs(T_eta)<=P (theta+abs(Z_*)) .             quad (8)
$
A single phase applies to every chart with the
same permutation of levels. Distinct reflections
have phases separated by at least $1/P$.

For every unused phase and any missing negative
phase set $T_eta=P_- -eta P_+$ exactly. In this
convention the negative phase of $eta$ means $-eta$.

#pagebreak()
= Grouping at one squared phase

Let $cal(B)={eta^2:eta in cal(A)}$, with
$M=abs(cal(B))=frac(N,gcd(N,2))$. It consists of the
$M$ roots of a fixed unit number. For
$chi=eta^2$ set
$
 B_chi=V_(-2)-chi V_2+T_eta T_(-eta)
                            -(P_-^2-chi P_+^2).
$
Thus
$
 B_chi &=V_(-2)-chi V_2+"small error",                       quad (9) \
 abs(B_chi)&<=P(theta+abs(Z_*)+abs(X)^2)                      quad (10)
$
where (9) is in coefficient norm and (10) is in a
matching chart over this squared phase. Indeed (10)
follows from (8), boundedness of the other factor
on the chart disk and the $X^2$ terms of (6).
This estimate uses the chart's own $theta$.

For each $chi$ group the levels into the orbits
of the one or two reflections with squared phase
$chi$, denoting the group of $l$ by $p_(chi)(l)$.
These orbits have size at most four. If there are
two such reflections, their product is the rotation
by a half-turn, of order two, since the phases
differ by a factor of $-1$. The two reflections
therefore commute. We may use these groups even
when some phases are unused.

Squaring the phase costs at most a factor two in
group size. In the weight below, the denominator
factors $V(zeta_l)$ are nonzero on the entire
radical graph by (6). For interpolation we divide
by $V_2$ only in the region (11).

#pagebreak()
= Interpolating the parameter choices

Use the variable $z_0=V_(-2)/V_2$ where $V_2!=0$.
For a sufficiently large fixed $L$ consider the
open region $Omega$ given by
$
    abs(V_2)>n^(-L/delta) S^2, quad abs(z_0)^N<n^(L/delta).
                                                                    quad (11)
$
There set
$
 H_chi=frac(1,M chi^(M-1))
           product_(psi in cal(B),psi!=chi) frac(B_psi,V_2),
         quad h_chi=frac(H_chi,sum_psi H_psi).
$
Replacing every $B_psi$ by $V_(-2)-psi V_2$ gives
ordinary Lagrange polynomials at $z_0$, with sum
one. Indeed the derivative of the monic polynomial
of the nodes at $chi$ is $M chi^(M-1)$.
By (9) and (11) the change in each polynomial is
a small error on $Omega$ and its boundary. To see
this divide the coefficient error times $O(S^2)$
by the lower bound on $abs(V_2)$ and expand the
product difference. Even $O(n)$ factors of size
$n^(O(1/delta))$ cost only $exp(P)$. The unmodified
polynomials are bounded by $n^(L/delta)$ by the
geometric sum formula. Thus
$
           sum_chi h_chi=1, quad abs(h_chi)<=2n^(L/delta).
$
In particular the denominator is nonzero here.
We choose $L$ before $C_1,C_0$.

We will also use a local bound. If $abs(V_2)>=1/P$
and $abs(z_0)<=1+1/n$, a product as in $H_chi$
with one factor deleted is at most $P$ on bounded
position sets. Indeed for the unmodified product
this follows by dividing the geometric sum by a
linear factor at another unit root, at most a
polynomial cost on the coefficients. Use (9) again.

#pagebreak()
= A new input family

For $T=plus.minus a_l$ set
$
 q'_T=q_T sum_(chi in cal(B)) h_chi
            (1+z_(chi,p_(chi)(l))) +sigma b_* y_T .            quad (12)
$
Here $z_(chi,p)$ and $y_T$ are independent input
variables. The positive number $b_*<=1$ may be
arbitrarily small and is common to all columns.
We will choose it at most the smallest $theta$ of
the matching charts.

Use complex disks of radius $n^(-L'/delta)$ about
zero in these variables, with $L'$ sufficiently
large after $L$, allowing twice the radius for
slack. Thus on $Omega$ equation (12) stays within
any required fixed inverse power of the original
strengths. The relative change of each pair scale
and the additive changes to the normalized even
components can be made this small too. This will
ensure the usual geometry and agreement estimates.
At zero parameters the family is exactly the
original one.

All parameter columns, taking $1+z_(chi,p)$ in
the homogeneous linear equations, use at most
eight radicals each. They have rational degrees
$O(n)$ in the position and radicals by clearing
the common powers of $V_2$ in the quotient for
$h_chi$. The number of columns is $O(n^2)$.
Rank three follows from the individual changes.
The polynomial degree in position will cost only a
polynomial in the area argument, as explained at
the end.

The dependence on position in (12) requires care.
In any derivative giving the equations of (2) we
must hold strengths fixed *before* substituting
(12). We return to this issue on the small disks.


#pagebreak()
= Sampling on the orbit

We now control
$
                B=abs(frac(V_2^N,product_(l in I) V(zeta_l))).
$
The symbol $B$ in these estimates is unrelated to
the fixed geometric exponent. For
$d>=n^(-F_3/delta)/2$ and any fixed $F_3$ chosen
before $C_1$, we claim
$
       B<=P max(1,d^(-8))
            min(1,abs(frac(V_2,V_(-2)))^N),                         quad (13)
$
with the minimum interpreted as one if $V_(-2)=0$.
In particular $B$ has at most a fixed polynomial
cost when $d$ is above a fixed inverse power.

Let $p(z)=z^2 V(z)$, a nonzero polynomial of degree
at most four. If $a_*$ is its leading coefficient
and $beta$ ranges over its roots with multiplicity,
put
$
              M_*=abs(a_*) product_beta max(1,abs(beta)).
$
This is at least $max(abs(V_2),abs(V_(-2)))$
and at most $P S^2$. Indeed its logarithm is the
circle mean of $log abs(p)$ by the elementary
mean for a linear factor, and use (6).
For each root and each sampled point
$
     frac(abs(zeta_l-beta),max(1,abs(beta)))
                                      >=min(1,d^2)/P .
$
This follows since $abs(V(zeta_l))>=d^2 S^2/P$,
all other normalized factors are at most two, and
$M_*<=P S^2$. In particular we can replace the
$N$ points by the ideal regular polygon at cost
at most a factor two in the product, using the
small errors of page six. The lower bound for
$d$ here permits this for our choice of $C_1$.

#pagebreak()
= A product estimate

For an individual normalized factor at the ideal
regular polygon we may rotate the argument and
invert roots of modulus larger than one across the
unit circle. Thus its product has the form
$
                  abs(1-r^N e^(ii N phi))
$
with $0<=r<=1$, $abs(phi)<=pi/N$ measuring from
the nearest sample. This is at least a constant
times $abs(1-r e^(ii phi))$. Indeed if $r^N<=1/2$
the claim is immediate. Otherwise use
$
     (1-r^N)^2+2 r^N (1-cos(N phi))
$
for the square, with $1-cos(N phi)$ bounded below
by a constant times $N^2 phi^2$. The product is
also at most two. Thus the product of the sampled
$abs(V(zeta_l))$ is at least
$
               M_*^N min(1,d^8)/P
$
by the four possible roots. This proves (13).
We also have an upper bound $32 M_*^N$.

We will need a lower bound for $B$ at positive
physical solutions with $u<=eta_*$, where
$eta_*=n^(-G)$ for a sufficiently large fixed $G$.
Here the original strengths are used. We have
$d>=1/P$ since the site gaps prevent a small
quartet at a real position. We claim such points
are in $Omega$ with
$
                              B>=1/P.                         quad (14)
$
For this estimate the fact that *all* the levels
in an orbit are bounded is important. Otherwise
the orbit center need not be close to the real
line on the scale $1/N$.

#pagebreak()
= The physical estimate

At a physical position
$
             R(v)=(v-Y)^2+v+X^2+Z^2 .
$
If its roots are nonreal, they stay at distance
at least $1/4$ from $[0,1]$. Indeed writing a root
as $p+ii q$ gives $q^2=p+1/4+X^2+Z^2$, so for
$-1/4<=p<=0$ use $p^2+p+1/4>=(1/4)^2$,
and the remaining cases follow directly.
For real roots the distance to $overline(tau)$
is at least $b$. Hence
$
                abs(P_+)>=S/P
$
by (4), (6) for large $N$. More explicitly, compare
the two linear factors of $R$ at $overline(tau)$
with their maxima on the unit circle in the $v$
plane. Roots of large modulus cost only a constant
and the remaining factors cost at most $P$.
The coefficient norm of $R$ is comparable to $S$
here since $D>=X^2$.

Let $z_1,z_2$ be the roots of $z R(v)/W(v)$ in
the angular coordinate. For real roots of $R$ they
are on the unit circle. In the nonreal case their
moduli are at most $1+O(b)$ by (4) and the formula
for $zeta$, since the roots stay away from $a$.
Thus on the ideal orbit
$
         product_(l in I) abs(R(u_l)/W(u_l))
                           <=O(1) abs(P_+)^N .
$
Indeed the contribution from each root is at most
$1+abs(z_j)^N=O(1)$ since $N b=O(1)$. For this
display an ideal point is evaluated in the Laurent
polynomial of (6), including at $z=-1$ if needed.

#pagebreak()
= Staying inside the interpolation region

The last product estimate holds also at the
actual samples, since $R(u_l)/W(u_l)>=S/P$
there by $d>=1/P$ and positivity. The small
changes in the angular points cost at most a
constant by (6). Now
$
       0<Q(a_l) Q(-a_l)<=R(u_l)^2 .
$
Consequently the denominator of $B$ is at most
$O(1) abs(P_+)^(2N)$. The numerator is at least a
constant times this power of $abs(P_+)$ since
$V_2=P_+^2+O(P X^2)$ and $u<=n^(-G)$.
Take $G$ sufficiently large for this step.
Also $V_(-2)=overline(V_2)$ here and
$abs(V_2)>=S^2/P$. Thus (14) and (11) hold
for sufficiently large $L$.

Conversely at the boundary of $Omega$, on
$d>=n^(-F_3/delta)/2$, we have
$
                         B<=n^(-L/(2delta))                  quad (15)
$
for $L$ sufficiently large after $F_3$.
At the ratio boundary this follows from (13).
At the other boundary use the direct estimate
$
            B<=(P n^(-L/delta) d^(-2))^N
$
by the individual lower bounds on $abs(V(zeta_l))$.
The bound (15) with $2$ replaced by $3$ holds
on a neighborhood from within $Omega$ as well.
This uses only the sizes in (11) and the distance
cutoff, so also holds along all deformed solution
families there.

We next describe a weight that is set to zero
outside $Omega$. It is important that no increase
of $L$ be required after the input family is fixed.

#pagebreak()
= Inner and outer tests

We give the changes to the proof on pages seven
through ten of #pl. In $Omega$ the perturbed
strengths are in the required neighborhoods, by
(12). Take $tau_0=n^(-F)$ and $tau_-=n^(-F')$ for
the inner distance cutoffs, and $eta_*=n^(-G)$ as
in the physical estimate, with $F,F',G$ sufficiently
large in order. As in #pl, between the choices of
$F,F'$ take a fixed inverse polynomial radius $r_*$
for the transition in $t$ on contact charts.
We allow this radius to be sufficiently small also
for the chart estimates below.

On the part $u<=eta_*$ with agreement in every
level and the distance selections of #pl, replace
its inner cycle $Y_*$ by
$
                           n^J B Y_* ,
$
where $J$ is sufficiently large for the new cycle
to be at least one on the required physical lifts.
Use the same positive parts of logarithms and
smooth transition in $t$ as there.

The change does not spoil the cutoff on a quartet
meeting an omitted level. On such a quartet one
may need a better bound than $d^(-8)$ in (13).
For this reason in the definition of $Y_*$ on
page seven of #pl raise each omitted-level factor
$abs(Q(a_l)/R_0)$ to power sixteen instead of four.
Here $R_0$ denotes the geometric mean of all
$abs(Q(T))$, also denoted by $R$ in that definition.
As there $R_0/S>=d^(4/n)/P$ on small quartets.
At $d$ comparable to $tau_0$, the old unmodified
cycle $Y_0$ costs at most $P d^(-2)$. The new
cycle is then at most $P d^6$, taking $n$
sufficiently large after the exponents. Choose
the physical prefactor and $J$ before $F$.

#pagebreak()
= Gluing the test

Use the outer test (14) on pages fifteen through
seventeen of the #pa with $eta_*$ in place of its
$eta$. In its product *inside* the square insert
$B^(1/16)$. The new factors in both tests come
from moduli of nonvanishing holomorphic functions
on $Omega$ on the radical graph. They preserve
the subharmonicity assertions and do not change
the negative Laplacian error in the transition,
apart from the set where the weight is active.

Here are details on the estimates. On
$d>=tau_- /2$ the new factors are bounded by $P$.
Thus the dominance at the interface $u=eta_*$
holds on taking the polynomial multiplier of the
outer test sufficiently large, since
$B<=P B^(1/16)$ there. At the outer angular collar
$d$ comparable to $tau_1=n^(-F_1)$, $u>=eta_*$,
(13) costs just another polynomial, absorbed by
the angular degree choice after $F_1$. Use $F_1$
sufficiently large after $G$ as there.

At $u<=eta_*$, $d<=2tau_1$, the reflected quartet
estimate gives $u<=P d$ exactly as on page sixteen
of the #pa. Before the new factor the product in
the outer test there costs at most
$
                   P exp(O((log n)/delta)) d^(3/2).
$
Thus after multiplication by $B^(1/16)$ it costs
at most $P exp(O((log n)/delta)) d$ by (13),
above $d>=tau'/2$ where $tau'=n^(-F_3/delta)$.
Choose $F_3$ sufficiently large after the angular
degree for vanishing near $tau'$. Before multiplying by the ordinary cycle $Y_0$,
the corresponding bound is
$P exp(O((log n)/delta)) d^3$, using $u<=P d$
in the estimate for $W^4 J$ on page fifteen there.
On $d>=tau_1$ the global bound of that paper
changes by at most a polynomial.

#pagebreak()
= Properties of the new weight

Take the maximum of the tests wherever the inner
one is used, and the outer test elsewhere within
$Omega$. Set this weight to zero off $Omega$.
All tests vanish near the boundary from within,
by (15) and the previous bounds, on choosing $L$
large after $F_3$. Indeed without the factor
involving $B$ all products have size at most
$n^(O(1/delta))$ where used, independently of
$L$. Below their cutoffs the tests are already
zero. The resulting weight is continuous on the
solutions of (2) with (12) wherever the rational
functions are defined. On the part where it is
used its sign sum bound is $n^(O(1/delta))$ as
on page ten of #pl, by (13) and the cutoffs.

The weight is at least $1/4$ at all original
physical lifts with $u<=eta_*$ by (14). Its
negative Laplacian along holomorphic disks is
bounded as on page ten of #pl by a fixed multiple of
$
                   (log n) r_*^(-2) abs(dif t)^2
$
on $r_*<=abs(t)<=2r_*$ where $Y_0>=1/P$ on a
matching or ordinary chart. In fact on the inner
test the new multiplier costs just a fixed
polynomial. Thus, as in the forest argument cited
there, only polynomially many charts contribute
to this error across the input disks.

The choices in this construction are possible
with no dependence on the number of matchings.
In particular $F_1$, the angular degree constant,
the mesh constant, $F_3$, $L$ and the input
exponent $L'$ may be fixed after the inner
scales, with $C_1,C_0$ still to be chosen.


#pagebreak()
= Holomorphic input changes on the charts

Take any chart $i,j,w,(s_l)$ used for the scalar
estimate and use the variables of page eight of #pl,
$
       U=t^2, quad R(u_i)=U, quad R(u_j)=U(c+z),
       quad X=U x, quad Z_*=U z .
$
The $z$ without subscripts is now transverse.
At $t=0$ we have $X=0$ and
$
                     R(v)=(v-u_i)(v-u_j).
$
The values of $P_+$ and $P_-$ here are conjugate
and have moduli at least $1/P$ by (6), since
$abs(tau-u_l)>=b$. Thus $abs(V_2)>=1/P$ and
$abs(z_0)=1$ at the center, whether or not the
chart uses matching. On a sufficiently small fixed
inverse polynomial disk in $t$ with $x,z$ small,
we have
$
              abs(V_2)>=1/P, quad abs(z_0)<=1+1/n .
$
Take $r_*$ sufficiently small for the chart disk
to contain $abs(t)<=16r_*$. All the requirements
here involve fixed powers independent of the
parameters in (11). Thus the local bound on page
eleven applies and we are inside $Omega$.
Each $h_chi$ and its first derivatives are bounded
by $P$ on slightly smaller disks by Cauchy estimates.

For independent scale and additive variables
$z'_l,y'_T$ use the strengths
$
                   (1+z'_l) q_T+sigma y'_T .
$
Collect these variables in $lambda$. In (12)
we use instead the holomorphic substitution
$
   z'_l=sum_chi h_chi z_(chi,p_(chi)(l)), quad
   y'_T=b_* y_T ,
$
denoted $lambda=Lambda(t,x,z)$. It and its first
derivatives in the chart can be made smaller than
any required fixed inverse power by choosing $L'$
large enough.

#pagebreak()
= Substitution after differentiation

Let $p=t sum_T q'_T/r_T$ with independent $lambda$,
and let $p_*$ denote its stationary value in the two
transverse variables at fixed $t,lambda$. The
ordinary scalar equation is
$
      Phi(t,lambda)=frac(t partial_t p_* -p_*,sigma).
$
This holomorphic function is bounded by $P$ for
$lambda$ in a fixed inverse polynomial polydisk
as on page eleven of #pl. The same holds for its
first derivatives in $lambda$ on smaller disks.

To solve the transverse equations under (12), take
$p_x,p_z$ at fixed $lambda$, then substitute
$Lambda(t,x,z)$. The resulting equations still
give a unique small holomorphic graph
$x(t),z(t)$ on $abs(t)<=8r_*$ with holomorphic
dependence on the input variables of (12).
Indeed before substitution the two equations,
multiplied by the inverse Hessian at the center,
give a contraction after subtraction from the
identity. The estimates on page twenty give
an arbitrarily small inverse polynomial change
in values and first derivatives from $lambda=0$.
Use a contraction constant at most $1/2$ on a
fixed inverse polynomial ball, shrinking the
original chart and input disks as needed.

The remaining scalar function is
$
            cal(R)(t)=frac(Phi(t,Lambda(t,x(t),z(t))),theta),  quad (17)
$
using $theta=1$ outside the matching charts.
It vanishes at (2) with (12) on this graph.
Indeed at the point of evaluation the two
coordinates solve the transverse equations for
the fixed value of $lambda$ occurring there.
Thus they give the same graph point as in $p_*$
for that value. The fixed-strength derivative in
$Phi$ gives the third equation. There is no
derivative of $Lambda$ in (17).

#pagebreak()
= Comparison at a matching

At zero input variables (17) is exactly the
function of #pl. Its lower estimate (5) there
therefore holds. The upper estimate on the full
input disks is immediate in ordinary charts.
Fix now a matching chart with phase $eta$ and
$chi=eta^2$. Compare (12) to the simpler input
$
               z'_l=z_(chi,p_(chi)(l)), quad y'_T=0
$
independent of the chart variables. Denote this
choice by $lambda^0$ and its stationary graph by
$x^0,z^0$. Each matched pair has a common scale.
Consequently on $abs(t)<=4r_*$ we have
$
      abs(Phi(t,lambda^0))<=P theta, \
      abs(X^0)<=P sigma, quad abs(Z_*^0)<=P theta .           quad (18)
$
Here $X^0=t^2 x^0$, $Z_*^0=t^2 z^0$.
Use page twenty-seven of #pl for the first
inequality and (10) there for the other two,
since $E_0<=theta$. The same estimates hold on
the annulus there despite the extra identifications
of scales, as only the common factor on each
matched pair is used. Extend the last two bounds
to the interior by the maximum principle.

By (10) above, on this comparison graph we have
$abs(B_chi)<=P theta$, using $sigma^2<=theta$.
For each $psi!=chi$ the product for $H_psi$
contains this factor divided by $V_2$.
The deleted-product bound of page eleven now
shows $abs(h_psi)<=P theta$ there. Hence
$
    norm(Lambda(t,x^0,z^0)-lambda^0)_infinity<=P theta
$
on the disk, since the interpolation functions
sum to one and $b_*<=theta$. Here it is essential
that (8) used the actual line equation.

#pagebreak()
= Uniform upper bounds and isolation

In the substituted transverse equations the
residual at the comparison graph is bounded by
$P theta$ by page twenty-two and uniform analytic
derivative bounds for $p_x,p_z$. Thus contraction
gives
$
              abs(x-x^0)+abs(z-z^0)<=P theta.
$
The derivatives of $Lambda$ have polynomial bounds
by page twenty. We conclude
$
            norm(Lambda(t,x,z)-lambda^0)_infinity<=P theta
$
also at the actual stationary graph. Apply the
derivative bound for $Phi$ and (18) to obtain
$
                abs(cal(R)(t))<=P quad (abs(t)<=4r_*).
$
This proves the upper estimate without any loss
involving the reciprocal of the smallest scale.
Every lift needed on the smooth transition belongs
to a graph of this construction, by the contact
description on page eight of #pl. That description
uses only smallness of the parameter values there,
and we have chosen the chart disks and the
transverse balls to include the lifts in question.

The positive weight lifts at the original input are
complex isolated. Indeed on any irreducible curve
of (2) through such a lift, restrict to the compact
normalization. In the chart region of a smooth
transition the fixed-input scalar (17) and its
lower bound forbid the curve by uniqueness of the
transverse graph. Elsewhere the glued weight is
bounded subharmonic, extending over the finite
omissions. It is zero near the boundary of $Omega$
by page nineteen. Some ratio of the squares $Q(T)$
must vary since their values determine the monic
quartic up to a fixed scale. Thus $d$ tends to
zero somewhere and the weight vanishes. This
contradicts the maximum principle on the compact
curve, as in #pp.

#pagebreak()
= Area and the good inputs

Work on the open part of the radical graph where
the rational parameter columns are defined, using
zero weight off $Omega$. The rank three condition
holds by page twelve. The proof of Theorem 1 in
the #pa applies with a polynomial loss for the
degrees $O(n)$ of the columns. Indeed the largest
minor is still of size three. In its Cramer map,
each list of three entries uses only a bounded
number of radicals. The degree of this system for
an ordinary output value, after adjoining those
radicals and clearing denominators, is $O(n)$
per equation in a bounded number of variables.
Thus the Bézout factor is polynomial. The number
of lists and pivots is polynomial as well.
This is the only additional degree cost in the
area proof.

Use the pointwise Borel majorant as in #pl.
On the support of the test the cutoffs and the new
multipliers give an upper bound
$n^(O(1/delta)) Y_0^2$ where $Y_0$ is the ordinary
cycle. Set the bound to zero outside the indicated
distance range $d>=tau'$ and off $Omega$.
Its pointwise sign sum is $n^(O(1/delta))$ by
the variation argument of the #pa. With independent
uniform inputs on disks of radii a fixed fraction
of $n^(-L'/delta)$ the density factors therefore
still give expectation at most $n^(O(1/delta))$.

For clarity the rational equations have a Zariski
open set of good inputs. Indeed the incidence on
the algebraic open set of definition is smooth and
of dimension the number of parameters by rank.
As on page eighteen of the #pa, generic values
have finite simple fibers, possibly empty, and
after shrinking the open set the number is constant.
The restriction to $Omega$ is made by the weight
only. The ordinary full number of simple lifts
has a finite uniform degree bound at each $n$.

#pagebreak()
= Returning to the original array

Use pages twenty-two through twenty-five of #pp
on lines of parameters through good centers
arbitrarily close to the original input. The
stationary graphs and scalar functions are
holomorphic on the full parameter disks by pages
twenty and twenty-one. Thus the lower bounds at
the chart centers used for Jensen persist with a
polynomial loss by continuity. We can impose these
conditions simultaneously since the chart list is
finite and there is no lower bound on the change
of center.

All hypotheses of the corrected mean argument
hold. There are polynomially many contributing
charts by page nineteen. At fixed $t$ on the
annulus, zeros of (17) on a parameter line account
for the required lifts, with at most one lift per
chart at the given $t$ and parameter. Thus Jensen
on the parameter disk and the Poisson bound on
the annulus cost at most $P$ per chart by the two
scalar estimates. Average the resulting mean over
the parameter disks of page twenty-four.
Continuity of the weight and conservation of
number at the original isolated roots now give
(1) for $u<=eta_*$. The change to actual space
allows at most two heights.

Finally for $u>=eta_*$ use a separate count with
the unmodified outer test of the #pa and independent
small relative strength disks. Its construction
requires only the quartet geometry. In particular
the reflected quartets have $u<=P d$ at small
$d$ by the linear coefficient of $Q$. The test is
at least one at these outer physical lifts, is
subharmonic on solution disks, and has the required
sign sum bound. The compact curve argument and
ordinary area estimate there apply directly.
This proves (1) on the whole physical region.
