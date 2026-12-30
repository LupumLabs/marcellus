#set document(title: "A Coulomb transfer estimate independent of strength depth")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let ct = link("maxwell-contact-transfers.typ")[contact transfer test]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let cp = link("maxwell-complex-planes.typ")[complex plane estimate]
#let hp = link("maxwell-harmonic-planes.typ")[harmonic plane estimate]
#let jp = link("maxwell-jet-product.typ")[jet product estimate]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair]
#let mt = link("maxwell-majority-transfer.typ")[majority transfer]
#let ps = link("maxwell-packet-surface.typ")[surface estimates]
#let pd = link("maxwell-projection-disks.typ")[projection disks]
#let sg = link("maxwell-sparse-gap.typ")[sparse gap estimate]
#let gm = link("maxwell-root-mass.typ")[root mass estimate]
#let gl = link("maxwell-green-levels.typ")[Green levels]
#let arg = math.op("arg")
#let dist = math.op("dist")
#let ii = math.upright("i")
#let grad = math.nabla

= Transfers without a strength cutoff

Take $n>=4$ real sites $p_i$ in the unit ball in
three dimensions. For $L>=ell=log(n+2)$ assume
every four distinct columns among
$
            (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $e^(-L)$.
Use nonzero real or complex strengths with
$abs(q_1)=max_i abs(q_i)=1$ and write
$D_i=-log abs(q_i)$. Count the off-site real zeros of
$
              sum_i q_i frac(x-p_i,norm(x-p_i)^3) .
$
The #ct gives a criterion for subexponential
growth using a directed graph on the weak labels.
Its cost can depend on the largest $D_i$ in this
graph. We give a version independent of that depth,
at the price of a stronger size restriction on the
reachable sets.

For example take $L=O(log n)$, let
$C_0 L<=T<=n^(2/3) log n$ and test the labels
with $D_i>=10T$. If the reachable sets have
bounded size, we get $exp(O(n^(5/6) log^5 n))$
for the count. A growing bound for their size and
some deletions are also allowed. There is no gap
condition on the strengths.

This is a conditional count on paper. The graph
condition can fail. All the field levels and
motions used for the count are at the original
strengths.

#pagebreak()
= Coordinates and words

Write $b_i=p_i-p_1$. On the complex inverted graph
use
$
  z in CC^3, quad u=z dot z, quad
  G_i=1-2 b_i dot z+norm(b_i)^2 u, \
  v_i^2=G_i!=0, quad v_1=1, quad s_i=-log abs(G_i), \
  d_i=z-u b_i, quad C_i=(d_i,z times b_i), \
  W_i=q_i C_i/v_i^3, quad H=sum_i W_i .
$
Products in the formulas are bilinear, norms
Hermitian. At a physical zero take
$z=(x-p_1)/norm(x-p_1)^2$ and $v_i>0$.
This gives $H=0$ by page two of the #pa.

Use the cyclic order on page five of the #ct,
with induced order on all sublists. Thus any
threshold of $abs(G_i)$ or $arg G_i$ has at most
$C n^(2/3)$ crossings, with $0<=arg G_i<2pi$ and
argument zero assigned at zero. For nonzero values
use the sign word
$
        epsilon_i=v_i abs(G_i)^(-1/2)
                         exp(-ii (arg G_i)/2).
$
A switch is an edge where the sign changes. No
switch occurs in a list of size at most one.

Take $T>=C_0 L$ with a sufficiently large absolute
constant. Use the labels
$
      S={i:D_i<10T}, quad V={i:D_i>=10T} without cal(D),
$
where $cal(D)$ is any set of $f$ deleted labels
of depth at least $10T$. Fix an integer
$0<=b<=n$. Set
$
 d=1+b+f, quad h=max(L,max_(i in S) D_i), \
 K_*=n^(2/3)L, quad
 B(t)=frac(K_*+t,1+log(1+t/K_*)) .
$

#pagebreak()
= The graph hypothesis

Use precisely the graph of the #ct with its
parameter $J$ in the sign test replaced by $d ell$,
increasing its absolute constant. We spell this out
to fix the dependence on the proposed bound $b$.

For distinct $j,i in V$ draw $j arrow.r i$ if
the following is possible. Take
$
       A={i,j} quad "or" quad A={i,j,k}, quad k!=1,i,j .
$
Use $z$ with
$
 norm(z)<=e^(C_1 L), quad G_l=0 quad(l in A), \
           abs(G_l)>=e^(-T/50) quad (l in.not A).
$
Here $C_1$ is the absolute constant on page three
of the #ct. Only on $E=S without A$ choose roots
$v_l$ of $G_l$, with $v_1=1$. Require at most
$
                           C_2 d ell B(h)                    quad (1)
$
switches on $E$. Finally require
$
 dist lr((sum_(l in E) W_l,
               "span"_CC {C_l:l in A without {i}}))
       <= cases(e^(-T/2) & abs(A)=2,
                e^(-T/200) & abs(A)=3).
$
Take $C_2$ sufficiently large and absolute, as
justified at the end. The hypothesis is that at
most $b$ vertices are reachable from any one
vertex, counting itself. For $V=emptyset$ take
the maximum to be zero.

In particular one can test without the sign
restriction if desired. The final bound has
no term involving the largest $D_i$. We will
seek two intervals free of log strengths only
on small sublists. No such interval has to be
free on the full array.

#pagebreak()
= The bound

Let
$
    B=K_*+T+d ell, quad
    E_*=(B+L sqrt(n ell B))ell^2 .
$
*Theorem.* Under the graph hypothesis the count is
at most
$
                         exp(C d ell E_*) .                   quad (2)
$
All constants are absolute. For the scales on
page one, if $d<=n^(1/6)$ the bound is at most
$exp(C' d n^(5/6) log^5 n)$ with the constant
also using the bound for $L/(log n)$. In particular
$d=o(n^(1/6)/(log^5 n))$ suffices for subexponential
growth there.

== Strategy

Use a curve through the actual zeros, with a very
small field boundary. A comparison on the curve
controls the signs until one monitored label becomes
deep. We then set aside its reachable set, along
with the deleted labels. A gap in strengths on this
small set lets us choose which charges to retain.
The retained labels outside the set are protected
by the graph test. The others in it have a moderate
upper bound for their distance depths.

We take steps increasing a maximum depth in the
reachable set. But we use only *retained* labels
in this maximum, and subtract one common term
from it. This term keeps the ignored contributions
small over the entire history. One pole is allowed
an exception.

The signs of the inactive charges use a second
argument. At each step the small field permits
comparison with a fixed auxiliary curve. We use
the #mt to transport those signs. We only need a
bound on the list of packets and a subharmonic
function on the original curve. No average over
variable strengths is required.

#pagebreak()
= The curve for the count

Use the two rows, curve and normalization of the
#pa. In $norm(H)<=2$ we have
$
  norm(z)+max_i norm(W_i)<=e^(C L), quad
                   -C L<=s_i<=D_i+C L .                      quad (3)
$
For $norm(z)<=e^(C L)$, at most three $s_i$
exceed $C' L$ for $C'$ sufficiently large, by
the four-column estimate there. At a real point
at most one exceeds this threshold, increasing
it if necessary. Indeed for $i!=1$ the quadratics
are squared distances from the inverted sites
$b_i/norm(b_i)^2$, times $norm(b_i)^2$.
The sites are separated by $e^(-C L)$ also
after inversion.

For a large $F>=T$ to be chosen, take a regular
$r$ with
$
               e^(-F-1)<r<e^(-F), quad Omega={norm(H)<r}.
$
The closure is compact, with smooth boundary.
For one marked point $P$ over each physical zero
we have
$
  sum_P omega_P<=mu_r, quad mu_r (cal(P))<=(1+F)e^(C L)         quad (4)
$
for every packet $cal(P)$ specifying open
half-planes for the $v_i$ through zero. Here
$omega_P$ is harmonic measure on $partial Omega$
and $mu_r=norm(grad log norm(H)) dif s/(2pi)$,
where $dif s$ denotes arc length. These are
(8) and (9) on page nine of the #ct, now at $F$.
The actual zeros are finite.

We will use closed angular windows in packets,
normally of half-width $pi/5$. Each individual
comparison starts at a point of $Omega$. Its
purpose is to reach the field boundary or a
new comparison with a controlled list of
output windows. A single comparison can use
a model chosen for its own start.

#pagebreak()
= Two elementary controls

*Graph exclusion.* At an actual point of
$overline(Omega)$ suppose distinct $j,i in V$
satisfy
$
         s_j>=T, quad s_i>=T, quad norm(W_i)<=e^(-2T).
                                                                  quad (5)
$
With at most half the switches in (1) on $S$
we have $j arrow.r i$. Indeed pages seven and
eight of the #ct apply unchanged. There
$s_i=T$ gives small $G_i$ for the move to exact
contact and small $W_i$ in (7) there. Here the
same bound for $G_i$ holds and the last bound
in (5) suffices in (7). Every other weak
contribution outside the two or three selected
labels costs at most $e^(-10T+frac(3T,200)+C L)$.
At a crossing $s_i=T$ or $2T$, the bound for
$W_i$ in (5) follows from $D_i>=10T$.

*Relative signs.* For a sublist $I$ and a launch
$P'$ rotate $v_i$ by $alpha_i$ to be positive at
$P'$, with $abs(alpha_i)=1$. Use the product
$
    W_I=product_(i arrow.r j)
             frac(1+frac(alpha_i v_i,alpha_j v_j),2)
$
on cyclic edges of $I$, using one for an empty
product. Its modulus at $P'$ is at least one
by the geometric mean. For $s_i<=C(t+L)$ on $I$,
$t>=L$, with $norm(z)<=e^(C L)$, we have
$
      abs(W_I)<=exp(C'(K_*+t)).
$
If $abs(W_I)>=exp(-C''(K_*+t))$ then the relative
word $epsilon_i (P')epsilon_i$ on $I$ has at most
$C''' B(t)$ switches. These statements are the
edge estimates (5) and following on pages five
and six of the #ct. They use only the individual
depth bounds and the four-column estimate.

#pagebreak()
= A local comparison

Here are the data used at one step. Take $R>=100T$
and a retained set
$
          P=S union I union J, quad I subset.eq V,
                  quad abs(J)<=4d
$
with disjoint parts. The inactive set is the
complement. Leave out at most one inactive label
$o$ and call the remaining inactive set $N$.
Only $N$ uses the sign test from #gl.

Use the graph of the retained radicals over $z$.
Take as $A_0$ the following list, using maximum
norm. Its first three blocks are
$
 z/e^(C_3 L), quad
 (e^(-C_4 h)/G_i)_(i in S), quad
 (e^(-C_4 R)/G_i)_(i in J).                                  quad (6)
$
Choose the absolute constants large enough that
these blocks have norm below $1/1000$ at actual
points of (3) whenever $s_i<=2R$ on $J$.
The next block is
$
                      (e^(-a-8)/G_i)_(i in I)
$
where $a=T$ or $2T$. We may append the following
block. Fix $J_0 subset.eq J$, a positive integer
$M<=n^C$ with fixed absolute power, and
$T<=m<=4R$. Put
$
 lambda=sum_(i in N)(s_i+C_5 L), quad
             y_j=s_j-lambda/M  quad(j in J_0), \
    Y_j= e^(-M m-8) G_j^(-M) product_(i in N) (e^(-C_5 L)G_i).
                                                                  quad (7)
$
Append $(Y_j)_(j in J_0)$, allowing $J_0=emptyset$.
Choose $C_5$ so that $s_i+C_5 L>=1$ throughout
$norm(z)<=4 e^(C_3 L)$. In (7) one has
$abs(Y_j)=exp(M(y_j-m)-8)$, with $y_j=-infinity$
if some tested square vanishes.

#pagebreak()
= Hypotheses for the comparison

Let $X$ be a compact part of $overline(Omega)$
where $norm(A_0)<=1/100$. Project it to the
retained graph, keeping all actual signs on $X$.
Consider a launch $P' in X$. Use the rotations
at $P'$ on $S,I$. Write
$
    W=W_S W_I, quad
    B_1=K_*+T+d+log R .
$
In this comparison $n^C R$ denotes varying
logarithmic costs, linear in $R$, with absolute
powers allowed to depend on the fixed power
for $M$. Suppose we have on $norm(A_0)<3$
a continuous cutoff $0<=Gamma<=1$ with
plurisubharmonic logarithm, and a parameter
$1<=U<=n^C R$ such that
$
              Gamma(P')>=e^(-U/1000).
$
Require on the compact set
$
   cal(T)={norm(A_0)<=5/2, quad Gamma>=e^(-U/5)}
$
that
$
  abs(W_S)>=e^(-C(K_*+h)), quad abs(W_I)>=e^(-C(K_*+T)), \
               abs(G_i)>=Gamma   quad(i in N).                quad (8)
$
We also require a frame and a jet test specified
below, and local Lipschitz bounds $exp(n^C R)$
for $Gamma$ on the charts about $cal(T)$.
We construct these cutoffs on pages sixteen and
seventeen.

Assume
$
                   F>=n^c R, quad D_i>=n^c R  quad (i in.not P)
                                                                  quad (9)
$
for a sufficiently large absolute $c$. It is
chosen after all the powers in the comparison.
No upper bound is imposed on $D_i$ for any
label. The field $H$ is the actual full field
at every point of $X$.

#pagebreak()
= Conclusion and jet test

*Comparison.* Fix an input window for $N$ of
half-width $pi/5$ matching $P'$. There is a
continuous function $0<=w<=1$ on $X$, subharmonic
in its interior in $Omega$, with
$
   w(P')>=e^(-C E_1), quad
   E_1=(B_1+L sqrt(n ell B_1))ell^2 .
$
Its support satisfies $Gamma>=e^(-U/10)$.
On the positive set the $N$ directions lie in
at most $exp(C E_1)$ output windows of the same
width. The list can be common over all models,
launches and rotations for fixed parameters,
sets and input window. The relative switch
bounds on $S,I$ there follow from (8).

*Test.* Use the retained field
$H_P=sum_(i in P) W_i$ and write $f_P$ for its
first three entries. With no omission our list
$u_*$ consists of the entries of $H_P$. With
omission, use all products of one such entry and
two entries, independently chosen, of the list
$
                          (G_o,d_o times f_P).                 quad (10)
$
In a real orthonormal frame $z=(y,t)$,
$y in CC^2$, form the matrix with columns
the coefficients in $w$ through degree $q$
of
$
             w^beta u_(*,l)(y+w,t), quad abs(beta)<=q .
$
Write $chi$ for the vector of minors of size
$binom(q+2,2)-k$, with
$1<=k$, $k(k+6)<=q<=n^C$.
Our remaining hypothesis on $cal(T)$ is
$
                         norm(chi)>=e^(-n^C R).              quad (11)
$
The test at a launch will always be available.

#pagebreak()
= The omitted label

On $norm(A_0)<=5/2$ all retained squares have
modulus at least $e^(-C R)$ and
$norm(z)<=e^(C L)$. Thus in charts of radii
$e^(-C R)$ the Taylor coefficients through any
prescribed order $n^C$ of the lists above have
bounds $exp(n^C R)$, increasing the exponent.
The same bounds hold for any corresponding
minor vector and its first derivatives. The
logarithm of the number of entries is polynomial
in $n$. These estimates also give the local chart
and Lipschitz bounds for $A_0$, since its extra
powers in (7) are polynomial in $n$.

At the launch choose a frame and orders giving
(11) there. For $H_P$ use the #cp at scale
$C R$, using the anchor of strength one.
For (10) use the appendix on page nineteen of
the #hp at the same enlarged scale, when
$abs(G_o)$ is below its threshold. Above that
threshold the single entry $G_o$ gives a triangular
matrix with a diagonal of modulus at least
$exp(-n^C R)$. These tests can use common initial
orders. Indeed take the larger of the two
defects, then degree at least that defect times
itself plus six times the defect. Both estimates
allow this degree. Reduce a larger minor to
the specified size by expansion along rows,
using the entry bounds above. In the triangular
case use a principal minor.

For omission apply the #jp to these three lists,
using (10) twice with identity coordinate changes.
All further degrees required there are polynomial
in $n$, so the same coefficient estimates apply.
It gives (11) at the launch with the stated
polynomial bounds on the new orders. The frame
can depend on the point. We will include its
minor vector in $Gamma$. No summation over
choices of frames is needed.

#pagebreak()
= Smallness and a transverse pair

At actual points in $X$ projecting into $cal(T)$
we have
$
            norm(u_*)<=exp(n^C R-n^c R).                      quad (12)
$
Indeed the terms of labels in $N$ are that small
by (8), (9), and $norm(H)<=e^(-F)$. With omission
the cross product in (10) kills the remaining
term of label $o$ exactly. Any product using a
cross product is therefore small by the size
bounds on the retained functions. For the
other products use
$G_o^2 W_o=q_o v_o C_o$ with (9).
This explains the two factors. It works also
at very small $d_o$.

Choose the fixed pair $g$ of polynomial
combinations of $u_*$ by the #tp on $cal(T)$.
Use precision $n^C R$ and order parameter a
polynomial in $n$. Indeed a single minor in
(11) is large at this precision and an ordinary
mesh with all sign choices uses at most
$exp(n^C R)$ charts. There is a common degree
and inverse exponent bound $2<=K<=n^C$, also
covering the one-coordinate counts of that
result. With its notation take $K$ large enough
for the exponent in (5) there.

As in the #sg enlarge the common logarithmic
precision $A<=n^C R$ for the cylinders, their
boundary bounds, the inverse prefactor and all
the derivative requirements in the #gm,
#pd and #mt. Use $A>=U+K+n+10$. With
$Q=1+log K$ take the scales of the #mt,
$
   j_*=ceil(log(10K)/log(1.005)), quad
    P_s=1000^s P_0 quad(0<=s<=j_*), quad P_0=K^C A .
$
In particular $P_(j_*)<=n^C R$.

#pagebreak()
= Perturbing one model

Use the affine perturbation of $g$ from the #pd
with precision
$
                  T'=1000 K P_(j_*)<=n^C R .                 quad (13)
$
We can increase $A$ first to meet any preceding
precision requirements. Call the perturbed pair
$g'$ and its curve $cal(C)$. The following
justifies the use of the #pd with the additional
data here. We include the area check because
using charts at the full precision for the
area could lose (2).

On charts around $norm(A_0)<=5/2$ the size
and derivative bounds through order two for
$g$ are $exp(n^C R)$. The model list on page nine has a
bounded number of products of field entries,
and the multipliers have degrees polynomial
in $n$ and coefficients bounded by one.
On clearing the retained denominators we have
polynomial degrees for each of the two equations,
besides the radical quadratics. The extra
blocks of $A_0$ do not occur in these equations.

Consequently pages six and seven of the #pd,
as used on pages five and six of the #sg, give
a smooth curve with no vertical components
and with
$
    norm(dif g'_1 and dif g'_2)>=e^(-C T')
               quad "on" cal(C) inter {norm(A_0)<=2}
$
in $z$ coordinates. Indeed the net at mesh
$epsilon e^(-C T')$ has cost
$epsilon^(-6) exp(C T')$ with all branches,
and the value and first derivative density
estimate there uses only the eight independent
affine coefficients. The disk construction from
page ten onward in the #pd also applies. Its
degree and mark bounds use at most
$exp(C A)$, the branch charts have log costs at
most $A$, and the transverse rectangles and
their perturbation bounds were secured before
(13). These are the two inputs on page nine
of the #sg for the regular and terminal disks.

#pagebreak()
= Area on the selected part

Use $Z=(z,(v_i)_(i in P))$. On the part
$cal(R)$ of $cal(C)$ with $norm(A_0)<=2$ and
$
                    abs(W)>=exp(-C_6 (K_*+T))
$
we have
$
  integral_(cal(R)) lr((norm(grad Z)^2+norm(grad A_0)^2
              +sum_i norm(grad G_i)^2))<=exp(C B_1) .         quad (14)
$
Here $C_6$ is any fixed constant, taken large enough
for (8). We give the changes to the area lemma
on pages five through nine of the #sg.

First, at a fixed $z$ with the square bounds
from $norm(A_0)<=3$ we have
$
           sum_("signs on " P) abs(W)^2<=exp(C(K_*+T+d)).
$
On a cycle, specifying the first sign and all
edge ratios determines the signs. Sum independently
over both ratio choices on each edge for an upper
bound. The sum of squared edge factors is
$(1+abs(v_i/v_j)^2)/2$. Their product is bounded
by the exponential of twice the total variation of
$log abs(v_i)$ along the cycle. By (5) on page five
of the #ct this costs $exp(C(K_*+T))$ for the
two cycles. The rotations do not enter. Use all
$2^abs(J)$ signs on $J$.

Cover the $z$ range by boxes of diameter
$exp(-C_7 (K_*+T))$, costing $exp(C(K_*+T))$.
At a selected representative leave as additional
variables just the $v_i$ on $J$ with
$s_i>C_8 L$ there, at most three. All remaining
branches continue to a ball of radius
$exp(-C_9 T)$ about the representative, with
the box in its concentric quarter, choosing
$C_7$ last. This uses (6) and the $I$ block.

#pagebreak()
= Projections in the area estimate

For fixed branches the product $W$ on this
ball has modulus at most $exp(C(K_*+T))$
by the edge bounds, which allow constant slack
in the depth bounds. The same estimate applies
to its first derivatives on the half-ball by
Cauchy. Thus every ordinary branch choice
encountered in the selected part of the box
has $abs(W)>=exp(-C_6 (K_*+T))/2$ at the
representative. The sign sum gives at most
$exp(C B_1)$ such choices.

For each point select the scalar coordinate
of $(Z,A_0,(G_i)_i)$ having largest differential
on a unit tangent in the $z$ metric. Its modulus
of derivative is at least $1/sqrt(3)$. On fixing
its value, the two model equations and this
third equation have Jacobian determinant of
modulus at least $e^(-C T')$. Append the equations
for the at most three extra radicals and clear
their denominators. The determinant retains
this bound with enlarged $C$ by the argument
on page seven of the #sg. In detail, every added
variable gives a factor $2v_i$. In either
model equation powers at most nine suffice to
clear each extra radical. The last row can also
use $G_j^M$ if the coordinate is (7). All
factors have modulus at least $exp(-n^C R)$
at the counted points, with the corresponding
power covered by (13).

The resulting equations are holomorphic on the
ball times a polydisk in the extra variables of
radius $exp(C L)$ containing the points in its
inner quarter. Their absolute values are at
most $exp(C T')$, by the degree bounds and
the nonexceptional branch bounds on the ball.
The scaled ratios (7) have only polynomial
degrees after clearing. This argument does
not require small derivatives of the exceptional
radicals as functions of $z$.

#pagebreak()
= Completing the comparison

Page eight of the #sg now bounds the count per
fiber in each box and branch choice by
$(C T')^6$. Indeed cofactors and Cauchy give
each point a disjoint inverse function ball
of radius $exp(-C T')$. Taylor polynomials of
degree $ceil(C' T')$ on the product preserve a
regular root in each such ball by contraction
for $C'$ large. Apply Bézout in at most six
variables. The area formula with the largest
differential proves (14), using $O(n)$ bounded
coordinate ranges of radii $exp(C L)$ and
$log T'<=C B_1$.

Apply the #gm at the above scales, with error
$10^(-6)$ as in the #mt. At each actual point
projecting into $cal(T)$ we have
$norm(g')<=2e^(-T')$ by (12), (13) and the
multiplier bounds, taking $c$ in (9) large
enough. The inverse estimate (5) of the #tp
gives a model root in the same transverse
rectangle and fiber within
$
              (2e^(A-T'))^(1/K)<=e^(-40 P_(j_*)).
$
This proves the proximity requirement.

The #ps give both analytic inputs of the #mt
with area exponent $C B_1$. To check the use of
the product there, the representative argument
on page five uses only $norm(A_0)<=2$ and the
selected area at representatives, with selection
following from (8) and proximity. Here use
(14) and the above derivative bounds, increasing
$C_6$ for slack. All local precision bounds,
including separation of distinct retained signs,
are covered by $A$. The area argument there
uses (14) for the main term with $exp(C L)$
derivative costs for the $G_i$ in $z$. Their
small-value cutoff in #gl still uses $C L$
by four-column exclusion.

#pagebreak()
= The cost and the cutoff factors

In (2) of the #ps the parameter $Q$ is $O(ell)$
since $K<=n^C$, and the log of the largest
precision is $O(B_1)$. Hence (3) of the #mt
costs $exp(C E_1)$, including its last factor
$O(Q)$ in the exponent. Its construction also
bounds the weight pointwise by this amount,
by page fourteen there. Divide by that bound.
On $X$ take the test disks to be disks in the
interior of $X$ on the normalization. This proves
the comparison on page nine. For $N=emptyset$
one can simply use $(1+frac(10 log Gamma,U))_+$.
The common output assertion follows from the
uniform lists on page three of the #ps and the
finite packet recursion of the #mt. This
argument uses no sum over models.

We now specify $Gamma$. Put
$
    Z_0=e^(-P_0') norm(chi), \
    Z_S=e^(-C_(10)(K_*+h)) abs(W_S), quad
    Z_I=e^(-C_(10)(K_*+T)) abs(W_I),
$
where $P_0'=n^C R$ is large enough to make
$Z_0<=1$ throughout $norm(A_0)<3$ and
$Z_0 (P')>=e^(-2P_0')$ by page ten. Similarly
choose $C_(10)>=1$ so $Z_S,Z_I<=1$ by the
edge estimates. Use the common factor
$
                  Z_0
        Z_S^(U/(10^5 C_(10)(K_*+h)))
        Z_I^(U/(10^5 C_(10)(K_*+T))) .                       quad (15)
$
Take $U=n^C R$ sufficiently large that
$2P_0'<=U/10^5$ and both exponents are at
least one. Thus the log loss at launch is
at most $3U/10^5$. This factor enforces
(11) and the first two bounds in (8).

#pagebreak()
= Two choices at launch

Write
$
                  Z_N=product_(i in N) (e^(-C_5 L) abs(G_i)).
$
We use two forms of the remaining factors.

+ In the preliminary comparison $J_0=emptyset$.
  Suppose $s_i<=C_(11)L$ on $N$ at launch.
  Fix $U_(*)=10^6 (C_5+C_(11)) n L$ and multiply
  (15) by $Z_N^(U/U_(*))$, with $U>=U_(*)$.
  This costs at most $U/10^6$ in the negative
  log at launch. On the support it implies
  $lambda<=U_(*)/10$.
+ For later comparisons fix an integer $M=n^C$
  large enough that $U_(*)/M<=L/10$ and
  $12/(M T)<=10^(-6)$. Suppose
  $
       y=max_(j in J_0) y_j, quad
       y(P')=y_0>=1.8T, quad m=(1+10^(-6)) y_0 .
  $
  Choose a maximizing $j$ at launch. Multiply
  (15) by
  $
                    Z_N (e^(-4) abs(Y_j))^(U/(M y_0)) .
  $
  Take $U>=10^6 M R$, assuming $s_j (P')<=2R$.
  Then $lambda(P')<=2 M R$ and the new log loss
  is at most $4 U/10^6$. On the support we have
  $
           y>=y_j>=m-y_0/10+12/M>T .                          quad (16)
  $

These products define $Gamma$ of modulus at most
one, with plurisubharmonic logarithm, also at
zeros with value $-infinity$ for the log.
They are at most $abs(G_i)$ for every $i in N$.
All exponents are at least one, so the local
Lipschitz estimates follow from those of the
factors, at cost $exp(n^C R)$. The powers in
(9) can now be fixed. In both cases the launch
and support estimates are as required.

#pagebreak()
= The first gap and field level

Use the fixed exponent $c$ in (9), large enough
for both comparisons and the elementary bounds
below. Take $R_0$ to be the left endpoint of
the first of the $f+1$ intervals
$
  (100 T n^(c l),100 T n^(c(l+1))) quad (0<=l<=f)
$
containing no $D_i$ with $i in cal(D)$. Thus
$
             R_0<=100 T n^(c f), quad P_0={i:D_i<n^c R_0}.
$
The deleted labels in $P_0$ have $D_i<=R_0$.
This uses the strict upper cutoff even at
equality. In anticipation of the second gap,
choose
$
                 F=100 T n^(c (6d+4)).
$
Then $log(1+F)<=C(log T+d ell)$.

At a physical start choose as $o$ an inactive
label outside $P_0$ with $s_o>C_(11)L$, if
there is one. There is at most one by page five
for a fixed $C_(11)$. Otherwise make no omission.
This label can become retained later, in which
case no omission is needed from then on.

Start with
$
       I=P_0 inter V, quad J=P_0 inter cal(D), quad P=P_0 .
$
If all $s_i<2T$ for $i in I$, make the
preliminary comparison with $R=R_0$ and
$a=2T$, using the first cutoff on page seventeen.
Take $X$ to be the closure of the component
containing the start in
$
               Omega inter {s_i<2T quad(i in I)} .
$
The bounds on $A_0$ hold even on the closure by
(3), the first gap and the block definitions.
For $N$ take the window of positive directions.

#pagebreak()
= Choosing the reachable labels

On the boundary of this comparison with $w>0$
we are either on $partial Omega$ or at a point
of $Omega$ with some $s_j=2T$ on $P_0 inter V$.
In the second case
$
       sum_(i in.not P_0, i!=o)(s_i+C_5 L)<=U_(*)/10.         quad (17)
$
If a label in $P_0 inter V$ already had
$s_j>=2T$ at the real start, skip this comparison.
Then (17) holds there by the real bounds.
With no omitted label the exclusion $i!=o$
throughout means no exclusion.

At such a point of $Omega$ fix a set $Z$ as
follows. Take all vertices in $P_0 inter V$
with $s_i>=T$ there, and $o$ if it is a vertex.
Use the union of all their reachable sets,
including the vertices themselves. Thus
$
             abs(Z)<=4 b, quad Z subset.eq V .
$
The first group has at most three members by
(3) and the four-column bound. There is a
$j in Z inter P_0$ with $s_j>=2T$. We use the
same $Z$ for all later steps on this history.

Set $R$ equal to the left endpoint of the first
interval
$
          (n^(c l) R_0,n^(c(l+1))R_0), quad
                            1<=l<=4b+f+1
$
containing no depth $D_i$ on $Z union cal(D)$.
There is such a choice by cardinality. Put
$
 P={i:D_i<n^c R}, quad J=P inter (Z union cal(D)), \
             J_0=P inter Z, quad I=P inter (V without Z).
$
The previous retained set is contained in $P$.
Now $D_i<=R$ on $J$, and $F>=n^c R$. In
particular (9) holds and $s_i<=2R$ on $J$
by (3). No restriction to a small part of the
interval is made on $I$.

#pagebreak()
= Admission to the later comparisons

At this first point we have
$
                         s_i<T quad(i in I).                 quad (18)
$
For the old retained labels this follows by the
definition of $Z$. A newly retained $i in I$
cannot be $o$. By (17), $s_i<=U_(*)/10$ and
$D_i>=n^c R_0$, so $norm(W_i)<=e^(-2T)$.
If $s_i>=T$, (5) with the above $j$ gives
$j arrow.r i$, contradicting the definition
of $Z$. We check the switch budget below.

From now on keep $P,J,J_0,I$ fixed, omitting
$o$ only if previously omitted and still inactive.
Let $N$ be the tested inactive set as on page
seven. Use the functions $y_j$ of (7) and
$
                         y=max_(j in J_0) y_j .
$
These are continuous on the actual curve. Since
$N$ is contained in the list of (17), at the
first point we have
$
                    y>=2T-U_(*)/(10 M)>=1.8 T .
$
Throughout $overline(Omega)$ we have $y<=2R$.
The subtraction of $lambda/M$ allows one lower
test on $y$ to control the inactive denominators
over all comparisons. In particular there is no
loss of a constant factor in the allowed log
precision each time we use the #mt.

At a later launch with (18) and $y=y_0>=1.8T$
take
$
                  m=(1+10^(-6)) y_0 .
$
Use the second cutoff on page seventeen and
$a=T$. Use as $X$ the closure of the component
through the launch in
$
       Omega inter {y<m, quad s_i<T quad (i in I)} .
$
Again $norm(A_0)<=1/100$ on $X$, including the
ratios (7), since $y_j<=m$ on the closure.

#pagebreak()
= Progress and switch budget

At any boundary point of this step with $w>0$
we have $y>T$ by (16). Thus some $j in J_0$
has $s_j>T$. If $s_i=T$ on $I$, (5) gives an
edge from $j$ to $i$. This is impossible since
$Z$ is closed under outgoing edges. Hence (18)
holds. The point is on the field boundary or
is an admissible launch with $y=m$. The upper
bound $2R$ therefore gives a total number of
steps at most
$
   C(1+log(R/T))<=C' d ell,                                  quad (19)
$
including the preliminary comparison. If that
comparison suffices on its own the same final
bound holds. The numerical constant includes
the reciprocal of $log(1+10^(-6))$.

For the switches on $S$, the sign word starts
constant. On the positive set of each comparison,
the number of switches of its pointwise product with the
word at launch is at most $C B(h)$ by (8) and
page six. The switch count is subadditive
under pointwise multiplication. Thus for all
uses of (5) the total is at most half of (1)
by taking $C_2$ large. This argument applies
inductively along any positive history up to
its first possible violation. Indeed (19) up to
that point follows from progress at all previous
steps. None of the constants used to choose
$C_2$ depends on it. In particular the gap
length estimates only use the proposed bound
$b$ for the resulting graph.

For either choice of retained set the bounds
for its $R$ give $B_1<=C B$, using $log T<=T$.
The local cost $E_1$ is at most $C E_*$.
All comparisons have the same upper bound on
their cost even if their frames, launch points
and starting phases vary.

#pagebreak()
= A common finite list

We explain how to cover every possible positive
endpoint using at most $exp(C d ell E_*)$
windows, despite choosing the functions for
individual launches. Use windows with half-width
$pi/5$ on the whole list, with no exceptions.
At each use of the comparison the input on $N$
is the restriction of one such window containing
the launch. Initially take directions one.

Divide $arg G_i$ into 32 half-open equal sectors.
The sector words cost at most $n^C$ by the
arrangement argument on page ten of the #ct.
In one sector, the two possibilities for $v_i$
are in opposite angular intervals of length
$pi/32$. Thus a window and sector word determine
the sign word. Conversely a sector word with signs
specified gives a window by taking midpoints.

For $N$ use the uniform list on page nine. Any
exceptional labels in the #mt can be put in
windows by taking eight choices of direction
each, at polynomial cost for at most three
of them. Include both signs of $o$ if still
omitted, and all signs of $J$, at cost
$2^(4d+1)$ with the sector word. On $S,I$
use the relative bounds, now on both lists.
Given the incoming signs we need only specify
the first relative signs and at most $C(K_*+T)$
switching edges. This costs at most
$exp(C(K_*+T)ell)$ by listing the edges.

Thus over one incoming window we use at most
$exp(C E_*)$ outgoing windows. All choices of
the initial label $o$, the at most three vertices
starting $Z$, and the gap indices cost at most
$n^C$ more. The rotations in the products need
no encoding. The list for $N$ uses only the
sets, the input window and fixed upper bounds
in the surface estimates. In particular the
parameter $m$ in (7) need not be discretized.
Iterate using (19) to obtain the asserted list,
including the windows at earlier terminations.

#pagebreak()
= Exit probability

On $partial Omega$ take continuous data between
zero and one equal to one on the closed windows
in this final list and vanishing outside the
corresponding open half-plane packets. This is
possible by compactness since the windows have
angular slack. Let $a$ be the harmonic extension
to $Omega$. At every marked start
$
                            a(P)>=exp(-C d ell E_*).
$
Indeed use backward comparison. If at most $k$
steps remain, including the present one, at each
boundary point of its component where $w>0$ the
value of $a$ is at least $exp(-C(k-1) E_*)$ by
induction, or one at the field boundary.
Elsewhere $a>=0$. Thus by the maximum principle
$
                      a>=exp(-C(k-1) E_*) w
$
throughout the component. The functions being
compared are continuous on its closure. The
argument requires no smoothness of the internal
level boundaries. There is no compact component
without boundary since a compact complex curve
could only map constantly into the affine graph.
The launch bound on page nine proves the induction.

Integrate the boundary data using (4) and sum
over starts. The costs for probability and
windows are each at most $exp(C d ell E_*)$
in the resulting upper bound. The remaining
factor $(1+F)e^(C L)$ is absorbed by the choice
of $F$ on page eighteen. This proves (2).

The use of reachability is local to (18) and
the verification of progress. It permits a
fixed retained set after the first launch with
a deep monitored label. A bound uniform over
arbitrary strength depths without the graph
hypothesis remains open here.
