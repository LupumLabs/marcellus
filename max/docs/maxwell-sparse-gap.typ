#set document(title: "A sparse gap in Coulomb strengths")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let dg = link("maxwell-deep-gap.typ")[deep gap estimate]
#let pd = link("maxwell-projection-disks.typ")[projection disks]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair]
#let gm = link("maxwell-root-mass.typ")[root mass]
#let mt = link("maxwell-majority-transfer.typ")[majority transfer]
#let ps = link("maxwell-packet-surface.typ")[surface estimates]
#let wj = link("maxwell-weighted-jets.typ")[weighted jets]
#let jt = link("maxwell-jet-tiers.typ")[jet threshold]
#let gc = link("maxwell-green-levels.typ")[Green levels]
#let reg = link("../proofs/Max/Hypotheses/PolyMax/Splitting/Strength.lean")[strength regularization]
#let grad = math.nabla
#let tr = math.op("Tr")

= A sparse gap in the strengths

Place $n>=4$ distinct real sites $p_i$ in the unit ball in
three dimensions. Suppose each matrix of four distinct
columns among
$
             (1,p_i,norm(p_i)^2), quad (0,0,1)
$
has least singular value at least $e^(-L)$,
$L>=ell=log(n+2)$. Use real strengths $q_i$,
$max abs(q_i)=1$, and write
$
              D_i=-log abs(q_i), quad D_i=infinity
                       " when " q_i=0 .
$
We count the isolated off-site zeros of
$
                 F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3) .
$

*Result.* When $L=O(log n)$, there is an absolute $c$
such that it suffices for a subexponential count to have
$
 sharp {i:n^(2/3) log n<D_i<n^c R} =o(n/(log^7 n))
$
and no depths in $(R,n^c R)$, for some
$R>=n^(2/3) log n$ with $log R=o(n/(log^7 n))$.
Either side of the sparse interval can have linear size.
Arbitrarily small strengths beyond it are allowed.
There is no test on derivatives at the roots.

The #dg needs an empty interval beginning at a
useful strength depth. We can now carry intermediate
charges in the field on the whole interval, even across
many consecutive scales. Their number enters the
logarithm of an area bound. Their maximum depth enters
that logarithm only through its own logarithm.

We give a paper proof and the quantitative bound next.

#pagebreak()
= The estimate

Choose $L<=H<=R$. Divide the labels into three sets
$S,I,U$ with $abs(S)=a>=1$, $abs(I)=b$, and put
$m=a+b$. Given a sufficiently large absolute constant
$c$, require
$
 D_i<=H quad (i in S), quad
 D_i<=R quad (i in I), quad
 D_i>=n^c R quad (i in U).                                     quad (1)
$
We take a maximizing label in $S$.
Set
$
 B_0=a^(2/3)L+H+b+log R , \
          E_0=(B_0+L sqrt(n ell B_0))ell^2 .
$

*Theorem.* At most $exp(C E_0)$ isolated zeros
occur, with an absolute $C$. In particular, for
$L=O(ell)$ and $H=n^(2/3) ell$, it suffices that
$b+log R=o(n/ell^7)$ for $E_0=o(n)$.
The assertion on page one follows using
$H=n^(2/3) log n$. With $b+log R=O(n^(2/3) ell)$
the bound is $exp(O(n^(5/6) ell^4))$.

The gain concerns the case $R$ much larger than
$H$. For example with $L=A ell$ for fixed $A$ we
can take $floor(n^(2/3))$ intermediate depths starting
at $n^(2/3) ell$, multiplying by $n$ at each step.
Use the last depth as $R$, a first group of order $n$
at depth zero, and all remaining depths above
$n^c R$. Then $log R=O(n^(2/3) ell)$.
No cut between successive intermediate depths
gives the large power of $n$ in the #dg.
In that argument the cut after all of them
would cost $R$ itself.

#pagebreak()
= Two size bounds on the same graph

Reorder with $S$ first, then $I$, and $abs(q_1)=1$.
Write $P=S union I$. Start with nonzero strengths,
affinely spanning sites and the generic data of
the #dg. With bilinear dot product and Hermitian
norms use the actual lifts
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
           sum_i a_i frac(x-p_i,r_i^3)=0, \
                    1/(2n)<abs(a_i/q_i)<2n .
$
Put
$
 z=(x-p_1)/r_1^2, quad v_i=r_i/r_1, quad b_i=p_i-p_1 , \
 G_i=1-2b_i dot z+norm(b_i)^2 z dot z, quad d_i=z-(z dot z)b_i .
$
On the *retained graph* keep $Z=(z,v_2,...,v_m)$ with
$v_i^2=G_i!=0$ for $i in P$, $v_1=1$.
Use the cutoff
$
 A_0=(z/R_0, (e^(-C_1 H)/G_i)_(i in S),
                  (e^(-C_1 R)/G_i)_(i in I)), quad R_0=e^(C_0 L).
$
For large absolute constants first $C_0$, then $C_1$,
$norm(A_0)<=1/100$ on all actual lifts, by the
individual estimates (5) of the #jt.

On $norm(A_0)<=3$ all $abs(G_i)<=exp(C L)$ and at
most three $abs(G_i)$ are below $exp(-C_2 L)$, with
a suitable fixed $C_2$. This uses the four-column
condition as on page four of the #wj. Local branch
radii $exp(-C R)$ suffice, with size and derivative
bounds $exp(C R)$ there through order two for
$A_0,Z,G_i$ and the retained field
$
                     f=sum_(i in P) q_i d_i/v_i^3 .
$
We reserve this larger cost for precision estimates.

#pagebreak()
= Selecting signs on fewer labels

Only on $S$ take the low-crossing cyclic order
of the #wj, with successor $i'$. Use
$
 W=product_(i in S)
       (abs(frac(1+v_i/v_(i'),2))^2+n^(-4))^(1/2) .
$
At fixed $z$ on $norm(A_0)<=3$,
$
 log W<=C B_0, quad sum_("signs on " P) W^2<=exp(C B_0).
                                                               quad (2)
$
Indeed the order on $S$ crosses any threshold
on the $abs(G_i)$ at most $C a^(2/3)$ times.
Integrate thresholds of $log abs(G_i)$ in the
range $[-C_2 L,C L]$. The remaining at most three
depths on $S$ cost $O(H)$ each. Thus the total
variation of $log abs(v_i)$ on the cycle is at
most $C(a^(2/3)L+H)$. Now apply the edge sum
on page four of the #wj and include $2^b$ choices
on $I$. One label on the cycle is allowed, in
which case its edge factor is constant. On the
positive lifts $W>=1$ by the geometric mean.
The gradient of $log W$ in the $z$ coordinates
costs at most $exp(C H)$.

On generic actual fibers with the retained strengths
at their original values, the first average of page
three of the #dg now gives
$
                 tr W^2<=2^(n-m) exp(C B_0).                  quad (3)
$
Indeed the trace sums over at most $C n^3 2^n$
lifts, and the mean over the $m$ simultaneous
strength and radical sign changes costs
$2^(-m) exp(C B_0)$ by (2). The annulus comparison
applies since $W^2$ is the squared norm of a
holomorphic vector, bounded on the whole actual
box. The anchor sign has at most a factor two
cost. If $m=n$, this already suffices.

#pagebreak()
= An area estimate with deep denominators

On this graph use the two equations $g$ of the
#tp. In a real orthonormal frame $z=(y_1,y_2,t)$
they are polynomial combinations of the entries of
one of the lists
$
                     f, quad (G_o^2 f,d_o times f)            quad (4)
$
for an omitted $o in U$ in the second case.
Their multipliers have degree at most $n^C$ and
coefficients bounded by one. Use $T>=n+R$
sufficiently large to dominate the precision
bounds in the #pd, specified below. Perturb $g$
by small affine functions of $z$ of size at most
$exp(-T)$ on the working charts, obtaining
$h=(h_1,h_2)$. Write $cal(C)$ for its zero curve.

*Area lemma.* We can make the choice of pages
six and seven of the #pd, with that note's
perturbation parameter equal to $T$, so that for
$B>=B_0$ on
$
        cal(R)={Z in cal(C):norm(A_0)<=2, W>=exp(-B)}
$
the following holds.
$
   integral_(cal(R)) (norm(grad Z)^2 +norm(grad A_0)^2
          +sum_(j=1)^n norm(grad G_j)^2 )<=exp(C(B+log T)).
                                                               quad (5)
$
Use conformally invariant Dirichlet integrals.
The key issue is that a mesh at the branch
radius $exp(-C R)$ may have more than
$exp(C B)$ boxes. Also the slopes of some
$v_i$ may themselves cost $exp(C R)$.
We will take a much coarser mesh, leave a few
radicals as exact variables, and estimate all
the derivatives by a single choice of projection
at each point.

#pagebreak()
= The mesh and the choice of projection

Choose the perturbation with smooth curve,
no vertical components in $t$, and
$
                 norm(dif h_1 and dif h_2)>=exp(-C T)         quad (6)
$
throughout $norm(A_0)<=2$ on the curve, using
local $z$ coordinates. The proof of (7) in the
#pd uses branch radii, derivative bounds and a net
on the entire graph. For these take $R$ in place
of the former $H$. The additional block in $A_0$
uses at most the same log costs and the net still
costs at most $epsilon^(-6) exp(C T)$ at that
proof's mesh $epsilon exp(-C T)$. Here $T$ may
be required to exceed $n^C(R+L)$, so the upper
bounds through two derivatives for $h$ are
$exp(C T)$. This proves (6) by the same density
and union bounds.

Make boxes of diameter $exp(-C_3 H)$ in $z$,
at cost $exp(C H)$. For each occupied box take
one representative in $cal(R)$. Declare exceptional
the labels
$
         J={i in I:abs(G_i)<exp(-C_2 L)
                           " at the representative"} .
$
There are at most three. All other retained
branches continue to a ball about the representative
containing the box in its concentric quarter.
Indeed $abs(G_i)>=e^(-C_1 H)/2$ on $S$ there
at the center. We can take the ball of radius
$exp(-C_4 H)$ for a suitable fixed $C_4$ before
choosing $C_3$.

Classify the occupied points by choices of these
continued branches. At the representative every
choice so used has $W>=e^(-B)/2$, by the derivative
bound on the $S$ branches. The $S$ inequalities
for the bound hold along the short segments with
a fixed constant slack, independently of $J$.
Thus (2) gives at most $exp(C B)$ choices per box.

#pagebreak()
= Slicing by the largest derivative

On the model curve form the list of scalar
coordinates
$
                       cal(D)=(Z,A_0,(G_j)_(j<=n)).
$
Each is bounded in modulus by $exp(C L)$ at
the selected points. For every smooth point
there, choose $d in cal(D)$ maximizing
$abs(dif d(tau))$ with $tau$ a Hermitian unit
tangent in $z$ coordinates, breaking ties by
position in the list. Its modulus is at least
$1/sqrt(3)$ by the three $z$ coordinates, and the
choice is independent of the unit tangent.

Fix the box, branch choices, selected $d$ and
a fiber $d=w$. In local $z$ coordinates each assigned
point solves
$
                 h_1=h_2=0, quad d=w .                        quad (7)
$
Its complex Jacobian determinant has modulus at
least $exp(-C T)$. Indeed this modulus is
$norm(dif h_1 and dif h_2) abs(dif d(tau))$ by
a unitary basis with last vector $tau$.
On a ball of radius $exp(-C R)$ about each such
point the derivatives through order two cost
$exp(C T)$, decreasing the radius by an absolute
factor in the exponent if needed.

Now keep $v_i$ for $i in J$ as additional complex
variables. Append $v_i^2-G_i=0$ to (7).
This multiplies the determinant in modulus by
$product_(i in J) 2 abs(v_i)$, by eliminating the
additional variables in the derivative. Clear the
exceptional denominators of each original row by
the product $product_(i in J) v_i^3$ for the first
two rows and $product_(i in J) G_i$ for the last.
The factors have modulus at least $exp(-C R)$
at all assigned points by the cutoff. Derivatives
of each factor are multiplied by a vanishing row
at those points. The determinant therefore still
has modulus at least $exp(-C T)$.

#pagebreak()
= A polynomial bound on the fiber

The enlarged system in at most six variables is
polynomial in $v_i$, $i in J$, and holomorphic
in $z$ on the common ball on page six. All terms
using other radicals have the chosen branches.
This includes the row for $d$, even if it contains
a reciprocal from $A_0$ or one of the radicals.
Use a polydisk in the added variables with radii
$exp(C L)$ centered at zero and containing the
assigned values in its concentric quarter.
On the product the equations have modulus at most
$exp(C T)$ by their formulas. Here $abs(w)<=exp(C L)$
when the fiber contributes.

Each assigned point has inverse derivative norm
at most $exp(C T)$ by cofactors and Cauchy.
Take balls about them of radius $exp(-C_5 T)$
in the enlarged space. For large $C_5$ they are
disjoint. On twice such a ball, after multiplying
by the inverse at the center, the derivative differs
from identity by at most $1/4$. This uses Cauchy
through order two inside the product and excludes
a second assigned point there. Points in these
coordinates determine the entire lift because
the other branches have been specified.

On the concentric half of the product use Taylor
polynomials at its center of degree $ceil(C_6 T)$.
We can make the errors through order one at most
$exp(-C_7 T)$ with any desired fixed $C_7$, choosing
$C_6$ last. Use the geometric series on radial
disks out to the concentric three-quarter product,
then Cauchy on its interior. With $C_7$ large
each ball gives a distinct regular zero of this
same polynomial system by contraction with the
old inverse. Indeed on the ball the normalized
derivative error from identity is below $1/2$ and
the center error below half the radius. Bézout
bounds their number by $(C T)^6$.

#pagebreak()
= Area and disks

Thus the assigned count on every fiber of one
$d$ is at most $exp(C B)(C T)^6$, including the
boxes and continued branches. On that part of
the curve the integrand of (5) is bounded by
$C n$ times the area density of $d$. This follows
by the choice of $d$, since each conformal energy
density is twice the corresponding area density.
The range disks have area $exp(O(L))$. Sum the
area formula over the $O(n)$ choices of $d$ to
obtain (5). In particular a high slope of a
retained radical costs no additional exponential
factor.

We will need the other conclusion of the #pd
as well. Use a common log bound $A$ for the
cylinder estimates of the #tp after applying
that result, with $A>=n+R$. In pages ten through
seventeen of the #pd take $R$ for the old $H$
in the local estimates. Those pages require
only the following.

+ The total degrees after clearing the $m-1$
  retained radicals are polynomial in $n$
  per equation, apart from the list of quadratics.
  The chosen affine perturbation leaves this true.
  The entire model has degree at most $exp(C A)$,
  and the same bound is allowed for marks of
  projection values.
+ Each $Z$ coordinate on $norm(A_0)<=5/2$ is
  bounded by $exp(C R)$, and the local branch
  derivatives are bounded by $exp(C R)$. The
  cylinders have log radii and inverse costs
  bounded by $A$, enlarging $A$ as needed.

Consequently the disks there work with identical
regular and terminal estimates, including (6)
of that result. The large mesh costs involving
$A$ enter the disk count. They do not enter (5).

#pagebreak()
= The real launches and precision

Assume $m<n$. Freeze the strengths on $P$ to
their original values. Use the #dg, pages five
through nine, with $R$ for its $H$ in all
precision estimates and the present $W$ in the
cutoff. We give the details of these substitutions.

Use (4), testing all the $G_j$ for $j in U$
except $G_o$ in the second case. Take the orders
and vector of minors $chi$ of page five of the
#dg, with its $m$ equal to $abs(P)$.
At each real positive start some list and
frame satisfy
$
        norm(chi)>=e^(-M), quad abs(G_j)>=e^(-M)
                       quad "for tested" j ,                  quad (8)
$
where $M=n^C (R+L)$. There are only polynomially
many choices of frame and list. Here are the
reasons this cost suffices even for very large $R$.

+ Use the null line interpolation on pages six and
  seven of the #wj with *every* retained charge
  included. A coefficient of the field through
  order $2m+1$ is at least $exp(-C(m+10)L)$.
  The interpolation uses only upper bounds on
  the reciprocal slopes and the anchor term.
+ Pages eight through ten there then use the
  branch radii and jet upper bounds at precision
  $R$, yielding the minor at log cost
  $O((m+10)^32 R)$. The real start has at most one
  $G_o$ below $exp(-C L)$, by the separation of
  the inverted sites. Use the second list if
  this happens in $U$ below the smaller threshold
  on page six of the #dg.

The arguments use no upper restriction on $R$.
Increase the fixed power in $M$ to include the
bounds $exp(M)$ for the vector and its first
derivatives and the $G_j$ on $norm(A_0)<=3$.

#pagebreak()
= Keeping the two costs separate

Take large enough absolute constants in
$
   B=10^5(1+C_8)B_0, quad U_0=10^5(n+2) M ,
$
so that $W e^(-C_8 B_0)<=1$ by (2).
Use the cutoff
$
 Gamma=e^(-M) norm(chi)
         product_(j " tested") (e^(-M) abs(G_j))
                      (W e^(-C_8 B_0))^(U_0/B) .              quad (9)
$
The final power occurs only once. On $norm(A_0)<3$
the cutoff is at most one and its log is
plurisubharmonic. By (8) and $W>=1$ it is at least
$exp(-U_0/1000)$ at the corresponding real starts.
On the compact set
$
         cal(T)={norm(A_0)<=5/2, Gamma>=e^(-U_0/5)}
$
we have
$
   norm(chi)>=e^(-U_0/5), quad W>=e^(-B/5), quad
                abs(G_j)>=Gamma quad "for tested" j .
$
Compactness here uses all retained denominators
in $A_0$. The Lipschitz and chart costs of page
seven of the #dg have logarithms at most
$n^C (R+L)$, by the derivative bounds above,
the norm inequality and $U_0/B>=1$.

Choose $g$ by the #tp on $cal(T)$. The order
parameter there is polynomial in $n$. The log
cost of choosing all the original charts, even
using a mesh of size $exp(-C R)$ and all retained
signs, is $O(n+R)$. One minor has modulus at
least $exp(-U_0)$ by the size of the vector.
We can thus take $A<=n^C(R+L)$ on page nine,
enlarged to include the log costs of the #gm,
the #mt and the bound $A>=U_0+K+10$ below.

#pagebreak()
= The fixed pair and actual solutions

Use $2<=K<=n^C$ bounding the transverse degrees,
the one-variable counts and the inverse exponent
of the #tp. In that result these bounds are
polynomial in the order parameter alone. In
particular no power of $R$ occurs in $K$. Put
$
 Q=1+log K, quad J=ceil(frac(log(10K),log(1.005))), \
            P_s=1000^s P_0 quad (0<=s<=J) .
$
Take $P_0=K^C A$ as in the #ps and use pages
five through nine above for a single perturbed
pair $h$ at precision
$
          T=1000 K P_J <= n^C (R+L) .                        quad (10)
$
Enlarge the earlier $A$ first for the lower bounds
on $T$. This still allows (10). All these choices
precede the required power $c$ in (1).

At any actual solution projecting to $cal(T)$,
the list (4) has norm at most
$
                        exp(C(U_0+L)-n^c R) .
$
Indeed $abs(a_j)<=2n exp(-n^c R)$ on $U$,
the tested denominators satisfy (9)'s lower
bounds and at the omitted label the cross
product kills its term while $G_o^2/v_o^3=v_o$.
The multipliers in $g$ cost at most $exp(A)$.
Thus for sufficiently large $c$ we have
$norm(h)<=2 e^(-T)$ by (10). In the same
transverse rectangle and $t$ fiber the model
has a root at distance at most
$
                       (2e^(A-T))^(1/K)<=e^(-40 P_J)
$
by the inverse bound on page four of the #tp.
This is the proximity condition of the #mt.
It holds for every choice of actual strengths
on $U$ in the box, with the same model.

#pagebreak()
= Sign transport and the count

Apply the #gm and #mt with the errors of
page ten of the #dg. The two surface inputs
of the #ps hold with
$
      B_1=B+log T=O(B_0), quad log P_J<=B_1, \
       E=C (B_1+L sqrt(n Q B_1))ell .
$
Indeed in the #ps the local branch estimates,
including separation of distinct signs at a
point, use $R$ in place of the old $H$, covered
by $A$. The disk estimates hold by page nine
above. The only use of selected area on page ten
there is (5), with derivative costs $exp(C L)$
for the vector formed from $z$. The remaining
terms use the disk and fiber counts at most
$exp(P_s/10)$ each. The cutoff on weak labels
for the #gc still uses $C L$ by the four-column
estimate, independently of $R$. These give (2)
of the #ps with $Q=O(ell)$, as displayed.

For the input directions all one the #mt therefore
gives a continuous nonnegative weight, subharmonic
on actual solution branches in the $U$ strengths.
It is at least one at the corresponding real
starts, and its sum under the sign changes on
$U$ is at most $exp(C E Q)$. On its support
$Gamma>=exp(-U_0/10)$, hence $W>=exp(-B/10)$.
Summing over frames and lists gives a weight
$V$ covering all physical starts with
$
                sum_("signs on " U) V <= exp(C E_0) W^2 .
$
The right side uses only the retained graph.
Divide by $2^(n-m)$ and sum over actual lifts.
By (3) the resulting sign average of the trace
is at most $exp(C E_0)$. The half-annulus
comparison in the $U$ strengths, exactly as on
page four of the #dg, gives this bound with
an enlarged constant for the trace at the
original strengths. This proves the generic case.

#pagebreak()
= Arbitrary arrays and the remaining interval

Take any finite sample of isolated zeros at
the original data. Use #reg in disjoint small
neighborhoods. Its separation and noncollinearity
hypotheses follow from the four-column assumption.
This gives at least the sample count in regular
zeros for arbitrarily close strengths. They persist
under small changes of the data. We can thus use
generic nonzero strengths and affinely spanning
sites. As on page eleven of the #dg, allow a
slight contraction into the unit ball and
normalize again.

For sufficiently small changes a new maximizing
label was an original maximizer, hence lies in
$S union I$. If it lies in $I$, swap it with the old
anchor before reordering. The former anchor still
meets the bound on $I$ with slack. Use $2L,2H,2R$
throughout and choose the power in (1) for the
original statement at least two larger than in the
generic proof. Then the inequalities still hold
throughout a sufficiently small perturbation,
including at vanishing strengths. This proves
the theorem.

= A test without a prescribed empty interval

For an integer $r>=1$ suppose
$
           sharp {i:H<D_i<H n^(c r)} < r .                  quad (11)
$
The theorem holds with $B_0$ replaced by
$
                B_r=n^(2/3)L+H+r ell .
$
Indeed one of the $r$ open intervals with successive
endpoints $H n^(c j)$, $0<=j<=r$, is empty.
Take its left endpoint as $R$, the labels through
depth $H$ as $S$, those with $H<D_i<=R$ as $I$,
and the rest as $U$. Then $b<r$ and
$log R<=log H+c r ell$, as required. The use of
open intervals handles equality at every endpoint.

#pagebreak()
= Consequences for the distribution of strengths

Suppose $L=O(ell)$ and $H=n^(2/3) ell$.

+ If (11) holds with $r=ceil(n^(2/3))$, the
  bound is $exp(O(n^(5/6) ell^4))$. This includes
  any number of charges with depths at least
  $H n^(c r)$ and arbitrary distribution above
  that point.
+ If (11) holds with $r=o(n/ell^8)$, we have a
  subexponential upper bound. Indeed
  $B_r=o(n/ell^7)$ as on page two.
+ For fixed $epsilon>0$, if the count reaches
  $exp(epsilon n)$ at large $n$, order the depths
  strictly above $H$ as $d_1<=d_2<=dots$ with
  repetitions. For *every*
  $1<=r<=c_epsilon n/ell^8$ the list has at least
  $r$ finite entries and
  $
                         d_r<H n^(c r).
  $
  Here $c_epsilon>0$ is sufficiently small in
  terms of $epsilon$ and the constant in $L=O(ell)$.
  In fact, (11) at even one of these indices would
  give an exponent at most
  $O(n^(5/6) ell^4+(c_epsilon+sqrt(c_epsilon)) n)$.
  Choose $c_epsilon$ first, then $n$.

This last necessary condition concerns the whole
array, independently of the jet sizes or separations
of its roots. The #jt puts a separate restriction
on the field derivatives at most of the roots in
such an array. Neither estimate settles the case of
two linear groups at depths zero and $n log n$ with
a very flat field at the roots. The unrestricted
subexponential bound remains open.
