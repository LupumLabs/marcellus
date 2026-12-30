#set document(title: "A global parameter for a missing moment row")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.70in), numbering: "1")
#set text(size: 15pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 10pt)
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let mo = link("maxwell-projective-moments.typ")[the full moment note]
#let tu = link("maxwell-projective-turns.typ")[the fiber and turn estimates]
#let ord = math.op("ord")
#let av = math.op("Avg")
#let re = math.op("Re")
#let im = math.op("Im")
#let disc = math.op("disc")
#let ii = math.upright("i")

= A global parameter for a missing row

Fix $d=2a>=2$, $n>=d$, distinct increasing real nodes
$t_1,...,t_n$, nonzero real strengths $c_j$ and
$alpha>=1$. For a real monic polynomial
$
       Q=T^d+A T^(d-1)+ sum_(k=0)^(d-2)x_k T^k
$
positive at the nodes write
$
  nu_j=frac(c_j,Q(t_j)^alpha), quad M_k=sum_j nu_j t_j^k, \
  s=M_(d-1), quad D(T)=product_(j)(T-t_j), quad
           frac(N(T),D(T))=sum_j frac(nu_j,T-t_j).
$
Let $Gamma$ be the locus where $M_0=...=M_(d-2)=0$
and $Q$ is strictly positive on the whole line. We
study it using the remaining moment $s$.

*Results.*

+ Without size, spacing or genericity assumptions,
  $Gamma$ is a union of $O(n^(a+1))$ smooth arcs and
  points. The parameter $s$ increases along each arc
  after a choice of orientation. An endpoint on the
  boundary of positivity can have any number of
  simultaneous real double roots or higher collisions.
+ At $alpha=3/2$, under polynomial bounds on node
  sizes, inverse gaps and relative strengths, there is
  also polynomial control in complex neighborhoods.
  We bound the number of sheets over *every* complex
  $s$ and the total ramification seen with a bounded
  number of sign changes of the radicals.
+ We give a second necessary resonance for flat
  components of $A$, and explain a limitation of
  regularizing sign tests at their contacts.

#pagebreak()
= The real arc theorem

Write $V$ for the number of sign changes in the list
$c$, $w=floor(V/2)$ and $w_+=floor((V+1)/2)$.

*Theorem 1.* Each real value of $s$ has at most
$binom(w_+,a)$ preimages on $Gamma$. Delete all $Q$
with a common root with $N$, at most $a binom(w,a)$
points. The remainder is a disjoint union of at most
$
      (2n+3)(n-1)^a+binom(w_+,a)                           quad (1)
$
connected real analytic curves. Each is mapped
diffeomorphically by $s$ to a bounded open interval.

The theorem allows repeated nonreal roots of $Q$
throughout. It applies also to real exponents outside
the algebraic setting. A bound for the number of turns
of $A$ does not follow simply from (1). In particular
$A$ can even be constant on an arc.

The proof uses #mo and the common-root estimate in
#tu. The main additional count is on the boundary.
Mark one real double root. One must use an ordered
*complex* slot there. This makes all local degrees
positive, irrespective of the crossing sign on the real
axis. We also need the local degrees when several real
branches of $Gamma$ end at the same boundary point.

The final sections work with the full complex curve
for the Coulomb exponent. The restrictions on parameter
sizes used for the complex counts will start only there.
The arguments below are on paper, with links to related
Lean results.

#pagebreak()
= Putting a node at infinity

To prescribe $s=s_0$, augment the original nodes by the
point at infinity with coefficient $-s_0$. This expresses
the equations as full moments of degree below $d$ on
the projective line. Explicitly, test any polynomial $P$
of degree less than $d$ by
$
           sum_j nu_j P(t_j) -s_0 [T^(d-1)]P=0 .              quad (2)
$
Choose a real $v<t_1$, and put $z=(T-v)^(-1)$. Then
$
       R(z)=frac(z^d Q(v+1\/z),Q(v))
$
is monic of degree $d$, strictly positive, with
$R(0)=1\/Q(v)$. For the tests use
$P(T)=(T-v)^(d-1) P_*((T-v)^(-1))$. After multiplying
by $Q(v)^alpha$, (2) is exactly the full system on
$R$ at nodes $(t_j-v)^(-1)$ and zero with coefficients
$
            c_(j)(t_j-v)^(d-1-d alpha), quad -s_0 .
$
Drop the new node if $s_0=0$. This reversal and
possible new endpoint give at most $V+1$ sign
changes. The transform is injective by its value
at zero and the substitution formula. The full
moment theorem now gives the desired bound.

Also $deg N<=n-d$ with $[T^(n-d)]N=s$. Differentiating
at the nodes in the linearized equations gives
$
                alpha N dot(Q)+Q dot(N)=dot(s) D .             quad (3)
$
Indeed the left side vanishes at the nodes and has
degree at most $n$. When $Q,N$ are coprime this makes
$dot(s)$ injective on the kernel of the $d-1$ rows.
Thus the kernel has dimension one and $s$ is a regular
local parameter.

Conversely, a nonconstant $G=gcd(Q,N)$ has degree
at least two on $Gamma$. For $deg P<deg G$, take
$dot(Q)=P Q\/G$ and $dot(N)=-alpha P N\/G$. The latter
has the differentiated node values and degree below
$n-d$, giving the linearized equations by interpolation.
Thus a common root on $Gamma$ forces rank loss.

#pagebreak()
= The ordered degree input

Use $a$ complex root slots $z_i$ avoiding all nodes,
powers $lambda_i>=0$ and fixed nonzero real
coefficients $b_j$. With the weights frozen at a tuple,
write
$
 W_j=b_j product_i abs(t_j-z_i)^(-lambda_i), quad
                f(T)=sum_j frac(W_j,T-t_j).
$
Require $f(z_i)=0$ for every slot. At a solution write
$l_i=ord_(z_i) f$. The facts we need are these.

+ Every solution is isolated with local real degree
  $product_i l_i$ using complex orientations.
+ The sum of these degrees over finite root tuples
  is at most $(n-1)^a$, including tuples with any
  real or conjugate coincidences.

Indeed this is the unrestricted ordered system of
#mo, with the affine forms written $t-z_i$ instead of
normalizing at the first node. This changes each row
by a nonvanishing complex factor locally and makes a
holomorphic change of coordinates. Freezing the
weights gives the same orders. The local degree follows
from #link(pm+"Projective/Isolation.lean")[uniform isolation]
and #link(pm+"Projective/Split.lean")[splitting]. For the
total degree one includes constant forms as well, and
deforms the powers to zero. At zero powers a row in
the normalized chart has numerator of degree $n-1$,
with leading coefficient nonzero by the first node.
All local degrees are positive.

Locally we can include an infinity node of weight $b_*$
as well by replacing $f$ by $f-b_*$, since the forms
$t-z_i$ take value one there. This follows also from
a real projective substitution moving all nodes to
finite points, as detailed next.

#pagebreak()
= Local order on a prescribed level

For the claim with infinity, use $v$ as before, avoiding
the finitely many slots in question. In the new variable
$Z=(T-v)^(-1)$ the transformed forms are
$1+(v-z_i)Z$. At $Z_j=(t_j-v)^(-1)$ their values are
$(t_j-z_i)\/(t_j-v)$, and at zero their values are one.
Choosing finite coefficients
$b_j (t_j-v)^(-1-sum_i lambda_i)$ and the new coefficient
$b_*$ gives precisely the row
$
             sum_j frac(W_j,t_j-z_i)+b_* .
$
The same transformation, with the weights held fixed,
compares the orders. At $b_*=0$ we can omit that node
for the degree calculation and still vary its coefficient
near zero on this local chart.

Now take a monic $Q>=0$ on the real line with positive
node evaluations and the $d-1$ moment equations. Order
its roots by listing upper roots with multiplicity and
real roots with *half* multiplicity. This takes $a$ slots.
With powers $2(alpha-1)$ and coefficients $c_j$ we get
$W_j=nu_j Q(t_j)$. Thus
$
             f(T)+s=frac(Q(T)N(T),D(T)).                     quad (4)
$
Indeed the difference quotient of $Q$ has degree $d-1$
as a polynomial of the sampled node, with leading
coefficient one. This gives exactly the term $s$.

Let $k_v=ord_v Q + ord_v N$ for each listed value $v$
and set
$
                   L(Q)=product_(i=1)^a k_(z_i) .
$
This is the local degree for the infinity weight $-s$,
as all slots avoid the nodes. In particular it bounds
the number of nearby polynomials at a nearby level,
by conservation of local degree as explained below.

#pagebreak()
= The boundary count

Let $cal(B)$ consist of all such nonnegative solutions
with a real root. Choose one real root $u$ per $Q$ in
$cal(B)$, and place one copy of $u$ first. Put
$
 b_j=c_j op("sgn")(t_j-u), quad
 lambda_1=2(alpha-1)+1, quad
 lambda_i=2(alpha-1) quad(i>1).
$
We have *no* infinity node in this system. The frozen
weights now equal $nu_j Q(t_j)\/(t_j-u)$. Since
$Q(T)\/(T-u)$ has degree $d-1$, its difference quotient
is killed by the known rows. Therefore
$
            f(T)=frac(Q(T)N(T),(T-u)D(T)).
$
In particular $u$ is still a root. When its multiplicity
in $Q$ is $2m$, the local degree at this tuple is
$
         L(Q) (1-1\/k_u)^m >= L(Q)\/2 ,
$
since $k_u>=2m$. Other collisions cost nothing extra.

There are $n$ cuts up to simultaneous sign, since the
two outside intervals give opposite lists. Within a cut
the system is fixed and the tuple recovers $Q$ and $u$.
Thus
$
                sum_(Q in cal(B)) L(Q)<=2n(n-1)^a .       quad (5)
$
One can first use any finite sample. In fact the
#link(pm+"Projective/Boundary.lean")[Lean boundary theorem]
counts every marked pair $(Q,u)$ with its full product
of marked row orders, with budget $n(n-1)^a$.
The factor two in (5) pays only for restoring the
one subtracted row order in each copy of the mark.

#pagebreak()
= The other endpoint degrees

Let $cal(C)$ consist of all points of $Gamma$ with a
common root with $N$. For each choose a common upper
root $u$ and place it first. Use powers $2(alpha-1)$,
adding two to the first, and coefficients $c_j$.
As in #tu the frozen row is
$
             f(T)=frac(Q(T)N(T),(T-u)(T-overline(u))D(T)).
$
The degree at this tuple is $L(Q)(1-1\/k_u)^m$, now
with $m=ord_u Q$ and $k_u>=m+1$. This is at least
$L(Q)\/exp(1)$. Hence
$
                  sum_(Q in cal(C)) L(Q)<=3(n-1)^a.           quad (6)
$
We use this slightly larger budget to control local
branches, retaining the sharper marked bound for the
number of points.

For a fixed $Q_*$ in either endpoint set take a small
isolating ball around the chosen tuple for (4) with
infinity weight $-s_*$, $s_*=s(Q_*)$. For all real $s$
sufficiently close the total degree inside is $L(Q_*)$.
At each new solution in the ball the local degree is
again positive, including when the added coefficient
is zero. These assertions follow by the ordered degree
input, since the equations vary continuously with the
coefficient and the ball avoids the nodes.

Every nearby strictly positive polynomial with this
value of $s$ supplies at least one solution there.
Indeed the upper roots can be ordered to tend to the
chosen list by continuity of the multiset. Near a
real root exactly half of the nearby roots are upper,
since the others are their conjugates. Different
polynomials yield different tuples. This proves the
local assertion following (4).

#pagebreak()
= Ends of a real component

The set $Gamma without cal(C)$ is a smooth one-dimensional
manifold, with $s$ a regular parameter. On each connected
component it is one-to-one onto an open interval.
For instance the unique tangent vector with $dif s=1$
generates open integral curves, hence a single maximal
trajectory on each component, with $s$ increasing at
unit speed.

Put $S$ equal to the largest absolute coefficient of
$Q$, including one. On $Gamma$ there is a fixed positive
lower bound for all $Q(t_i)\/S$ for the given data.
Otherwise take a sequence with the minimum tending to
zero and pass to a coefficient limit of $Q\/S$. Multiply
the moment equations by the smallest evaluation raised
to $alpha$. Passing to a subsequence gives a nontrivial
linear dependence of the columns
$
                    V_i=(1,t_i,...,t_i^(d-2))^top
$
supported on the zeros of the limiting polynomial.
This needs $d$ distinct roots. But a nonzero nonnegative
polynomial of degree at most $d$ can have at most $d\/2$
distinct real roots.

Thus $s$ is bounded, and $s$ tends to zero along every
sequence escaping to coefficient infinity. At a finite
coefficient limit the equations and positivity at the
nodes persist and the limit polynomial is nonnegative.
At an end this limit must lie in $cal(B) union cal(C)$,
since the local parameter would otherwise continue.
For a nonzero endpoint value the coefficients stay
bounded there. The cluster set is connected, being
an intersection of nested compact connected closures,
and it lies in the finite set just described. Thus
there is a single limiting polynomial.

#pagebreak()
= Counting the ends

Use any finite sample of components. For an end whose
value $s_*$ is nonzero, record its limiting polynomial
and the side of approach to $s_*$. All sampled ends with
a common record can be tested at one nearby parameter
value on that side. These give distinct polynomials
near that limit, so their number is at most $L(Q_*)$.

For the ends at zero, whether bounded or unbounded in
coefficients, test all sampled ends on the same side at
one common value close to zero. This costs at most
$binom(w_+,a)$ for each side by the infinity-node count.
Every component has two ends, so (5) and (6) prove (1).

In particular, the phenomena that obstruct a count of
a fixed $A$ by this argument are internal to the arcs.
For a prescribed value $A_*$ the number of isolated
points on the positive locus is at most
$
 a binom(w,a)+(2n+3)(n-1)^a+binom(w_+,a)
$
plus the number of turns, counted without multiplicity.
Indeed use Rolle on each nonconstant arc and count the
deleted common-root points separately. A constant arc
contributes no isolated points in its interior.

One can also read off a bounded variation statement along
the arcs. For every real nonnode $v$ the phase
$Q(v)^alpha N(v)\/D(v)$ has derivative $Q(v)^(alpha-1)$
in $s$ by (3). Thus its truncation to $[-1,1]$ has total
variation at most twice (1), summed over the arcs.
The same holds for every fixed increasing function of
the phase with range in $[-1,1]$. The coefficient $A$
itself need not be monotone, as the quartic example
in #tu shows.

#pagebreak()
= The entire complex curve

Set $alpha=3/2$. For the complex statements take any
nonzero complex strengths $c_j$. Use monic complex
polynomials, all choices $r_j^2=Q(t_j)!=0$, and
$
     nu_j=frac(c_j,r_j^3), quad F=sum_j nu_j V_j, quad
     s=sum_j nu_j t_j^(d-1).
$
Write $cal(X)$ for the curve $F=0$ in these variables.
Its compact normalization means the disjoint union of the
smooth compact models of the irreducible components, with
the coordinate functions meromorphic. Put
$
                   D_0=3^d 2^(n-d) binom(n,d).
$

*Theorem 2.* The degree of $s$ on the compact normalization
is $D_0$, summed over all components. Every component is
nonconstant over $s$. For every finite nonzero value there
are exactly $D_0$ affine lifts, counted with multiplicity.
Over zero there are at most
$
                       (1-d\/n) D_0                            quad (7)
$
affine lifts with multiplicity. The total order on affine
branches of the determinant of the moment map through
$s$, defined below, is at most
$
                 frac(5d,3) (1-d\/n) D_0 .                    quad (8)
$
This last count includes all affine ramification, also
over singular points. The high degree is for the full
complex curve. We will restrict to certain sign choices
after proving the exact count.

We use the following standard curve facts. On a compact
normalization zeros and poles of a nonzero meromorphic
function balance. An isolated intersection with a scalar
equation on a reduced complete-intersection curve counts
the orders pulled back to the separate branches. We
recall the multiplicity argument below.

#pagebreak()
= Classifying the punctures

Work first on any irreducible algebraic curve in
$cal(X)$. Project to the coefficient space $[b:x:A]$
in $PP^d$, with $b$ the homogenizing coordinate.
This map extends on the compact normalization by
cancelling common orders. It is nonconstant since the
radicals over fixed coefficients have finite choices.
The sections
$
            L_i=b t_i^d + A t_i^(d-1)+V_i^top x
$
have the same positive total zero degree $e$ as $b$.
At a zero of some $L_i$, the indices with largest
order support a nontrivial dependence of their $V_i$.
Indeed $r_j^2=L_j\/b$, so multiply $F$ by $r_h^3$
for a maximal index $h$ and take the limit. Hence
at least $d$ sections vanish to this order.

At $b=0$ a nonzero polynomial of degree at most $d-1$
cannot vanish on $d$ nodes. Thus at coefficient infinity
no $L_i$ vanishes. If $b$ has local order $k$ there,
each $r_i$ has pole order $k\/2$ and $s$ vanishes to
order at least $3k\/2$. Here one uses any local frame
for the sections.

Every other puncture has $b!=0$, so take $b=1$ there.
Some $L_i$ must vanish, since otherwise the positions
and the nonzero radicals have finite limits in the
affine curve. There are exactly $d$ incident indices
$I$, with limit polynomial
$
                  Q_(I)(T)=product_(i in I)(T-t_i).
$
For $h=max I$ the limits $w_i^0$ of $r_i\/r_h$ satisfy
$
   w_h^0=1, quad (w_i^0)^3=frac(c_i xi_h,c_h xi_i),
                 quad xi_i=frac(1,(Q_I)'(t_i)),              quad (9)
$
since $xi$ generates the Vandermonde kernel on $I$.

#pagebreak()
= Exact orders and existence of every disk

At such a contact use the chart of #tu,
$
 z=r_h, quad r_i=z w_i quad(i in I), quad w_h=1, \
 Q=Q_I+ z^2 sum_(i in I) w_i^2 ell_i ,
   quad ell_i=frac(xi_i Q_I,T-t_i).
$
The $ell_i$ are the Lagrange polynomials. Fix any
exterior choices at $Q_I$ and continue those radicals
locally. In the equations
$
   z^3 F=sum_(i in I) frac(c_i V_i,w_i^3)
         +z^3 sum_(j in.not I) frac(c_j V_j,r_j^3)=0           quad (10)
$
the derivative in the $d-1$ free $w_i$ at (9) is
invertible, by deleting the last column in the
Vandermonde matrix. Thus every such list gives precisely
one analytic germ, $w(z)=w^0+O(z^3)$. The punctured
disk consists of smooth points and $z$ is a local
coordinate there. It is also the parameter at the
puncture on the normalization, since (10) is a graph
in $z$ and the original coordinates recover it and all
the ratios. In particular each incident $L_i$ has
order two.

This proves that the whole affine set is a curve.
Every component has dimension at least one by the
number of equations, using reciprocals to make the
graph algebraic. If a component had dimension greater
than one, take an irreducible curve in it by successive
sections. It has a puncture at a zero of a section $L_i$
since $e>0$. The local description there gives smooth
one-dimensional neighborhoods of its nearby affine
points in the whole set, a contradiction. The defining
equations give a complete intersection, generically
smooth on every component and hence reduced. Here we
use that a complete intersection in a smooth ambient
space has no embedded associated primes.

#pagebreak()
= The degree calculation

At a contact we have
$
            lim_(z->0) z^3 s=frac(c_h,xi_h) !=0 ,
$
by $sum_(i in I) xi_i t_i^(d-1)=1$. Thus $s$ is
nonconstant on every component. All poles are these
contacts. Each exterior choice and list (9) gives one
puncture and different choices give distinct punctures.
Counting gives $2^(n-d) 3^(d-1) binom(n,d)$ poles of
order three. This proves the degree assertion.

Now let $e$ be summed over components. Summing the
zero counts of all $L_i$ gives $n e=2d D_0\/3$. The
total order of $s$ at infinity is at least $3 e\/2$,
proving (7).

Put $U_i=(1,t_i,...,t_i^(d-1))^top$. The full moment
determinant in affine coefficient coordinates is
$
                J=det(-frac(3,2) sum_i frac(c_i U_i U_i^top,r_i^5)).
                                                                 quad (11)
$
At each contact $z^(5d) J$ limits to
$
   (-3/2)^d det(U_i : i in I)^2
              product_(i in I) frac(c_i,(w_i^0)^5) !=0 .
$
At infinity $J$ vanishes to order at least $5d k\/2$.
Balancing zeros and poles proves (8). In particular
$J$ cannot vanish identically on a component.

On any affine branch with normalization parameter $t$
the order of $J$ is at least the order of $dif s\/dif t$.
Indeed the derivative of the coefficient vector is a
scalar multiple of the vector of alternating maximal
minors of $D F$. This observation alone requires
care about the scalar at singular points, as we now
explain.

#pagebreak()
= Ramification and multiplicity

Write $q=(x,A)$, using the coefficient order of
$U_i$, and $B$ for the vector of minors just mentioned,
with the common sign chosen so $J=dif s(B)$. On the
branch choose $q_j$ with the smallest finite order
$
                   m=ord_0 (q_(j)(t)-q_(j)(0)).
$
The radicals are locally holomorphic functions of $q$.
Away from the central point $J$ is nonzero on a small
punctured disk, and
$
                     J=frac(B_j,q'_j) s'.
$
At a smooth point $m=1$, since the coefficient chart
is an immersion there. At a singular point every maximal
minor vanishes, so its substitution has order at least
$m$. Thus the quotient displayed is holomorphic in both
cases, proving the claimed ramification bound.

For either $s-s_0$ or $J$ the intersection multiplicity
is the sum of branch orders. Indeed let $R$ be the
reduced local ring and $R'$ its finite normalization.
The quotient $R'\/R$ has finite length, and the scalar
being cut is a nonzerodivisor on both rings, since it
vanishes on no component. In the exact sequence for
multiplication by this scalar the kernel and cokernel
on the finite length quotient have equal length.
Consequently the two rings give equal lengths after
cutting. The normalized length is the sum of orders,
and the original length is the local multiplicity of
the square system, by the complete intersection property.
This proves Theorem 2.

In particular, for *any* finite data we can use
conservation of number at every finite intersection
with $s=s_0$ or $J=0$. There is no need to restrict
to the part where $Q$ has simple roots or the
coefficient derivative of $F$ has full rank.

#pagebreak()
= Localizing by signs

Assume from here through the area estimate that
$
 abs(t_j)<=n^C, quad t_(j+1)-t_j>=n^(-C),
   quad n^(-C)<=abs(c_j)<=n^C                              quad (12)
$
for fixed $C>=1$. Write each $r_i$ as a sign times the
principal square root of $Q(t_i)$, using the argument
in $(-pi,pi]$ for the squared value. For $K>=0$ fixed,
retain just the lifts with at most $K$ sign changes
in this list. All counts below have bounds polynomial
in $n$ for fixed $d,C,K$.

*Theorem 3.* On the retained affine part of $cal(X)$,

+ the number of lifts over any single $s_0 in CC$,
  with full intersection multiplicities, is polynomial,
  uniformly in $s_0$,
+ the total order of $J$ on all branches there is
  polynomial, hence so is the total ramification,
+ the total projective area in the coefficient space
  $[1:x:A]$, counting sheets, is polynomial.

There is no restriction on (9) beyond the original
nonzero strength and separation assumptions. In
particular the estimates hold when a contact makes
the leading variation of $A$ vanish, or even on a
component where $A$ is constant.

The proof uses #link("maxwell-annulus.typ")[the annulus comparison].
We include the details of which complex cuts admit the
comparison and how it recognizes signs at branch cuts.
The last issue matters because retention itself is not
an open condition.

#pagebreak()
= Which cuts are controlled?

Use $P$ for polynomial bounds, which can change at
each use. Put
$
    S=max(1,abs(A),max_k abs(x_k)), quad
    theta=min_i frac(abs(Q(t_i)),S).
$
For strength parameters $b_j$ with
$(2n)^(-1)<abs(b_j\/c_j)<2n$ all bounds in (12) still
hold with an adjusted exponent. The estimate on
page fourteen of #tu gives the following dichotomy on
$F=0$. Either $theta>=1/P$ or we are in a contact disk
(10), where
$
     theta<=abs(z)^2<=P theta, quad
          norm(Q-Q_I)_infinity<=P theta.                     quad (13)
$
The disk radius can be fixed at an inverse polynomial.
In brief, inverting any $d-1$ columns of $V$ bounds the
$d$-th smallest normalized evaluation by $P theta$.
Interpolation at those $d$ nodes then gives
$norm(Q-Q_I)_infinity<=P S theta$, whence $S<=P$ by
absorption. Equation (10) gives the uniform inverse
chart by its invertible Vandermonde block.

In each disk $z^3 s$ and $z^(5d) J$ are holomorphic,
bounded by $P$ and have central moduli at least $1/P$,
uniformly over the new strengths. This follows from
the exact leading formulas on page thirteen. Cauchy
estimates keep these lower bounds up to a factor two
on smaller disks of inverse polynomial radius.

Consequently whenever $abs(s_0)<=n^E$ for fixed $E$,
a cut by $s=s_0$ has $theta>=1/P$ with a bound allowed
to depend on $E$. Likewise $J=delta$ for $abs(delta)<=1$.
The estimates hold throughout the strength annuli.
Neither leading term contains the possible cancellation
of a sum of cube roots in the variation of $A$.

#pagebreak()
= Other admissible cuts

The same conclusion holds for a cut
$
                     G(Q)=delta
$
by a polynomial of fixed degree in the coefficients,
with coefficients bounded by $P$, if all
$abs(G(Q_I)-delta)>=1/P$. Indeed (13) excludes small
$theta$ on that cut. Such cuts are finite, because
every component reaches a contact and the cut condition
excludes a component. This applies for instance to the
discriminant of $Q$ at level zero, by separation of the
roots of $Q_I$. All numerical powers in a class of
cuts are to be fixed in advance.

For each of the cuts just described there are at most
$2^n P$ simple lifts before retaining signs. For $s$
and $J=0$ this follows already from Theorem 2. In
general use variables $1\/r_i$ and coefficient variables.
The graph equations have bidegree bounded by $(1,2)$,
the $d-1$ rows of $F$ by $(0,3)$ and the last equation
by fixed bidegree, using (11) for $J$. This gives
the claim by multihomogeneous Bézout.

We can first use generic nearby cut levels and generic
strengths. Indeed the universal system is submersive
since strengths move all rows of $F$ independently
and the level moves the last row. Sard and algebraic
constructibility give generic simplicity. For a fixed
generic nearby level there is a sign-invariant dense
Zariski open set of strengths where the number of
lifts is constant and all are simple. This follows
by constructibility of the counts bounded as above
and the symmetry
$
                   (b,r) mapsto (sigma b,sigma r)
$
for coordinate signs, preserving all the cuts. At good
inputs the local holomorphic branches therefore exhaust
the fiber. These arguments are the same as for the
perturbed systems in #tu.

#pagebreak()
= A test for bounded sign changes

Use the cyclic order of the nodes. For $n>=4$ and
$beta in [1-2/n,1-1/n]$ put
$
         Y_(beta)(r)=product_(i arrow.r j)
                      frac(1+beta r_i \/ r_j,2).
$
If $theta>=1/P$, independence of edge signs except
for their product gives
$
 av_sigma abs(Y_(beta)(sigma r))^2
      <= 2^(1-n) product_(i arrow.r j)
            max(1,abs(Q(t_i)\/Q(t_j)))<= 2^(-n) P .            quad (14)
$
The second inequality holds because the number of
descents across any generic threshold of $abs(Q(t))$
is at most $2d+1$ on this cycle. Integrate against
the logarithmic threshold measure, using the bounded
ratio between the largest and smallest moduli.

For retained lifts the *sum* of the absolute principal
arguments of $r_i\/r_j$ over the cycle is $O(d+K)$.
Indeed along the real axis a continuous argument of
$Q(t)$ away from real zeros is a sum of arguments of
linear factors. Each nonreal root contributes variation
at most $pi$. Wrapping the argument adds only boundedly many jumps
per degree. More explicitly split at the
zeros of $im Q(t)$ when this polynomial is nonzero,
counting both adjacent edges at a node on the split.
If $Q$ is real split at its real zeros. On each open
piece the principal square root uses half a continuous
argument up to a constant. The remaining sign changes
and the closing edge cost at most $pi$ apiece.

Thus only $O(d+K)$ edges can have absolute argument
above $pi/2$. For an integer bound $k>=1$ on this
number, use $k+1$ equally spaced biases, including
the two endpoints.

#pagebreak()
= Applying the comparison

One of the biases gives
$
                       abs(Y_(beta)(r))>=1/P                  quad (15)
$
at each retained lift with $theta>=1/P$. On each
exceptional edge exclude at most one mesh point,
by requiring $abs(1+beta r_i \/r_j)>=c_(d,K)\/n$.
On the others, with $u=r_i\/r_j$ and argument $phi$,
$
         frac(abs(1+beta u),2)>=sqrt(beta abs(u))
                                      cos(phi\/2).
$
The losses from the cosines have bounded product
away from zero by the argument variation bound.
The square root factors telescope on the entire
cycle, giving $beta^(n/2)$ bounded below. Removing
the exceptional factors from that telescoping
product costs only a polynomial by $theta>=1/P$.

Sum $abs(Y_(beta))^2$ over the mesh and over all
lifts at a good input. This is a nonnegative separately
subharmonic sum. Its sign average is polynomial by
(14), the sign correspondence and the bound $2^n P$.
The half-annulus comparison on page twenty-two of
#tu now bounds the sum at the initial good input
by the same estimate times $exp(4)$. Indeed take
the initial strengths sufficiently close to $c$
that relative radii $1/n,n$ still stay in the stated
annuli. Each varying coordinate line through a good
point has only finitely many excluded points.

At every originally retained lift the test is at
least $1/P$ by (15), with the same bound up to a
factor two in a neighborhood by continuity, whatever
the new principal signs. By conservation of number
the total multiplicity of these lifts is polynomial.
This proves the first two claims of Theorem 3 for
bounded-power levels, and also the analogous statement
for the cuts on page seventeen. Bounded $n$ can
always be handled by Bézout.

#pagebreak()
= Large remaining moments

Outside the chosen small contact disks $abs(s)<=P$
by the estimate for $theta$. For all sufficiently
large $abs(s_0)>n^E$, with a fixed $E=E(d,C)$,
every solution lies in such a disk. Each disk has
exactly three solutions with multiplicities, since
$
                      z^3 s(z)-s_0 z^3
$
has the second term dominant on the fixed boundary.
The nonzero constant term excludes zero.

Only polynomially many disks can contribute retained
lifts. To see this use the principal exterior choices
at the real values $Q_(I)(t_j)$ as reference. Throughout
a small disk the exterior evaluations stay within
half the modulus of those central values. For a
positive central value continuation agrees with the
principal choice. For a negative central value it
differs precisely when $im Q(t_j)<0$. Therefore the
reference signs on the ordered exterior list differ
from the current principal choices by a word with
$O(d)$ changes. Indeed the negative central intervals
are cut by the $d$ nodes of $I$, and the imaginary
part is a polynomial of degree at most $d-1$ or
identically zero. Zeros on the list cost at most
two changes each in the first case.

Removing entries cannot increase the changes of
the retained word. Thus any contributing disk has
an exterior word with at most $K+O(d)$ changes from
the reference. There are polynomially many choices
since such a word is specified by its first sign and
its change positions. Allowing all lists (9) and all
$I$ still gives a polynomial bound. This proves the
unrestricted level assertion. The same argument
bounds the number of disks meeting the retained set,
without fixing a level.

#pagebreak()
= Spatial area

Give $PP^d$ its Fubini–Study metric. Integrate its area
form pulled back to the retained part of the normalized
curve. In the contact disks the coefficient map is
holomorphic with polynomial bounds in affine coordinates,
so has polynomial area on disks of half the radius by
Cauchy. There are only polynomially many relevant disks.
Shrink the inner range of (13) accordingly.

The rest of the set has $theta>=1/P$. Its projective
distance from each $[Q_I]$ is at least $1/P$, since the
normalized evaluation at any incident node is bounded
below and the linear evaluation has polynomial norm.
Cover this part by polynomially many balls of a
sufficiently small inverse-polynomial radius. This
is possible by packing on a fixed-dimensional compact
manifold. Choose centers $Z$ in the set with norm-one
representatives.

At each such center use a unitary coordinate frame of
linear forms $L_0,...,L_d$ with $L_(0)(Z)=1$ and
$
                  abs(L_(j)(Q_I))>=norm(Q_I)\/P
                    quad (j>0)
$
for every $I$, now using the Euclidean coefficient norm.
Indeed choose a uniform orthonormal frame in the
complement of $Z$. Each contact projects there with
relative norm at least an inverse power. For any
fixed direction a coordinate of a random unit vector
has probability $O_(d)(epsilon)$ to have modulus below
$epsilon$, by the spherical band estimate, also valid
over the reals. Use a union bound over $d binom(n,d)$
tests. The resulting power is independent of the
center. Take the covering radius small enough that
the ratios $L_j \/ L_0$ in each ball have modulus below
half this last common relative lower bound.

#pagebreak()
= Projection in the chosen frames

In the ball, cutting any ratio at a value $v$ in this
small range gives
$
                        L_(j)(Q)-v L_(0)(Q)=0 ,
$
with a polynomial upper bound on coefficients and
an inverse-polynomial lower bound at every $Q_I$.
By page seventeen each cut meets at most polynomially
many retained lifts. Integrating in the value plane
bounds the area in each coordinate with multiplicity.
The sum controls the Fubini–Study area on the ball
by the expression for that metric in an affine chart.
Summing over the cover proves Theorem 3. All subsets
used in the area formula are measurable, since the
principal sign selection is semialgebraic.

For real strengths there is likewise a polynomial
bound under (12) for the *total projective length*
of the real positive arcs. Indeed every strictly
positive solution has $theta>=1/P$ by the midpoint
argument on page fourteen of #tu. Use real frames
in the same construction and integrate in real $v$.
On smooth real arcs the sum of the absolute coordinate
differentials bounds the length element up to a fixed
factor. The remaining finitely many real points
make no contribution.

Neither integral bounds the crossings of a prescribed
hyperplane. For $A=A_*$ the form $A-A_* b$ evaluates
to $A_I-A_*$ at a monic contact. The cut argument
requires $abs(A_*)<=P$ and $abs(A_I-A_*)>=1/P$ for
every $I$. Exact equality $A_*=A_I$ fails this test.
So can a nonzero gap, as for $d=2$, $t_j=j$ and
$A_*=-3+exp(-n)$ at $I={1,2}$. Those gaps remain
outside this argument.

#pagebreak()
= Two resonances for a flat component

Drop all size assumptions, keeping $alpha=3/2$. Consider
a component of $cal(X)$ with $A=A_*$ constant. The
necessary conditions in #tu are as follows.

+ $A_*=-d sum_j t_j \/ n$.
+ Each puncture over a contact has
  $
       A_I=-sum_(i in I)t_i=A_*, quad
       H=sum_(i in I) xi_(i)(w_i^0)^2=0 .                       quad (16)
  $
+ Taking these punctures with repetition, each label
  is in the same positive number of their lists $I$.

Indeed $A-A_I=z^2 sum_(i in I) xi_i w_i^2$ in the
contact chart. Counting zeros of the sections gives
$e\/2$ occurrences per label, and summing $A_I$
gives the mean condition.

Now write $V$ for the potential
$
                      V=sum_i frac(c_i,r_i) .
$
On the affine curve
$
                         dif V=-frac(s,2) dif A              quad (17)
$
by the force equations. Hence $V$ is constant on the
component. The section $b$ has zeros since $e>0$.
At any one of them all the $r_i$ have poles. Thus
the constant is zero.

At each of the contacts on the component, using the
actual exterior choices $r_j^0$ with square $Q_(I)(t_j)$,
we necessarily have
$
                        sum_(j in.not I) frac(c_j,r_j^0)=0 .  quad (18)
$
Indeed $deg(Q-Q_I)<=d-2$, so throughout the affine
component $V=sum_j nu_j Q_(I)(t_j)$, and this last sum
has a finite limit given by (18).

#pagebreak()
= What a late first coefficient means

There is a local version of (17) and (18) even when
the level is not constant. In the contact parameter
$z$ we have
$
 V=s(A-A_I)+sum_(j in.not I) frac(c_j Q_(I)(t_j),r_j^3).
$
Suppose $A-A_I$ starts with $b_m z^m$, $b_m!=0$.
Then $m=2$ or $m>=5$, by (10). Writing
$kappa=c_h\/xi_h$, (17) gives
$
           V'=-frac(m kappa b_m,2) z^(m-4)
                              + O(z^(m-3)).
$
Thus at a resonant contact with $m>=5$, $V$ takes
the value of the sum in (18) there, without necessarily
vanishing. Its difference from that value has order
$m-3$. A late first coefficient in the level equation
forces the same delay, up to three powers, in the
potential equation.

A related obstruction occurs on the real curve. For
an ordinary turn take $P=dot(Q)$ at speed one in $s$.
Then $deg P<=d-2$ and the rational function
$
      R(T)=frac(P(T)N(T),D(T))=sum_j frac(nu_j P(t_j),T-t_j)
$
takes the value $1\/alpha$ at every root of $Q$, by
(3), and zero at every nonnode root of $P$. The same
statements hold with the corresponding divisibilities.
These two levels give a coupled system. Factoring $P$
would put its roots in the *numerator* of the weights.
This identity alone does not give the nonnegative
slot powers used on the real double-root boundary.

#pagebreak()
= Many resonances on a physical line

Take $d=4$, $n=4m$, $m>=2$, and equally spaced levels
$u_g$ including the endpoints of $[1/16,1/4]$. For
each group $g$ use the four real roots of
$
         (T^2-1)^2=u_g, quad c_i=frac(1,4 t_(i)(t_i^2-1)).
$
Sort the combined nodes. They satisfy (12) with absolute
constants. The columns in each group are annihilated
by the $c_i$ there, by interpolation. Consequently
$
           Q=(T^2-1)^2+3+z, quad
             r_i=sqrt(3+z+u_g) quad(i in g)
$
gives a complex curve with all signs chosen equally
within each group. On the positive branch near $z=0$
these are strictly positive polynomials. On the parabola
of #tu the corresponding spatial points are
$
                 (0,3/2,plus.minus sqrt(7/4+z)).
$
Thus the constant level $A=0$ is physically realized,
with $V=0$. At every contact of this curve the four
equal radicals vanish in one group. Both (16) and
(18) hold. The complex curve is connected off the
punctures since a loop around $-3-u_g$ reverses the
sign in precisely group $g$.

This family has many independent sign continuations
despite the polynomial control in Theorem 3. Most of
the continued sign choices are outside its hypotheses.
The example supplies no large count of isolated real
equilibria.

#pagebreak()
= An obstruction to termwise cancellation

For an even subset $S$ of the labels, consider the
homogeneous degree-zero expression
$
               frac(P_(S)(Q),product_(i in S) r_i),
$
with $P_S$ homogeneous of degree $abs(S)\/2$ in the
homogeneous polynomial coefficients. These are the
types of terms appearing when expanding a product of
linear edge factors in the radicals and reducing their
squares. For example in a cycle every radical has net
power $-1,0$ or $1$ in each monomial. Moving all odd
indices into the denominator gives such a term.

Require each term to remain bounded on the preceding
line at the contacts of all the groups. Then the
restriction of $P_S$ to the line has a zero of order
at least $ceil(abs(S inter g)\/2)$ at $-3-u_g$.
Its degree in $z$ is at most $abs(S)\/2$. Hence if
*any* group has an odd intersection with $S$ the
restriction must vanish identically. The remaining
terms are invariant under every group sign reversal.

Even without termwise boundedness, a single bounded
holomorphic sum on this line is constant across all
these sign choices. It extends to the connected compact
normalization by removability and is constant there.
For the expressions above boundedness at infinity is
automatic from the degree. This argument concerns
detectors on the entire line. A nearby finite system
requires care since the line itself consists of
nonisolated solutions. The analytic question is
whether a sign estimate remains effective on nearby
regular inputs, and what uniformity over coefficients
and lifts such an estimate would require.
