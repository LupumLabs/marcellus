#set document(title: "A cubic exterior bound for signed charges on the twisted cubic")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.5pt, lang: "en")
#set par(leading: 0.72em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let core = link("maxwell-weak-core.typ")[The small perturbation argument]
#let ann = link("maxwell-annulus.typ")[the annulus argument]
#let bez = link("../proofs/Max/Hypotheses/PolyMax/Bidegree/Complex.lean")[the two-block bound]
#let re = math.op("Re")
#let im = math.op("Im")
#let cc = math.bb("C")
#let pp = math.bb("P")
#let ii = math.upright("i")

= A cubic bound outside a small arc

Put $p(t)=(t,t^2,t^3)$. At $n$ distinct real parameters $t_i$ take
arbitrary nonzero signed charges $q_i$. Count distinct solutions
off the sites of
$
        sum_i q_i (x-p(t_i))/norm(x-p(t_i))^3 =0, quad x in RR^3 .
$
Separate a nonempty core from $s$ other labels, called weak.
For the core write $t_i=t_0+delta u_i$, $abs(u_i)<=1$. Set
$
    mu_j=sum_("core") q_i u_i^j, quad M=max_(0<=j<=d) abs(mu_j).
$

*Exterior theorem.* Fix $A>=1$, $K>=1$, and an integer $d>=0$.
There are constants $C,n_0$ depending only on these data and
$B=B(A,d)$ with the following property. Suppose
$
 n>=n_0, quad abs(t_0)<=K, quad n^(-A)<=delta<=1/C,
$
$
 M>0, quad abs(mu_j)<=K 2^j M quad (j>=0).
$
For every weak label require
$
 C delta <= abs(t_i-t_0) <= n^A, quad abs(q_i)<= n^(-B) M .
$
Distinct weak parameters must be at least $n^(-A)$ apart.
Then
$
 "#" {x " solving the equation" : norm(x-p(t_0))>=C delta}
        <= 2 (2d+1+3(s+1))^3 .
$
There is no separation or regularity requirement on the roots,
no lower bound on the weak strengths, and no minimum separation
inside the core. The number of core labels does not enter the
cubic on the right.

#pagebreak()
= Where the moment hypothesis holds

It suffices that one of the first $d+1$ moments has absolute value
at least a fixed fraction of the total absolute core charge.
There is also a signed criterion with no such fraction assumed.

*At most $d$ sign changes in order on the core suffice.* Indeed
choose a monic polynomial $P$ of degree $l<=d$ with one real root
strictly between consecutive core parameters $u_i$ at each sign
change. Then all $q_i P(u_i)$ on the core have the same sign, so
$
        0<sum_("core") abs(q_i P(u_i)) <= 2^l M .
$
Divide $u^j=P(u) Q(u)+S(u)$ with $deg S<l$. For $j>=l$, the
coefficients of $Q$ from the leading one down are the first
$j-l+1$ coefficients of $product_(P(b)=0) (1-b z)^(-1)$.
Their absolute sum is at most $binom(j,l)$ by the geometric series,
also for $l=0$. The coefficient sum in absolute value of $S$ is
at most $1+2^l binom(j,l)$. Thus
$
          abs(mu_j)<= (1+2^(l+1) binom(j,l)) M
$
for $j>=l$, as required after increasing $K$ in terms of $d$.
If core parameters $t_i$ are separated by $n^(-A)$, place the
roots at midpoints. Then $M>= (4 n^A)^(-d) sum_("core") abs(q_i)$.
One can therefore state the weakness hypothesis directly against
the total absolute core charge, increasing the power by a constant.

The proof will work with $M=1$ by scaling all charges. For instance,
even with no weak labels, the exterior count is bounded in terms of
$d$ alone. The high moments need only obey the displayed envelope.
No sign hypothesis on the core is used after imposing that bound.

#pagebreak()
= The mechanism

Moving weak charges through changes of sign can leave many complex
sheets accessible. #core confines them by compressing
all weak contributions into a few at each solution. Its elementary
degree estimate still grows exponentially in the core size.

Here one complex domain contains the real exterior. The core
radicals have fixed analytic branches there. We deform their sum
to a polynomial determined by the first $d+1$ moments. The main
point is that no solution can cross a well-chosen boundary, even
in complex space and in the presence of arbitrarily tiny weak
charges. Counting the polynomial system there costs only
$O_d (2^s (s+1)^3)$. With at most three weak labels retained this
is *bounded*. Consequently the compression step needs just a fixed
power of $n$ in the strength estimate, even for a very large core.

== The coordinates

Translate the origin to $p(t_0)$ and write
$
 P(t)=p(t_0+t)-p(t_0)=L v(t), quad v(t)=(t,t^2,t^3).
$
The real triangular matrix $L$ and its inverse are uniformly
bounded. Write $b_i=t_i-t_0$ on the weak labels. Use the complex
bilinear dot product and the Hermitian norm for sizes. For
$x dot x !=0$ introduce
$
 Y=x/(x dot x), quad R=Y dot Y, quad X=L^(-1) Y,
$
$
 h(t)=1-2Y dot P(t)+R P(t) dot P(t)
     =1+sum_(j=1)^6 c_j t^j .
$
Thus $h(t)=frac((x-P(t)) dot (x-P(t)),x dot x)$.
The equations below extend to $R=0$ and use polynomial
coordinates prior to taking radicals.

#pagebreak()
= A compact analytic problem

Put $Lambda=max_(1<=j<=6) abs(c_j)^(1/j)$. For a radius
$1<=D<=1/(100 delta)$ take the region $Lambda<D$.
On its closure $abs(h(delta u)-1)<1/2$ for $abs(u)<=1$.
Use the analytic power near one on these core arguments. Set
$
  A_(l)(t) = t^l h(t)^(-3/2), quad
  J_l=sum_(j=0)^d delta^j mu_j [t^j] A_(l)(t)
          quad (0<=l<=3).
$
Allow core strengths $a_i$ close to $q_i$ and weak strengths $w_i$
close to zero, complex in both cases. The four moments are
$
 M_l = (1-lambda) J_l
       +lambda sum_("core") a_i A_(l)(delta u_i)
       +sum_("weak") w_i b_i^l z_i^3 ,
 quad z_i^2 h(b_i)=1 .
$
Keep $J_l$ fixed when $a$ varies. Write $M'=(M_1,M_2,M_3)$.
For $lambda=1$, real $x!=0$ and all $z_i>0$, the original
force equation at the corresponding strengths is equivalent to
$
        M' " parallel to " X, quad M_0= Y dot L M' . quad (1)
$
In fact both equations together say
$(M_0,M')$ is proportional to $(R,X)$ when $Y!=0$.

At $Y=0$ include a direction $[u] in pp^2(cc)$ by imposing
$X in cc u$ and using $M' in cc u$ instead of the parallelism
in (1). These are three equations locally, two for parallelism
and one scalar, in addition to the weak radical rows.
Here $h(b_i)=1$, so $z_i=epsilon_i in {plus.minus 1}$.
The scalar row requires the corresponding signed total to vanish,
$
 T_epsilon=(1-lambda) mu_0+lambda sum_("core") a_i
                     +sum_("weak") epsilon_i w_i=0.
$
The extra directions are compact. We use all weak sign patterns.

#pagebreak()
= Two contact facts

Write $T=max(abs(R),norm(Y))$. For $T -> infinity$, pass to limits
$
    (R,Y)/T -> (r,xi), quad L -> L_0, quad xi dot xi=0 .
$
In limits let $P$ use $L_0$. The limiting polynomial on bounded
parameter intervals is
$
       h(t)/T -> H_(*)(t) = r P(t) dot P(t)-2 xi dot P(t).
$
It is nonzero and has at most three real roots with multiplicities.
For $r!=0$, $xi!=0$, take the imaginary part after division by $r$.
It is a nonzero polynomial of degree at most three, since $xi/r$
is a nonzero null vector. If $xi=0$, the only real root is the
double root zero. For $r=0$ take a nonzero part of $xi dot P(t)$.
In particular
$
                   T <= C_K (1+Lambda^3). quad (2)
$
Otherwise the constant and first three coefficients of $h/T$ would
tend to zero, giving multiplicity at least four.

At any *finite* $Y$, at most three distinct real parameters can have
$h(t)=0$. If $R=0$, the equation is a nonconstant cubic or lower,
or has no solution. If $R!=0$, take $x=Y/R$. For nonreal $x$ all
contacts lie on a real plane perpendicular to $im x$, which cuts
the cubic in at most three points. For real $x$ the only possible
contact is the site itself.

These arguments apply to varying centers in the stated compact
range. In particular we shall have $T<=C_K n^(3A)$ in our regions,
including the boundary. Here and below a subscript on a constant
indicates allowed dependence.

#pagebreak()
= A boundary with no solutions

Use the constants
$
       a=ceil(A), quad H=1000(a+1)(d+2), quad rho=n^(-5H).
$
In radius estimates only, $a$ is this integer. Strengths on the
core still carry a subscript. We allow any subset of weak labels,
including none, and impose
$
 abs(w_i)<=rho, quad abs(a_i-q_i)<=rho, quad abs(lambda)<=2. quad (3)
$
One may adjoin four extra core labels at distinct parameters in
the arc with original strength zero. This is convenient for generic
perturbations and changes no original moment.

*Boundary lemma.* For a sufficiently large constant $C_0=C_(0)(A,K,d)$,
if $delta<=1/C_0$ and $abs(b_i)>=C_0 delta$, there is a common
$
       1/(C_0 delta) <= D <= 1/(100 delta)
$
such that (1) has no solution on $Lambda=D$ under (3).
We require $n$ sufficiently large as in the theorem.

Suppose this fails with $C_0 -> infinity$. We work along the
resulting sequence, passing to subsequences. Then $delta -> 0$
and $n -> infinity$. The normalized moments through order $d$
converge along a subsequence. Let $k$ be the first with nonzero
limit, which exists since $M=1$. Choose $sigma -> 0$ so slowly
that
$
 sigma >= C_0^(-1/2), quad mu_j sigma^(j-k) -> 0 quad (j<k).
$
Use $D=sigma/delta -> infinity$. In particular
$D abs(b_i)>=sqrt(C_0)$ for every weak label. By the supposed
failure take a solution on this boundary, with any allowed subset
and strengths.

#pagebreak()
= One Taylor coefficient on the boundary

Pass to a subsequence so that
$
 h(z/D) -> F(z), quad F(0)=1, quad e=deg F .
$
The convergence is coefficientwise. At least one nonconstant
coefficient has modulus one in the limit. By (2), $1<=e<=3$
and $T>=c D^e$ along this subsequence, for some $c>0$.
Write
$
    f_j=[z^j] F(z)^(-3/2), quad f_j=0 quad (j<0), quad
    S=mu_k sigma^k .
$
Then $abs(S)>=c' n^(-a d)$ for large $n$. For each $l=0,...,3$
the core contribution $M_l^c$, including the interpolation, satisfies
$
               D^l M_l^c / S -> f_(k-l). quad (4)
$
Indeed the full sum at the original strengths, after multiplication
by $D^l$, is
$
       sum_(j>=0) mu_j sigma^j [z^(j-l)] h(z/D)^(-3/2).
$
Negative coefficients mean zero. The coefficients of the analytic
power are bounded by $C 4^j$ for nonnegative $j$ by using
$abs(z)=1/4$. Terms above $k$ contribute $O_(K,d)(sigma^(k+1))$,
and those below are $o(S)$ by choice of $sigma$. The truncation
through $d$ gives the same limit. Strength errors in the full sum
are $O(n rho)$ after scaling, which proves (4).

*Recurrence.* The list $f_k,...,f_(k-e+1)$ cannot vanish identically.
The identity $2F (F^(-3/2))'+3F' F^(-3/2)=0$ gives, in the equation
for $f_j$, coefficient $(2j+e)[z^e]F$ on $f_(j-e)$ for $j>=e$.
Thus $e$ consecutive zeros force $f_0=0$, whereas $f_0=1$.

#pagebreak()
= The weak contacts

Retain as deep the weak labels for which $abs(h(b_i))<=n^(-H)$.
Each such $b_i$ is within $2 n^(a-H/6)$ of an actual complex root
of $h$. Indeed factor $h$ into at most six factors $1-t/z$.
Some $abs(1-b_i/z)<=n^(-H/6)$, giving the assertion.
The nearby roots are distinct by separation. Pass to a subsequence
with fixed number $l<=6$ of deep labels and with each parameter
converging in the extended real line. Write $l_f$ for the number
with finite limit and $l_e=l-l_f$.

There are also $e$ roots, counted with multiplicity, at bounded
$D t$, by the convergence to $F$ and Rouché's theorem.
None is one of the deep roots since $D abs(b_i) -> infinity$.
Consequently $H_*$ has the following real zeros with at least
the indicated multiplicities, added when points coincide.
$
         0 " with weight " e, quad
         lim b_i " with weight one per finite deep label". quad (5)
$
This follows either from root convergence on fixed disks or by
dividing out the corresponding monic factors before taking limits.

If $l_e>0$, necessarily $r=0$, by dividing $h(t)/T$ by
$P(t) dot P(t)$ at an escaping root. In this case $xi!=0$,
with independent real and imaginary parts. In particular
$xi dot P(t)$ has at most two finite real roots counted with
multiplicity. Both real polynomials vanish there and they are
independent of degrees at most three.

To allow more than one escaping label we need a little extra
information at infinity. We give the details on the next page.

#pagebreak()
= Parameters escaping to infinity

For $l_e>0$ put $u=1/t$, $v=u^3$. Write $P_j=L e_j$ for the
coefficient of $t^j$ in $P(t)$, with $j=1,2,3$. For real $v$
close to zero, the quotient
$
  h(t)/(T P(t) dot P(t)) =
  R/T + alpha v + beta abs(v)^(4/3) + O(abs(v)^(5/3)) quad (6)
$
has uniformly bounded expansion coefficients. It is analytic in $u$.
The error has first and second derivatives bounded by
$C_K abs(v)^(5/3-j)$ for $j=1,2$, away from zero, with continuous
first derivative there as well. Here
$
 alpha = -2 frac((Y/T) dot P_3, norm(P_3)^2).
$
If $alpha -> 0$, then $beta$ tends to $-2 frac(xi dot P_2,norm(P_3)^2)$
using limiting columns. These facts follow by dividing numerator
and denominator by $t^6$.

At the escaping parameters (6) is $O(n^(-H))$.
Their $v$ values are separated by at least $c n^(-5a)$, since
their reciprocals $u$ are separated by $n^(-3a)$ and
$abs(u)>=n^(-a)$. Hence first and second divided differences
of these values tend to zero. Two such parameters force
$alpha -> 0$. Three would force $beta -> 0$ too. Indeed on
$abs(v)<=epsilon$ the second derivative of $abs(v)^(4/3)$ is at
least $c epsilon^(-2/3)$ and dominates the error's second derivative
by a factor tending to infinity as $epsilon -> 0$. This comparison
holds for second divided differences even across zero, by convexity
after projection onto the phase of $beta$ if its limit is nonzero.
But a nonzero null vector cannot annihilate two independent real
columns. Thus $l_e<=2$.

#pagebreak()
= The remaining linear test

We have $e+l<=3$. This follows from (5) for $l_e=0$, and from
the common zeros of two independent cubics when $l_e=1$.
When $l_e=2$, $xi dot P_3=0$, so these polynomials have degree
at most two, giving the same conclusion.

For a cubic or lower polynomial $Q(t)=sum_(j=0)^3 Q_j t^j$ write
$
       cal(L)(Q)=R Q_0 + sum_(j=1)^3 X_j Q_j .
$
Put
$
   P_(b)(t) = product_("finite deep" i) (t-b_i)
          product_("escaping deep" i) (1-t/b_i).
$
Its coefficients converge and its limit $P_*$ is the monic product
of the finite factors. In the case $xi!=0$ we claim
$
        max_(e<=j<=3-l) abs(cal(L)(t^j P_b)) >= c T . quad (7)
$
To see this, the limiting functional $cal(L)/T$ evaluates a
polynomial $eta dot P(t)$ as $eta dot xi$, with the limiting $P$.
If $r!=0$, take $eta=im (xi/r)$. Its dot product with $xi$ is
nonzero, and (5) implies that $t^e P_*$ divides $eta dot P(t)$.
If $r=0$, use $eta=overline(xi)$, subtracting a multiple of $xi$
as needed to reduce the degree to $3-l_e$. This is possible
because for one escaping label there is only the cubic coefficient
to remove, and for two the cubic coefficient is already zero.
Whenever a coefficient of $xi dot P(t)$ is zero, so is its
conjugate. The dot product with $xi$ is unchanged by nullity.
The real roots in (5) are preserved with their multiplicities.
In both cases $eta dot P(t)$ thus lies in the span of the limiting
test polynomials in (7). This proves the claim.

#pagebreak()
= Killing the deep contributions

Normalize the annihilating polynomial by
$
       Q(t)=frac(P_(b)(t), P_(b)(0))=product_("deep" i) (1-t/b_i).
$
Thus $Q(z/D) -> 1$ coefficientwise, even if several $b_i ->0$.
For every $0<=j<=3-l$ the moment functional
$t^m |-> M_m$ applied to $t^j Q(t)$ gives
$
       f_(k-j)+o(1) = gamma D^j cal(L)(t^j Q) . quad (8)
$
Here we multiplied the result by $D^j / S$. The scalar $gamma$
is common to all $j$ by (1), since $Y!=0$ on this boundary.
For the left side apply (4) and $Q(z/D) -> 1$.
The deep weak terms are killed exactly. Every other weak term
before scaling is bounded by
$
        C n^(-5H+3H/2+9a).
$
Indeed $abs(z_i^3)<=n^(3H/2)$ and
$abs(t^j Q(t))<= C n^(9a)$ at the weak parameters by their
upper and lower bounds. Even after summing and multiplying
by $D^j/abs(S)$ this tends to zero.

If $xi!=0$, (7) and boundedness of the left sides of (8) give
$
       abs(gamma)/abs(P_(b)(0)) <= C/(D^e T).
$
As the coefficients of $P_b$ are bounded, every right side with
$j<e$ tends to zero. This contradicts the recurrence on page seven.

It remains to treat $xi=0$. Now $abs(R)$ is comparable to $T$,
$Y=o(R)$ and $H_*$ has just the double real zero at zero.
There are no escaping labels. Thus $e+l<=2$ and any deep label
has parameter tending to zero.

#pagebreak()
= The exceptional center

Write $G=L^top L$, using its limit when taking limits.
Then $R=X^top G X$. Also $c_1=-2(G X)_1$ and
$c_2=R G_(11)-2(G X)_2$. In particular $abs(R)=O(D^2)$.

First suppose $l=0$. If $f_k=0$, necessarily $e=2$.
In this case (8) gives $gamma R ->0$ and $f_(k-1)!=0$, hence
$D abs(X_1/R) -> infinity$. Equations (8) for $j=2,3$ yield
$X_j=O(X_1 D^(1-j))$. Consequently $R$ is asymptotic to
$G_(11) X_1^2$. But $abs(R)>=c D^2$ for $e=2$, a contradiction.

If $f_k!=0$, (8) gives $X_j/R=O(D^(-j))$ for $j=1,2,3$.
The quadratic identity forces $abs(R)>=c D^2$. Passing to a
subsequence put $z_0=lim G_(11) X_1/D !=0$. Then
$
 F(z)=(1-z_0 z)^2, quad
 lim D X_1/R = 1/z_0 .
$
This contradicts $f_(k-1)/f_k=k/((k+2)z_0)$ from (8), also for
$k=0$.

Finally suppose $l=1$, so $e=1$ and $f_k!=0$. Call the one deep
parameter $b$. We have $abs((G X)_1)>=c D$ and $R=o(D^2)$.
Using $h(b)=o(1)$ with $D abs(b) -> infinity$ and $X=o(R)$ gives
$R b=O(D)$ by dividing by $b$. Divide (8) for $j=1,2$ by its
$j=0$ equation to obtain
$
 X_(j+1)= b X_j + O((abs(b R)+abs(X_1))/D^j).
$
Thus $X_2,X_3=o(norm(X))$ since $b ->0$ and $norm(X)>=c D$.
Again $R$ is asymptotic to $G_(11) X_1^2$, now contradicting
$R=o(D^2)$. This completes the boundary lemma.

#pagebreak()
= Compactness inside the boundary

Fix $D$ as in the lemma. The set $Lambda<=D$ is compact in $Y$
by (2). First take every weak strength nonzero and every signed
total $T_epsilon!=0$. This excludes $Y=0$. We claim that all
solutions stay in a compact subset of the open chart $Lambda<D$
with $Y!=0$ and each weak $h(b_i)!=0$. This holds locally uniformly
in these parameters.

Otherwise only a weak contact is possible, by the boundary
lemma and compactness of the extra directions. For a limit at
$Y!=0$ divide the contact terms by their largest absolute
$abs(w_i z_i^3)$, which tends to infinity. In the limit we
obtain a nonzero dependence of the contact vectors $(1,v(b_i))$
modulo $(R,X)$. We explain why this is impossible.

+ If $R=0$, the contact sites satisfy $Y dot P(b_i)=1/2$.
  There are at most two since real and imaginary parts of $Y$
  are independent and the real cubic has no three collinear
  points. A dependence would have coefficient sum zero and a
  combination of the positions parallel to the null vector $Y$.
  A nonzero real difference is never parallel to $Y$.
+ If $R!=0$ and $x=Y/R$ is nonreal, the at most three contact
  sites lie on the real plane normal to $im x$. The point $x$
  is outside its complexification. A dependence would give
  an affine dependence of the sites, again impossible.
+ For real $x=Y/R$ the only contact is a single site at $x$.
  In the equation $x M_0=L M'$ that term has norm proportional
  up to fixed factors to
  $norm(x-P(b_i)) abs(h(b_i))^(-3/2)$ along the sequence.
  It diverges since $abs(h(b_i))<=C norm(x-P(b_i))^2$.

The closed solution set is now a compact analytic subset of
affine space, hence finite by the maximum principle. If any
$T_epsilon=0$, retain the compact directions at $Y=0$ as above.
The same proof gives compactness and still only finitely many
projected values, by the maximum principle on each component.

#pagebreak()
= The local degree budget

Let $s$ now denote the number of weak labels used, possibly
a subset. Require every retained weak strength and all $2^s$
signed totals for that subset to be nonzero. The chart count
with local complex multiplicity is locally constant there. Use the
standard local degree facts for a holomorphic square system.
An isolated zero has positive local degree, equal to the number
of simple zeros in a small neighborhood after a sufficiently
small generic perturbation. This number persists with multiplicity
under small holomorphic perturbations by homotopy on the boundary.
In our case take two coordinates for $M'$ modulo $X$ locally.
The weak radical equations are simple in the auxiliary variables.
By compactness no zeros are lost outside the chosen neighborhoods.

Use the open polydisk in (3), including $abs(lambda)<2$.
The deleted loci $w_i=0$ and $T_epsilon=0$ are finitely many
proper algebraic sets, since the core strengths vary. The
complement is connected by detours in complex lines. At
$lambda=0$ the weak strengths still allow all exclusions if
$s>0$. For $lambda=0$ the
three rows in (1) can be taken as the scalar row and two generic
linear combinations of the three components of $X times M'$,
where $times$ means cross product. At each of the finitely many
solutions these two rows suffice locally. The bidegrees in
$(Y,z)$ are at most $(2d+1,3)$ and the weak rows have $(2,2)$.
Thus the local budget is at most
$
    E_s &= [U^3 V^s] ((2d+1)U+3V)^3 (2U+2V)^s         &<= 2^s (2d+1+3(s+1))^3 . quad (9)
$
This is multiprojective Bézout, or perturb to simple zeros and
apply #bez as in #ann.

If $s=0$ and $mu_0=0$, first add an arbitrarily small nonzero
constant to $J_0$. The same boundary lemma holds, since (4)
is unchanged for errors at most $rho$. Alternatively use the
same polydisk with one extra scalar representing this constant.
This also provides (9) in that case.

#pagebreak()
= Monic projections for small systems

Fix $lambda=1$. We include four auxiliary core labels at distinct
parameters as on page six. In the open complex polydisk
exclude all $w_i=0$ on retained labels and all signed totals
$T_epsilon=0$ for these labels. Generically all solutions
are simple. Indeed the four auxiliary columns span $cc^4$
by Vandermonde and the core powers are units. Thus their strength
derivative surjects onto the three equations in (1), including
at $R=0$, $Y!=0$. The full incidence there is smooth of the
parameter dimension. The critical values lie in a proper algebraic
set by Sard and constructibility, as on page three of #ann. For
this argument one may adjoin all core radicals as additional
variables away from their zeros, ignoring the chart restrictions
and using the open sets $X_j!=0$. There are just three such
algebraic charts.

For every original weak label $i$, even if omitted, take the
monic polynomial whose roots are all the values $h(b_i)$ on
the generic fiber in our chart. Its degree $m<=E_s$ is constant
by page fourteen. Its coefficients are holomorphic by continuation
of the simple solutions. They extend to the polydisk by bounded
removability, since by (2) and the parameter bounds
$
                abs(h(b_i)) <= n^(12a)=:R_0
$
for sufficiently large $n$. Each specialized polynomial still
has all roots in that disk, by passage to limits.

At *any* parameter an actual solution with $Y!=0$ and all
retained $h(b_j)!=0$ satisfies this polynomial identity.
We justify this last assertion separately, since some of the
retained coefficients can vanish.

#pagebreak()
= Approximating an exceptional solution

We only require the identity at a solution with $Y!=0$.
There is a direct argument avoiding any dominance requirement
on an incidence patch at zero weak coefficients. With all
retained $h(b_i)!=0$, the radical rows solve for their variables
locally. Keep $Y$ fixed. Change the weak coefficients slightly
to make them nonzero, correcting the four core strengths to
maintain all four moments. This also works if some retained
coefficients initially vanish.

With all weak coefficients nonzero, compactness on page thirteen
applies even if some signed total vanishes. In particular the given
solution off $Y=0$ is isolated. Local degree now approximates
it by solutions over generic strengths with the same core
branches. Apply the polynomial identity and take limits twice.

== Uniform small disks

Use (9) for $s<=3$ and choose
$
     E=10^6 (d+2)^3, quad B=100 H E,
$
so that $E_s<=E$ in this range. The center of the polydisk
has the original core strengths and zero weak coefficients.
At any input of maximum distance at most $n^(2-B)$ from that
center, each projected value is within $n^(-2H)$ of some root
of the monic polynomial at the center.

Indeed, for $abs(z)<=R_0$ the polynomial evaluated at $z$ is
bounded by $(2R_0)^m$ over the polydisk. On the complex line
from the center Cauchy's estimate bounds the change by
$
      2 n^(2-B) rho^(-1) (2R_0)^m .
$
At a zero this bounds the modulus of the product of all distances
to the center roots. If $1<=m<=E$ it is less than $n^(-2H m)$.
If $m=0$ there is no such solution. The disks may overlap freely.

#pagebreak()
= Confinement for the full system

Return to all $s$ weak labels. At any solution with $Y!=0$ keep
the core unchanged and write the weak contributions to the three
rows of (1) per unit strength as columns in $cc^3$. Choose a
basis of their span from these columns, maximizing absolute
volume there. There are at most three basis labels. Every column
has coordinates of modulus at most one in that basis by Cramer's
rule. Absorb all other weak terms into those basis strengths.
The retained weak radicals and $Y$ now solve a small system,
whose new strengths have modulus at most $n max_i abs(w_i)$.
At rank zero use the empty subsystem.

Thus throughout
$
       abs(a_i-q_i)<= n^(-B), quad abs(w_i)<= 2 n^(-B)
$
every projected $h(b_i)$ lies in a *fixed union* of at most
$E sum_(j=0)^3 binom(s,j)$ closed disks of radius $n^(-2H)$.
Use all possible small systems at once. Every connected component
has diameter less than $n^(-H)$ for large $n$. Along any continuous
branch inside the chart no projection can therefore move by
$n^(-H)$, irrespective of changes in the maximizing basis.
No lower bound on any determinant or mutual root distance was used.

== The physical region

For real $x!=0$, $Lambda<=C_K max(1,1/norm(x))$ directly from
the coefficients. Increase the constant $C$ in the theorem beyond
$2 C_0 max(1,C_K)$, using this $C_K$.
Then the entire claimed exterior lies in the open chart.
The map $x |-> Y$ is injective there. The physical weak roots
have $z_i>0$. Their squared distance ratios satisfy
$
     h(b_i)=norm(x-P(b_i))^2/norm(x)^2 .
$
All but at most one of these are at least $n^(-10a)$.
For $norm(x)>2 max_i norm(P(b_i))$ use the triangle inequality.
Otherwise use separation at least $n^(-a)$ in the first coordinate
and the upper bound $C_K n^(3a)$ for the site norms.

#pagebreak()
= Counting the signs

Take any finite selection of $N$ physical exterior roots.
Each gives an isolated complex solution in our chart by page
thirteen, even if some signed total vanishes. By local degree
choose one nearby solution for each at a common generic input,
keeping all the selected neighborhoods disjoint and staying
within the bounds of page seventeen. All projected ratios may
be taken within $n^(-H)$ of their physical values and all weak
inverse radii with positive real parts.

For each pattern of weak signs join this input to the signed
input by a path with the core strengths fixed and
$abs(w_i)<2 n^(-B)$. Choose the initial input generic for all
these patterns. Avoid the exceptional sets on page fifteen,
including every $T_epsilon=0$ and $w_i=0$. For distinct endpoints
their complex line meets this finite union of algebraic sets in
finitely many points, so small detours in the open polydisk suffice.
The solutions continue along the path by compactness and
simplicity. At its end change each weak $z_i$ by its chosen sign.
This gives a solution at the original generic input and the map
is injective for each pattern.

Whenever the physical ratio was at least $n^(-10a)$, it stayed
in the right half-plane throughout, so the final sign is recovered
from the real part of the returned $z_i$. More precisely any index
with final $abs(h(b_i))>=n^(-10a)/2$ has a ratio staying in the
right half-plane by the diameter estimate alone. There is at most
one final index below that threshold by comparison with the
starting physical ratios. Thus the ambiguity costs a factor of two
even when different initial roots have different nearest labels.
By (9),
$
                N 2^s <= 2 E_s,
     quad N <= 2 (2d+1+3(s+1))^3 .
$
This proves the exterior theorem. When there are no weak labels
the sign argument is empty and (9) itself suffices.

#pagebreak()
= An obstruction to using just the exterior argument

The small core radius here is a parameter radius at a bounded
point of the *fixed* curve. Arbitrary translations of the center
in space and common similarities are harmless. Rescaling the
parameter of a long integer grid to a bounded interval generally
changes the three spatial coordinates by different factors.
The bounds on $L$ and $L^(-1)$ would then be lost. In particular
this theorem gives no uniform solution on the full integer grid.

What about the remaining ball of radius $C delta$? A real point
there typically has all core squared distances of order $delta^2$.
One might therefore try using the strong labels as denominators
for every weak sign comparison, as in the
#link("maxwell-carrier-weights.typ")[weighted argument]. A complex
test vector can see a different scale. At $t_0=0$ take
$
        x=(0,1/2,ii/2), quad
        (x-p(t)) dot (x-p(t))=-ii t^3+t^4+t^6 .
$
It has a triple contact, while the real point $x=0$ has just
a double one. On a core in $[delta/2,delta]$ the difference in
logarithmic depth per label is $log(1/delta)+O(1)$.
At all weak labels in $[1,2]$ both depths stay bounded. Thus
a full profile test transferring unit mass per weak label onto
the core can lose a multiple of $s log(1/delta)$ when measured
against the real center. This is a calculation about the
geometric profiles. It neither constructs a root at the real
center nor requires that the complex test vector be a lift.

The boundary used in this proof avoids all solutions at one
Taylor scale. It leaves the full interior count open, as well as
the regime of unbounded cancellation order on the core. The
exterior argument, including its use of complex multiplicity
and the power threshold on the weak charges, is a paper proof.
