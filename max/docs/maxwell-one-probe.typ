#set document(title: "One varying charge on a prescribed locus")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.55pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let co = link("maxwell-conditioning.typ")[box and shell cover]
#let mv = link("maxwell-moving-arrays.typ")[moving array argument]
#let ts = link("maxwell-two-strengths.typ")[two varying charges]
#let pc = link("maxwell-packet-curves.typ")[packet estimate]
#let sl = link("maxwell-strength-lines.typ")[strength lines]
#let dd = math.dif
#let dist = math.op("dist")
#let pr = math.op("Pr")

= One varying Coulomb charge

Fix $n>=2$ distinct sites in the unit ball of $RR^3$
with gaps at least $e^(-L)$, $L>=0$. Vary the charge
$t$ at any one site $p_0$. Keep arbitrary real
charges $abs(q_i)<=1$ at all others. Take $t$ uniform
on any interval of length $e^(-H)$, $H>=0$. Count
isolated real equilibria off the sites.

*Consequences.* For $u>=0$ each of the following
bounds holds except with probability at most $e^(-u)$,
with absolute constants $C$.

+ On the zero set of any prescribed nonzero polynomial
  of degree $d$
  the count is at most
  $
                   (n+d)^C (1+L+H+u)^2 .
  $
+ If all but $s$ active sites lie on a line through
  $p_0$, the count in *all of space* is at most
  $
                   2^s n^C (1+L+H+u)^2 .
  $

The same bounds with $u=0$ hold in expectation
after increasing $C$. Neither statement requires
nonsingular zeros. The first applies, in particular,
to every planar array for its equilibria in the plane.

The general theorem below needs no spacing or
strength assumptions. It charges for large individual
terms only after a choice of projection at each
equilibrium. It also gives a finite set of exceptional
parameters independent of the sampling interval.

#pagebreak()
= Choosing an equation

Write $r_i=norm(x-p_i)$ and define
$
  v_0=frac(x-p_0,r_0^3), quad
  v_i=q_i frac(x-p_i,r_i^3) quad (1<=i<n), \
  F_t=t v_0+sum_(i=1)^(n-1) v_i .
$
From now on the sites are arbitrary distinct real
points. All fixed strengths are arbitrary reals and
zero strengths are allowed. Exclude all $n$ sites.

Fix an equation, independently of $t$, using
$
       A=sum_(j=1)^M a_j product_(i=0)^(n-1) r_i^(gamma_(j i)) ,
               quad A ≢ 0 .                       quad (1)
$
Here $M$, the degrees of the real polynomials $a_j$
and the absolute values of the integer exponents
are bounded by $d>=1$. By division by the first
radical monomial assume $gamma_1=0$, doubling
$d$ if necessary.

Let $W$ be any subspace of $FF_2^n$ containing all
$gamma_j$ modulo two after this division. Put
$s=dim W$. Thus one can use just the rank of the
original parity differences. For a single nonzero
polynomial one can take $s=0$.

Count isolated points of the real set
$
                   A(x)=0, quad F_t (x)=0 .                 quad (2)
$
Thus an isolated equilibrium satisfying (1) with value
zero counts even at a singularity of the locus. We
also include points isolated only after imposing
$A=0$. No point on a nonconstant arc of (2) through
it counts. Isolation is tested before imposing any of
the inequalities on the next page.

All results are paper estimates. The proof combines
one exact scalar equation as in the #mv with an
algebraic curve on a cover. We use a real Wronskian
estimate with linear cost in the covering degree.

#pagebreak()
= A local test for large terms

For a set $J$ of nonprobe labels let $rho(J)$ be
the rank modulo $W$ of the list $e_0+e_i$ for
$i in J$, using coordinate vectors in $FF_2^n$.
Fix $L>=0$ and $0<=k<=n-s$. At a point of (2)
require a real vector $w$ with
$
    w dot v_0=1, quad
    rho({ i>=1 : abs(w dot v_i)>e^L }) <= k .               quad (3)
$
The choice of $w$ can use the point and the charges.
Let $Z_k (t)$ count the isolated points of (2) passing
(3). All these counts are measurable by real
quantifier elimination. Use $B=n+d+2$, and absolute
constants $C$ that may increase.

*Theorem.* There is a set $E subset RR$ of at most
$2^n B^C$ numbers such that for every $R>=0$,
$
 dist(t,E)>=e^(-R) quad ==> quad
      Z_k (t)<=2^(s+k) B^C (1+L+R)^2 .                       quad (4)
$
Use infinite distance to the empty set. The set $E$
can depend on the array, (1), $L$ and $k$.

For the sampling on page one take
$R=H+u+log(2^(n+1) B^C)$ with $C$ large enough.
By the union bound and (4),
$
 pr[ Z_k (t)>2^(s+k) B^C (1+L+H+u)^2 ] <= e^(-u) .           quad (5)
$
Here $n+log B$ was absorbed by increasing $C$.
Integration gives the claimed form for the mean.
In particular the sampling interval can be arbitrarily
short, with only a squared logarithmic cost.

When $s+k=o(n)$ and $d,1+L+H$ are $exp(o(n))$,
the mean is subexponential. The exceptional set
can still contain a prescribed value of $t$.

#pagebreak()
= Applications to entire arrays

For $w=v_0/norm(v_0)^2$ one has
$
          abs(w dot v_i)<=abs(q_i) r_0^2/r_i^2 .             quad (6)
$
Under the page one assumptions $r_i>=e^(-L)/2$
except for at most one label. At the other labels
$r_0/r_i<=1+4e^L$. Thus (3) holds everywhere with
$2L+log 25$ in place of $L$ and $k<=1$. This proves
the first consequence. For coplanar sites with both
signs present, suppose the convex hulls of the two
active sign classes are disjoint. Then it covers *all*
equilibria. Indeed off the plane the normal row gives
$sum_i q_i/r_i^3=0$, with $q_0=t$, and the tangential
rows then give $sum_i q_i p_i / r_i^3=0$. Separating
the signs would give the same convex combination
point on both sides. One sign alone also rules out
off-plane equilibria when some charge is active.

For the second consequence let $e$ be the unit line
direction. Use
$
      A=e dot ((x-p_0) times sum_(i=1)^(n-1) v_i) .
$
It vanishes at all equilibria and has form (1) with
$d=max(n,3)$ and only the active off-line labels. Take
$W$ spanned by $e_0+e_i$ for these labels, of
dimension their number. This contains all parity
differences. With any such label $A$ is nontrivial.
Near that site its term has a nonzero linear numerator
in the displacement divided by the distance cubed,
and all other terms are bounded.

If there is no such label, rotation rules out isolated
zeros off the line. On each axial gap the field is
rational with common denominator of degree at most
$2n$. Intervals of identical vanishing give no isolated
zeros. Thus $O(n^2)$ suffices for every $t$.

#pagebreak()
= No global separation is necessary

Write $S={i>=1 : e_0+e_i in W}$. For example
suppose $abs(q_i)<=1$ for $i>=1$ outside $S$.
Take $L>0$. It suffices for (3) that the open balls
$
            B(p_i,frac(norm(p_i-p_0),e^(L/2)-1)),
            quad i>=1, quad i in.not S
$
have overlap at most $k$. This follows from (6)
and the triangle inequality. Thus the line estimate
can hold with $L$ an absolute constant even for
doubly exponentially small gaps. Take the nonprobe
sites on the line at distances $2^(-2^j)$ on one
ray, $j=1,2,...$, and $e^(L/2)=4$. The indicated
balls are disjoint for these sites. The remaining
$s$ active sites can be anywhere off the line.
Inactive sites have no effect on (3).

The freedom in (3) goes further. For instance at any
point $x$ outside the plane of a line and a probe off
it, all terms from the line can be made exactly zero
by projecting normally to the plane through $x$ and
that line. There is no charge for the size of the
projecting vector itself.

== What remains to count

Set
$
       h=(x-p_0) times sum_(i=1)^(n-1) v_i, quad
                         G=A^2+norm(h)^2 .
$
On any open set where $c dot v_0 !=0$ put
$
    T=sum_(i=1)^(n-1) T_i, quad T_i=-frac(c dot v_i,c dot v_0).
$
Then (2) is exactly $G=0$, $T=t$. The equation $G=0$
does not involve $t$. The proof will use $c$ polynomial
in $x$, of bounded degree.

#pagebreak()
= Finitely many projections

Suppose (3) holds. Temporarily remove $S$ and all
labels with $abs(w dot v_i)>e^L$. Their union has
rank at most $k$ modulo $W$ under the rule for
$rho$. In the span of the remaining
vectors including $v_0$ choose a basis containing $v_0$
of largest absolute volume among such bases. In
the expansion of each remaining vector the coefficient
at any other basis vector is at most one in modulus,
by replacing that vector in the basis. Applying $w$
to the expansion gives a bound $3e^L$ on the modulus
of the coefficient at $v_0$.

Choose $c$ annihilating the other basis vectors
and with $c dot v_0!=0$. For two other basis labels
take the cross product of the displacements to their
sites. For just one, with displacement $y=x-p_j$, take
$
                 c=(norm(y)^2 I-y y^top)(x-p_0).
$
For none take $c=x-p_0$. These choices work by
independence. The $T_i$ on the retained labels are
the negatives of the coefficients just bounded.

For each of these $O(n^2)$ polynomials $c$ list all
sets occurring as
$
    K={i>=1 : i in.not S, abs(T_i)>3 e^L}, quad
                        rho(K)<=k .
$
There are at most $B^C$ sets per $c$. Indeed $T_i^2$
is rational of bounded degree, so use the polynomial
sign bound in #sl in three variables.
Away from the sites and $c dot v_0=0$ this includes
points on the threshold.

Every point passing (3) is thus covered by some
$(c,K)$ for which $c dot v_0!=0$ and
$
                 abs(T_i)<=3e^L quad (i in.not S union K, i>=1).  quad (7)
$

#pagebreak()
= Smooth sheets through every zero of $A$

Every zero of (1) lies on one of at most $B^C$ sheets
$
           Y={D=0, nabla D!=0}, quad D=partial^alpha A,
                      quad abs(alpha)<=B^C .                  quad (8)
$
We always work off the sites. To see this, the order
of $A$ is finite at every point by real analyticity
and connectedness. Restrict to a real line preserving
that order. Write $Q_i=r_i^2$. On the line choose
$m<=d$ summands forming a basis of the list in
(1) over the real constants. The basis Wronskian is
nonzero as a germ.
Indeed by constant changes of basis one can arrange
distinct initial orders, giving a nonzero Vandermonde
in the first coefficient of the determinant.

Factor the radical power from each column. The
remaining determinant is rational of degree at most
$B^C$ with regular denominator. In fact with
$P=product_i Q_i$, one may take denominator
$P^j$ at derivative order $j$, and numerator degree
at most $d+2n j$. This follows by the product rule
using logarithmic derivatives of the form
$sum_i gamma_(h i) Q_i'/(2Q_i)$.
Thus the Wronskian has order at most $B^C$. Replacing
one basis element by $A$ with nonzero coefficient
there changes it by a nonzero constant. The column
containing $A$ gives order at least
$op("ord")(A)-m+1$. This proves a $B^C$ order bound.
Take a partial derivative one order short of a
nonzero derivative of least order to obtain (8).

In three variables $D$ is likewise a sum of the
same radical monomials times rational coefficients
of degrees at most $B^C$ with denominators powers
of $P$.

#pagebreak()
= Regular levels to be estimated

Fix a choice of $c,K,D$. On $Y$ restrict to the open
subset $c dot v_0!=0$. Except at finitely many values
of $t$ we can assume $T=t$ cuts this surface regularly.
A degree estimate for these exceptions comes later.

At an isolated point of (2) on this open subset the
curve $T=t$ on $Y$ has an isolated real zero of $G$.
Indeed every zero of $G$ on it satisfies (2), even
though $Y$ may contain other points with $A!=0$.
On arbitrarily short intervals of the curve around
the point $G$ takes a positive value. Thus each such
point is recovered locally from
$
                Y_lambda={x in Y : c dot v_0!=0, G=lambda}
$
at the same target $T=t$ for every sufficiently small
$lambda>0$. Use disjoint neighborhoods
for any finite sample. This is why (2) is tested for
isolation before the inequalities.

Take any regular value $lambda$ of $G$ on the open
surface. Then $Y_lambda$ is a smooth curve, possibly
empty. On it use any Borel subset $U$ satisfying
$
                abs(T_i)<=5e^L quad (i>=1, i in.not S union K).
$
Let $N(t)$ count all preimages of $t$ under $T$ in
$U$, allowing infinity. For every interval $I$ of
length $ell in (0,1]$ we will prove
$
  frac(1,ell) integral_I N(t) dd t
       <= 2^(s+k) B^C (1+L+log(1/ell))^2 .                  quad (9)
$
The proof needs no regularity of $T$ on this curve.
One may use the completed Lebesgue measure. We apply
(9) only to compact semialgebraic restrictions.

#pagebreak()
= Approximation on each region

Use the $O(n)$ boxes and shells of the #co for all
$n$ sites. On a box take $R_i$ equal to the distance
to site $i$ from its center. On a shell about site
$a$ take $R_i=r_a$ for inner sites and
$R_i=norm(p_i-p_a)$ for outer sites. Then
$
           z_i=Q_i / R_i^2 -1, quad abs(z_i)<=0.21
$
including the probe. We can keep $r_a$ as one more
radical in the algebraic calculation.

Write $b=c dot (x-p_0)$. On this region for each
$i>=1$ outside $S union K$, replace
$
      T_i=-q_i frac(c dot (x-p_i),b) (r_0/r_i)^3
$
by $P_i$, using instead of the distance ratio cubed
$
             (R_0/R_i)^3 P_m^+ (z_0) P_m^- (z_i) ,
$
where $P_m^plus.minus$ are the Taylor polynomials
of $(1+z)^(plus.minus 3/2)$ at zero through degree
$
             m=ceil(C (1+L+log(n/ell))) .
$
Both errors in the powers are at most $C 2^(-m)$
by the binomial series. Both powers are bounded
above and away from zero. Consequently on $U$,
$
        abs(T_i-P_i)<= C 2^(-m) abs(T_i)<=ell/n .
$
This relative error also holds at a zero term. We
never approximate the possibly large terms on
$S union K$. Put
$
         E_i=T_i-P_i, quad
         P=sum_(i in S union K) T_i+sum_(i>=1, i in.not S union K) P_i .
$

#pagebreak()
= Slicing the integral

The integral in (9) before division by $ell$ is the
integral of $abs(dd T)$ on $U inter T^(-1) (I)$. This
is ordinary one-dimensional change of variables
on a disjoint measurable subdivision of the regular
part into injective pieces. Critical values are null
by Sard's theorem. We may sum upper bounds over
the regions, using the separate formulas there.
On each region use
$
                 abs(dd T)<=abs(dd P)+sum_i abs(dd E_i) .
$
The range of each map $f=P$ or $E_i$ on the part in
question is in an interval of length at most $3ell$.
No derivative estimate on errors is needed.

By the same change of variables it suffices to bound
the number of regular preimages of any value $z$ of
each $f$ on $Y_lambda$ in its region. Enlarge $W$ by
the parities $e_0+e_i$ for $i in S union K$, by $e_a$
on a shell about $a$ and by $e_0+e_i$ in the case of
$E_i$. The enlarged space has a basis $u_1,...,u_l$
with $l<=s+k+2$ by the test on $K$. Introduce the positive roots
$
             z_j^2=product_i Q_i^(u_(j i)), quad
                          u_(j i) in {0,1} .                quad (10)
$
On this graph $D=0$ and $f=z$ are polynomial equations
after clearing nonvanishing denominators, as detailed
on the next page.

At a regular preimage the graph equations and these
two equations have independent differentials. They
cut out a smooth algebraic curve locally. Indeed
in the three free coordinates $dd D,dd G,dd f$ are
independent there. Thus $G-lambda$ has nonzero
derivative on this algebraic curve.

#pagebreak()
= Degrees on the graph

For any exponent vector $gamma$ reducing into the
enlarged space take
$
   gamma=sum_j epsilon_j u_j + 2 h, quad epsilon_j in {0,1} ,
$
with $h$ integral. On positive roots we have
$
       product_i r_i^(gamma_i)
               =(product_j z_j^(epsilon_j)) product_i Q_i^(h_i).
$
In particular all radical factors in $D$ use this
formula with $abs(h_i)<=B$. The same is true of
$(r_0/r_i)^3$ for every ratio kept exact and of the
extra radius $r_a$ on a shell. Thus the two cleared
equations have degrees at most $B^C$ and $B^C m$,
respectively. Indeed for $f$ we substitute rational
expressions of degrees at most $B^C$ into the Taylor
formula of degree $O(m)$ in each term, and taking
a product of the at most $n$ input denominators in
a sum suffices.

== An additional intersection

For any further polynomial of degree at most
$B^C m$ the total number of isolated complex
intersections of the three equations on (10)
where all $z_j!=0$ is at most
$
                         2^l B^C m^2 .                       quad (11)
$
As in the #pc substitute $z_j=y_j^n$. Each such
intersection gives $n^l$ distinct isolated intersections
since the change is locally invertible. Equations
(10) have become equations of degree at most $2n$.
The other three degrees increase by at most a factor
$n$ each. Apply affine Bézout and divide by $n^l$.

#pagebreak()
= Counting on the small cover

Use coordinates $y$ in $RR^(3+l)$, including just the
$l$ extra roots. Take the smooth locus $C_*$ cut out
by (10) and the two cleared equations of the last
page with independent gradients. Require
all $Q_j>0$, the adjoined roots positive and all
denominators nonzero. Ignore the box or shell
inequalities. We claim that the number of transverse
zeros of $G-lambda$ here is bounded by (11).

The distinction between $2^l$ and its square matters
when $s$ is a positive fraction of $n$. Compare the
complex #pc. We only need real roots for this claim.

Let $V$ be the tangent field given by signed maximal
minors of the Jacobian of the $l+2$ equations. It
never vanishes on $C_*$ and its degree is at most
$B^C m$, using the original graph equations in
$x,z_1,...,z_l$. The powers on the previous page
were used only for Bézout.

== Counting intervals

In particular, after excluding the zeros of any
$B^C$ additional polynomials of degrees at most
$B^C m$, the number of connected components of the
remaining open part of $C_*$ is at most (11).
To see this write all inequalities as sign conditions
on nonzero polynomials $b_j$, including the additional
ones, all denominator tests and $norm(V)^2$. On the
open part consider
$
        U_a (y)=norm(y)^2+sum_j b_j (y)^(-2)+a dot y .
$

#pagebreak()
= Critical points and Wronskians

On each component $U_a$ attains its minimum. Its
sublevel sets are compact there, since they stay
bounded and away from every excluded zero and
components are relatively closed. For generic
$a$ all critical points are nondegenerate. Indeed
$V U_a=0$ is a smooth incidence equation with
nonzero derivative in the parameters. Regular
values of the projection to $a$ give the assertion
by Sard's theorem. After clearing the denominators, $V U_a$ has
degree at most $B^C m$. Each such critical point
is a simple complex intersection, proving the
component bound.

Now expand $G-lambda$ into $M<=B^C$ terms
$
                  g_j=H_j product_i Q_i^(e_(j i)/2) ,
$
with polynomial coefficients of degree at most
$B^C$ and integer exponents of absolute value
at most $B^C$. As in the #mv, perturb the $H_j$ by
independent real polynomials of degree at most
$M-1$ in $y$. Any finite sample of transverse zeros
persists under sufficiently small perturbations.

Write the perturbed terms as $g_j$ again and use
the prefix determinants
$
           W_h=det ( V^(a-1) g_j )_(1<=a,j<=h)
                       quad (1<=h<=M).
$
The perturbation can be taken so none is identically
zero on any component of $C_*$. Indeed choose one
point per component. At that point some linear
coordinate has nonzero derivative along $V$, so
its powers from zero through $M-1$ allow arbitrary
jets through order $M-1$ of each term, the radical
factor being nonzero. Each determinant test is a
nonzero polynomial condition on the perturbation
and there are only finitely many tests.

#pagebreak()
= Cutting at the determinants

Factor the radical product from each column. Each
remaining determinant is rational with regular
denominator and numerator degree at most $B^C m$.
Indeed the logarithmic derivative of a product along
$V$ is
$
                 sum_i e_(j i) frac(V Q_i,2 Q_i).
$
Taking a further derivative increases the power of
$product_i Q_i$ in the denominator by at most one
and adds at most $B^C m$ to the numerator degree.
Expansion using common denominators gives the
asserted degree.

The zeros of each numerator on $C_*$ are isolated
complex intersections. Otherwise it would vanish
on a smooth complex germ there, hence on the real
component by analyticity. Thus the total number
of cut points and of remaining intervals is bounded
by (11), using the component argument and making
one extra cut on each remaining circle if necessary.

On each interval any linear combination of the
perturbed terms with coefficients not all zero
has at most $M-1$ distinct zeros. Indeed $g_1$ is
nonzero. Divide by it and differentiate along $V$.
The new list $V(g_j/g_1)$ for $2<=j<=M$ has prefix
determinants of size $h$ equal to $W_(h+1)/g_1^(h+1)$
by the product rule. Induction and Rolle's theorem
give the assertion, with constant quotients handled
directly. Include the cut points at unit cost and
then return to any finite sample of original transverse
zeros. This proves the transverse zero bound.

Returning to the integral, sum over all $f$ and all
regions and divide by $ell$. Since $l<=s+k+2$, (11)
gives (9) with the squared logarithm asserted there.

#pagebreak()
= A finite exceptional set

For the fixed choice of $c,K,D$ continue to work
on $Y$ with $c dot v_0!=0$. The following finite
lists will be used.

+ Take all critical values of $T$ on this surface.
+ At a regular level $lambda$ take all critical values
  of $T$ on $Y_lambda$.
+ For this $lambda$ restrict $Y_lambda$ to a compact
  set $U$ by the inequalities
  $
        norm(x)^2<=M, quad Q_i>=1/M quad (0<=i<n), \
        norm(nabla D)^2>=1/M, quad b^2>=1/M, \
        T_i^2<=theta e^(2 L) quad (i>=1, i in.not S union K).
  $
  Use $M>1$, $16<theta<25$, where each threshold
  is a regular value of its individual function
  on $Y_lambda$. Arbitrarily large such $M$ exist
  by Sard's theorem, and one may also pick such
  a $theta$. Include the values of $T$ at all points
  of $Y_lambda$ on any of these equalities.

Each list contains at most $2^n B^C$ values. To check
this use the full graph of the $n$ roots over the
three coordinates. On its complexification work
where all roots and $b$ are nonzero. Rational
expressions for $D,G,T$ and their first derivatives
in $x$ there have degrees at most $B^C$. Indeed
$dd r_i=dd Q_i/(2r_i)$. This gives the same bound
for the cutoff expressions and their derivatives.
Throughout, use the complex polynomial extensions
of squared norms from the real calculation.

#pagebreak()
= Bounding the lists

For the first list impose $D=0$ with $dd D!=0$,
and require all two-row minors of the differentials
of $D,T$ to vanish. For the second impose also
$G=lambda$ with $dd D,dd G$ independent and use
the vanishing of the three-row determinant for
$D,G,T$ in place of the two-row test. On each
irreducible component of the respective critical
locus $T$ is constant. Indeed its differential
annihilates the tangent space on the smooth part
of that component, so it is constant on a smooth
open germ and then on the component. For the third
list impose one equality in addition to $D=0$,
$G=lambda$. The points needed are isolated complex
intersections by the three independent differentials.

After clearing denominators we have the $n$
quadratics and only a bounded number of equations
of degrees at most $B^C$ per test. The open conditions
just select parts of components. The sum of degrees
of all irreducible components before these selections
is at most the product of the degree bounds, by
successive Bézout, keeping a component unchanged
when an equation vanishes on it. This proves the
list bounds, including the sum over the cutoffs.

On the complement of these values the number of
preimages in $U$ is locally constant by compactness
and the inverse function theorem. Thus at distance
at least $rho$ from the lists, $0<rho<=1$, we may
apply (9) on the interval of length $rho$ centered
at the target. We obtain the pointwise bound
$
      N(t)<= 2^(s+k) B^C (1+L+log(1/rho))^2 .              quad (12)
$

#pagebreak()
= Returning to the prescribed locus

Take a sequence of positive regular values
$lambda_j$ tending to zero, with compact restrictions
as above and $M_j$ tending to infinity. For each $j$
combine the three lists. Take a subsequence on
which the length of the combined list is constant
and each entry converges in the extended real line.
Keep all finite limits. These include the fixed
critical values on the surface. Repeat for all the
$B^C$ choices of $c,K,D$ and use their union for $E$.

Suppose $dist(t,E)>=e^(-R)$. For each choice the
distance to its lists along the subsequence is
eventually at least $rho=e^(-R)/2$. Thus (12) holds
there with this $rho$. Fix any finite sample of the
target points counted in (4). Assign each a choice
as on pages six and seven. For one choice all assigned
points have disjoint small neighborhoods where
the strict versions of the compact restrictions
hold for all large $j$, by (7) and (8). The level
argument on page eight recovers at least one
preimage of $t$ in each such neighborhood, since
$t$ is a regular value on the surface. Equation (12)
bounds this part of the sample. Summing proves (4).

== Limits

Compared with #ts, only one strength varies. We
need one prescribed equation on a small radical
cover to reach the curve estimate. Without it
two exact angular conditions remain after a scalar
slice. A general spatial bound of this form from
one probe, and a deterministic bound at every
parameter even on the indicated loci, do not follow.
In particular, the prescribed equation cannot be
chosen after sampling $t$ while keeping a common
exceptional set by this proof.
