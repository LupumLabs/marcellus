#set document(title: "Expected zero counts by choosing a largest minor")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.0pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let strip = link("maxwell-parabolic-strip.typ")[two-contact argument]
#let reflect = link("maxwell-reflected-strip.typ")[opposite reflected charges]
#let hull = link("maxwell-distance-hull.typ")[distance hull]
#let EE = math.bb("E")

= Expected counts by a largest minor

Suppose a system of equations is linear in its
parameters and each column uses only a bounded number
of square roots. We bound the expected number of
zeros by a polynomial times a pointwise sum over
signs. The estimate allows a different region or
weight on each sheet. An arbitrarily small column
can restore the required rank at no cost in the count.

The proof solves for parameters using a largest
minor and integrates the complex Jacobian. Each term
in its expansion uses only a bounded number of radicals.
The other signs can then be summed at fixed position,
even though the positions of the solutions depend
on all the signs.

== Application to signed charges

Place charges on $(t,t^2,0)$ in real three-space.
Count the off-plane zeros of the Coulomb field.
The #strip gives a subexponential bound with two
types of contact quartets. We obtain a polynomial
bound when the angular gap there is fixed. For pairs
used at the reflected contacts, an inverse polynomial
lower bound on the sum of the strengths suffices.

There is also a polynomial estimate when *all* pair
sums and position errors approach zero at an arbitrary
common scale, with a separation on the direction.
The contact calculation behind it involves both
the even and the odd rows of the field. For exact
opposite strengths see #reflect.

These are paper results. The application uses
polynomial size and separation hypotheses, with
a separate smaller tolerance for errors of reflection.
It does not give the estimate for general configurations.

#pagebreak()
= A weighted estimate

Fix positive integers $d,c$. Take $n$ polynomials
$Q_i$ of degrees at most $c$ on $CC^d$. Work on
$
     cal(X)={ (x,r):x in CC^d, r_i^2=Q_(i)(x)!=0 } .
$
Let $A(x,r)$ be a $d$ by $N$ matrix with $N>=d$.
In each column allow rational functions of $x$ and
at most $c$ of the $r_i$, with numerators and
denominators of degree at most $c$. The set of
allowed radicals can differ between columns.
Take any open part $Omega$ where all denominators
are nonzero and the matrix has rank $d$.

Give $Omega$ a nonnegative Borel weight $W$ with
$
              sum_(r:(x,r) in Omega) W(x,r)<=M              quad (1)
$
for every position. Take independent complex
parameters $b_i$ with densities at most $D$ for
plane area and $abs(b_i)<=R$ almost surely.

*Theorem 1.* Almost surely the solutions of
$A(x,r)b=0$ in $Omega$ are simple, and
$
 EE sum_("solutions") W(x,r)
                  <= C N^(3d) D^d R^(2d) M                  quad (2)
$
for $C$ depending only on $d,c$.

For example suppose $n=2m$ and keep just one
relative sign per pair at each position. The
expected number there satisfies (2) with $M=2^m$.
At fixed angular gap a cycle product will give a
polynomial $M$ even with all signs present. No lower bound is needed
on a minor anywhere in the statement.

#pagebreak()
= Choosing the columns

Use a fixed ordering to break ties among minors.
At each point take a set $J$ of $d$ columns with
largest absolute determinant. The selected sets
are Borel. On the open set where $A_J$ is invertible
write
$
                  C=A_J^(-1) A_(J^c).
$
By Cramer's rule, on the region selecting this $J$
we have $abs(C_(i j))<=1$ for every entry.

Fix the parameters $b'$ on $J^c$. The equation
prescribes
$
                          b_J=-C b' .
$
The map on the right is holomorphic in the
position coordinates of any local sheet. Almost
every target is a regular value by Sard's theorem.
At such a solution its derivative is invertible,
which is equivalent to simplicity for the original
equations by multiplication by $A_J$. Use Fubini,
a countable atlas and the finite list of choices
of $J$ to obtain the assertion almost surely.

By change of variables the conditional expectation
on the selected region $E_J$ is bounded by
$
             D^d integral_(E_J) W abs(det partial(C b'))^2 dif x ,
$
where $dif x$ is Euclidean volume pulled back from
the position coordinates and $partial$ is the
complex Jacobian. Indeed discard critical values,
partition the regular set into countably many
measurable pieces of injectivity and use the
ordinary real Jacobian on each. This also proves
the formula for a weight on an arbitrary Borel
subset. In particular no compactness of the
position range is required.

#pagebreak()
= A bounded number of radicals

For each ordered list $j_1,...,j_d$ from $J^c$,
allowing repetitions, put
$
           F=(C_(1 j_1),...,C_(d j_d)).
$
Expand by rows and apply Cauchy–Schwarz to get
$
    abs(det partial(C b'))^2
      <= N^d R^(2d) sum_(j_1,...,j_d) abs(det partial F)^2 .
$
When there are no remaining columns the determinant
is zero. Each $F$ uses at most $2d c$ radicals, those
on the pivot columns and the chosen list. Pass
to the graph retaining only these radicals, with
the denominators for $F$ nonzero. The Jacobian
is unchanged by forgetting the other radicals,
since both graphs use the same local coordinates.

Over any point of this smaller graph the sum of
the selected weights is at most $M$ by (1).
Thus the integral of $W abs(det partial F)^2$ over
$E_J$ is at most $M$ times the unweighted integral of
$abs(det partial F)^2$ on the smaller graph where
all entries of $F$ have modulus at most one.
In applying the bound one may simply sum first over
finite fibers in the position coordinates.

This last integral is at most a constant depending
only on $c,d$. Indeed over almost every value in the
unit polydisk there are only that many preimages.
They are isolated, and after adjoining at most
$2d c$ radical equations and clearing nonzero
denominators the degrees are bounded in terms of
$c,d$ alone. Apply Bézout to the isolated points
and use change of variables again. There are at most
$N^d$ lists and $N^d$ choices of $J$, giving (2).

#pagebreak()
= Local averaging at one input

Suppose now the equations are holomorphic in the
parameters, there is a full list of finitely many
simple solutions on a nonempty Zariski open set of
parameters, and we have a weight $W$ independent of
the parameters. Assume that in a neighborhood of
a closed parameter polydisk the weight is bounded
and continuous on solutions, subharmonic along
holomorphic disks of solutions. We take the full
radical graph for $Omega$ and suppose the count on
the good set is constant.

On the good set the trace, meaning the sum of $W$
over solutions, is locally subharmonic on complex
coordinate lines by continuation of the solutions.
It is bounded and on each such line through a good
point only finitely many values are excluded.
The area submean inequality holds on disks centered
there by removability. Thus the trace at a good
center is bounded by its polydisk mean, applying
this inequality one coordinate at a time. One can
set the trace to zero on the exceptional set for
these integrations.

When the hypotheses of Theorem 1 hold and $W$ on
solutions has a Borel majorant satisfying (1), the mean on a product
of disks of common radius $epsilon$, with parameter
moduli at most $R$, is bounded by
$
                   C N^(3d) (R/epsilon)^(2d) M .             quad (3)
$
Use the uniform area distributions. If the center
is exceptional, use nearby good centers with a
uniform bound and small fixed slack on the disks.
By conservation of number and continuity this
bounds the sum over isolated solutions at the given
center with multiplicities. Indeed work first with
a finite selection and disjoint neighborhoods.
These conclusions need subharmonicity only along
solutions. In (1) only the pointwise bound matters.

#pagebreak()
= A class on the parabola

Fix $A,B>=1$ and take $n$ sufficiently large,
$
 abs(t_i)<=1, quad abs(t_i-t_j)>=n^(-A) quad (i!=j),
       quad n^(-A)<=abs(q_i)<=1 .                             quad (4)
$
For each quartet $I$ of distinct labels with
$abs(sum_(i in I)t_i)<=n^(-B)$ impose one of the
two conditions below.

+ *Angular.* For a given $0<delta<=1$ require
  $
      min_(sigma in {plus.minus 1}^I)
           abs(sum_(i in I) sigma_i sqrt(1-t_i^2))>=delta .
  $
+ *Reflection.* The quartet splits into two
  pairs, each with $abs(t_i+t_j)<=epsilon$, where
  $
                        epsilon=n^(-C_0/delta).
  $
  At least one of these pairs has
  $abs(q_i+q_j)>=n^(-A)$.

If the angular condition is used, assume
$
                delta>=C_1 h log n ,
$
where $h$ is the maximum gap of the ordered
$arccos t_i$ including the endpoints $0,pi$.
Otherwise use $delta=1$ without any mesh hypothesis.

*Theorem 2.* For sufficiently large $C_0,C_1$
depending only on $A,B$, every physical equilibrium
off the site plane is complex isolated on the positive
lift, and the count with local multiplicities is
$
                       n^(O_(A,B)(1/delta)).                   quad (5)
$
The pairs need not be disjoint from other quartets.
At this tolerance each label has at most one partner
by (4). No matching of the entire array is required.

#pagebreak()
= A normalized condition near cancellation

There is a second version, retaining (4). Take
$n=2m$ labels in pairs and write
$
       t_(i,+)=a_i, quad t_(i,-)=-a_i+sigma beta_i, \
       q_(i,+)=b_i+sigma D_i, quad q_(i,-)=-b_i+sigma D_i ,
$
where $0<a_i<=1$, $abs(beta_i),abs(D_i)<=1$ and
$0<sigma<=epsilon$. In particular
$abs(b_i)>=n^(-A)/2$. Keep the tests on quartets and
mesh of page six, replacing the pair sum condition in
the reflection case as follows.

For the two pairs $i,j$ of that quartet put
$
 A_l=a_l b_l, quad U=a_i^2-a_j^2, quad
                       B_*=frac(beta_i-beta_j,U), \
                    E_l=frac(D_l,A_l)-frac(B_*,2)
                                quad (l=i,j).
$
Require
$
 max(abs(beta_i+beta_j), abs(A_i^2 E_i^3-A_j^2 E_j^3))
                                    >=n^(-A) .               quad (6)
$

*Theorem 3.* The conclusion (5) holds under these
hypotheses, with no lower bound on $sigma$.

For example choose $a_i$ separated in $[1/3,2/3]$
on a grid of spacing $n^(-10)$ so that all zero sums
of four distinct signed nodes $plus.minus a_i$ are
reflected. Choose independently and use a union bound.
Each unwanted coincidence or zero sum excludes at
most one choice of a variable with nonzero coefficient.
Take $b_i=1/2$, $B>10$ and no angular condition.
One can set $beta_i=0$, $D_i=1/2$, when (6) follows
for fixed large $A$ from the gaps. Or take
$beta_i=1$, $D_i=0$. All $binom(m,2)$ quartets are
tested for sufficiently small $sigma$ in either case.

#pagebreak()
= Positions and choice of disks

Use the three monic coefficients $X,Y,D$ with
bilinear squares
$
 Q(T)=T^4+(1-2Y) T^2-2 X T+D, quad r_i^2=Q(t_i)!=0 .
$
For variable strengths $c_i$ impose
$
              sum_i frac(c_i,r_i^3) (1,t_i,t_i^2)=0 .         quad (7)
$
Where $Z!=0$, $D=X^2+Y^2+Z^2$, these are exactly
the Coulomb field equations by invertible row
operations. Projection is locally invertible and
has at most two preimages. We allow all monic
solutions, including positions with $D=X^2+Y^2$.

For Theorem 2 vary the strengths independently,
$c_i=q_i z_i$. For Theorem 3 take
$
 c_(i,+) &= q_(i,+) z_i + sigma w_i , \
 c_(i,-) &= q_(i,-) z_i + sigma w_i .
$
All $z_i,w_i$ are independent in disks of radius
$n^(-C_2)$ about one and zero respectively. Allow
twice this radius for slack. With $C_2$ sufficiently
large depending on $A$, (4) for strength magnitudes
and the required lower bounds on the marked pair sums
persist up to factors of two in Theorem 2.

The second parameter map can have arbitrarily small
determinant. It gives $b'_i=b_i z_i$, $D'_i=D_i z_i+w_i$ with
$abs(D'_i)<=2$, and preserves all bounds in (6)
up to a factor of two. Indeed the denominators at
the centers are bounded below by inverse powers
from (4), including $abs(U)$ on page seven. Both
parameter maps have full rank. In Theorem 3 the
determinant on each pair is $2 sigma b_i$.

#pagebreak()
= Small distances and displacement

Use
$
 S=max(1,abs(X),abs(Y),abs(D)), quad
 u=abs(X)/S, quad d=min_i abs(Q(t_i))/S .
$
The letter $d$ here denotes a distance ratio.
Write $P=n^(O_(A,B)(1))$ for bounds allowed to
increase from line to line. We use the geometry
on pages four and five of the #strip, equivalently
page four of #reflect for monic coefficients.

Whenever $d$ is below a sufficiently small fixed
inverse power the lifts of (7) have a unique quartet
$I$ with
$
   S<=P, quad d<=abs(Q(t_i))<=P d quad (i in I), \
    abs(Q(t_j))>=1/P quad (j in.not I), quad
        Q=product_(i in I) (T-t_i)+O(P d) .                   quad (8)
$
For completeness, use the three smallest moduli
to invert their Vandermonde columns. Then the fourth
modulus is at most $P$ times the first. Interpolation
of the cubic difference gives error $O(P d S)$.
The coefficient norm of $Q$ is comparable to $S$,
so absorb this error. The other assertions follow
by the node gaps. At real physical solutions $d$
has a fixed inverse polynomial lower bound, since
two small distances would contradict separation.

Take $tau=n^(-F)$ and $eta=n^(-G)$ with $F$ large,
then $G$ sufficiently large compared to $F$.
All powers in (8) are independent of these choices.
At $d<=2tau$, the cubic coefficient in (8) gives
the test $abs(sum_(i in I)t_i)<=n^(-B)$. If also
$u<=2eta$, the quartet is reflected. Indeed the
even-polynomial comparison on page five of the
#strip bounds its angular minimum by
$O((eta+P tau)^(1/8))$, less than $delta$ since
$delta>=1/n$.

#pagebreak()
= A collar with agreeing signs

On $u<=2eta$, $d>=tau/2$ require for every relevant
pair $a,b$ that
$
                       abs(r_a/r_b-1)<1/2 .                  quad (9)
$
Use all pairs with $abs(t_a+t_b)<=epsilon$ in
Theorem 2, and the given pairs in Theorem 3.
The squares here need not be real, but
$
             abs(Q(t_a)-Q(t_b))<=C S(u+epsilon) .
$
Thus each ratio is close to either one or minus
one, so agreement (9) has no boundary in this region
and holds for physical lifts there.

In Theorem 2 there are no solutions of (7) with
(9) on
$
              u<=2eta, quad tau/2<=d<=2tau .                quad (10)
$
Indeed take the reflected quartet on page nine.
Write its two pairs $a,b$ and $i,j$, with the lower
bound on $abs(c_a+c_b)$. Their levels $t_a^2,t_i^2$
are separated by an inverse polynomial, using (4)
and the partner of $i$. By (9),
$
     abs((r_a/r_b)^3-1)<=C(eta+epsilon)/tau
$
and likewise for the second pair. Test (7) by
$T^2-t_i^2$. The contribution of $a,b$ is
$
  frac((t_a^2-t_i^2)(c_a+c_b),r_a^3)
              +O(P tau^(-5/2)(eta+epsilon)) .
$
The leading term has modulus at least
$tau^(-3/2)/P$. The $i,j$ contribution is at most
$P epsilon tau^(-3/2)$, and the exterior costs $P$.
Here the powers in $P$ are independent of $F,G,C_0$.
Taking these successively large proves the claim.

#pagebreak()
= Moving the two pairs

In Theorem 3 we will use two possible thresholds
$tau$ and $tau_2=n^(-F_2)$ with $F_2>F$, chosen
before $G$. Write $t$ for either threshold on this
and the next three pages. We use the same agreement
test down to $d>=tau_2/2$. Assume (10) with $t$ in
place of $tau$. Drop primes on the perturbed $b_l,D_l$
from page eight. The two pairs of the reflected
quartet are now $i,j$. Use $l$ for any pair and put
$
   u_l=a_l^2, quad xi_l=(2 u_l+1-2Y)/2, quad
   R_l=u_l^2+(1-2Y)u_l+D, quad s_l^2=R_l .
$
On the active pairs $t/P<=abs(R_l)<=P t$ by (8)
and $abs(X)<=P eta$. On the others
$1/P<=abs(R_l)<=P$. Choose the signs of $s_l$
so both radicals are close to $s_l$ in relative
error, by (9). In particular
$
 r_(l,+)^2 &= R_l-2a_l X , \
 r_(l,-)^2 &= R_l+2a_l X-4a_l xi_l sigma beta_l
                             +O(P (sigma^2+sigma abs(X))) .
$
Let $K_l$ denote the pair contribution to the first
row of (7). Write $A_l=a_l b_l$ as on page seven.
The expansion of $(1+z)^(-3/2)$ through first order
with quadratic remainder gives
$
 frac(s_l^3 K_l,2)=sigma D_l
       +3 A_l frac(X-xi_l sigma beta_l,R_l)
       +O(P frac((abs(X)+sigma)^2,t^2)) .                     quad (11)
$
Indeed the linear terms from the two powers have
opposite coefficients $b_l,-b_l$ before summation.
On the exterior we can replace $t$ by one in the error.

#pagebreak()
= The size of the displacement

The third-row contribution differs from $u_l K_l$
by at most $P sigma t^(-3/2)$ by (4) and the
change of the squared negative parameter.
The two columns $(1,u_i),(1,u_j)$ have an inverse
of polynomial norm. Since every exterior $K_l$ has
modulus at most $P(sigma+abs(X))$, the two even
rows yield for $l=i,j$
$
        abs(K_l)<=P (abs(X)+sigma t^(-3/2)) .
$
Using (11) and $abs(A_l)>=1/P$ gives
$
  frac(abs(X),t)<=P ( frac(sigma,t)+abs(X)t^(3/2)
                       +frac((abs(X)+sigma)^2,t^2)) .
$
For sufficiently large $F$ and then $G,C_0$
large after $F_2$, absorb the terms involving $abs(X)$
on the right, using $abs(X)<=P eta$ and
$sigma<=epsilon$. Hence
$
                         abs(X)<=P sigma .
$

In the odd row the contributions on the active pairs
are now
$
         2 A_l/s_l^3 + O(P sigma t^(-5/2)).
$
This follows from the relative changes $O(P sigma/t)$
in the radicals and $O(sigma)$ changes in the other
factors. The exterior terms are bounded by $P$.
Consequently
$
 abs(A_i/s_i^3+A_j/s_j^3)<=P, quad
 abs(A_i^2/R_i^3-A_j^2/R_j^3)<=P t^(-3/2) .                   quad (12)
$
The second estimate uses factorization of a difference
of squares. It does not require a choice of a cube root.
All powers in $P$ in these computations can be fixed
before $F,F_2,G,C_0$.

#pagebreak()
= The separated quantities

The difference of the third-row contribution from
$u_l K_l$ is exactly
$
     (-2a_l sigma beta_l+sigma^2 beta_l^2)
                 frac(-b_l+sigma D_l,r_(l,-)^3).
$
On the two active pairs this is
$2 sigma beta_l A_l/s_l^3+O(P sigma^2 t^(-5/2))$.
On the exterior all even contributions are $O(P sigma)$.
Use (12) to eliminate one active contribution from
the difference terms. Then
$
 K_i+K_j&=O(P sigma), \
 U K_i&=-2 sigma (beta_i-beta_j) A_i/s_i^3+O(P sigma).
$
Thus for both $l=i,j$,
$
    K_l=-2 sigma B_* A_l/s_l^3+O(P sigma).
$
Inserting this into (11) and dividing by $sigma$
gives
$
    3 X/sigma=3 beta_l xi_l-(D_l/A_l+B_*) R_l
                                      +O(P t^(5/2)).
$
Here and above we can take $sigma<=t^5$ by choosing
$C_0$ after $F_2$. The errors use no inverse power of
$sigma$.

Finally
$
 2 xi_i=U+(R_i-R_j)/U, quad 2 xi_j=-U+(R_i-R_j)/U .
$
Subtract the two equations for $3 X/sigma$ to get
$
      E_i R_i-E_j R_j
                 =3 U (beta_i+beta_j)/2+O(P t^(5/2)).         quad (13)
$
In particular $abs(beta_i+beta_j)<=P t$ since
$abs(U)>=1/P$. The factor $1/2$ in the definition
of $E_l$ comes from the shifted squared parameter
in the third row as well as the shifted distance.

#pagebreak()
= Two choices of threshold

Choose $F$ sufficiently large and classify each
reflected quartet separately.

+ If $abs(beta_i+beta_j)<=tau^3$, use $t=tau$.
  Then (13) gives
  $
        abs(E_i R_i-E_j R_j)<=P tau^(5/2).
  $
  These two quantities have moduli at most $P tau$,
  so their cubes differ by at most $P tau^(9/2)$.
  Multiply each cube by the corresponding
  $A_l^2/R_l^3$, of modulus at most $P tau^(-3)$.
  By the second estimate of (12) this yields
  $
           abs(A_i^2 E_i^3-A_j^2 E_j^3)<=P tau^(3/2).
  $
  This contradicts the perturbed (6).
+ Otherwise use $t=tau_2$, with $F_2$ sufficiently
  large after $F$ to give $P tau_2<tau^3$ in the
  last estimate of page thirteen. This contradicts
  the strict reverse inequality in the classification.

In either case (10) is impossible at the chosen
threshold. Take $G$ large after $F_2$. For a solution
with $u<=2eta$ define an inner selection as follows.
Include all lifts with $d>2tau$ that have agreeing
signs. For $d<=2tau$ take the unique quartet (8),
use its threshold, and include the agreeing lifts
with $d$ at least that threshold. Membership is
locally constant amongst solutions in this region.
Indeed the quartet is locally constant wherever used
by separation from the exterior, and we have excluded
the boundaries of the distance and sign conditions.

In Theorem 2 take $tau_2=tau$ throughout, with
the same conclusion by page ten. In both cases
physical lifts with $u<=2eta$ meet the selection.

#pagebreak()
= The outer test

We give the adaptation of pages twelve to fourteen
of #reflect, allowing the small reflection errors.
Use the cycle in increasing parameter order and put
$
           Y_0=product_(a arrow.r b) abs((1+r_a/r_b)/2).
$
It is at least one on positive lifts by arithmetic
and geometric means. On (8) we have $Y_0<=P d^(-2)$,
since at most four edges enter the small quartet,
the ratios within it are bounded by $P$, and the
sum of absolute log changes on exterior edges is
$O_(A,B)(log n)$. Indeed every modulus threshold has
boundedly many crossings by the real polynomial
$abs(Q(T))^2$ of degree eight.

In the purely reflected case put
$R=(product_l abs(Q(t_l)))^(1/n)$, $J=1$, $k=log n$.
Otherwise use exactly $R,J$ of (8), (9) of the
#strip with $k=ceil(K log n/delta)$. Here are the
bounds we use from its pages six through nine.
Take $tau_1=n^(-F_1)$ for $F_1$ sufficiently large
after $G$, and $K$ then $C_1$ sufficiently large
as described below.

+ $d S<=R<=C S$. On $d>=tau_1/2$ we have
  $J<=exp(O(k))$. The product of $J$ with any
  holomorphic modulus and any real power of $R$
  is subharmonic on holomorphic disks, by the
  finite maximum description.
+ $J>=1$ at physical positions and for $u<=2eta$
  on $d>=tau_1$. In the angular version, on
  $tau_1/2<=d<=2 tau_1$, $u>=eta$ at an angular
  contact, $J<=e^(-k delta/16)$.
+ For $u<=eta$ in (8), with $W=abs(X)/R$,
  $W^4 J<=P exp(O(k)) u^4 d^(-1/2)$.

#pagebreak()
= Checking the two cutoffs

For the last bound use (8), (10) of the #strip,
$R_* /S$ bounded away from zero there, and
$k h$ sufficiently small. In the purely reflected
case use $R/S>=d^(4/n)/P$ by (8) above.
The angular estimates apply with the present
$G,F_1$ in place of the displacement and collar
exponents there. Indeed the even-part estimate for
$u<=2eta$ only requires $G$ sufficiently large since
$k<=n$. For $d<=2tau_1$ the quartet is reflected
if $u<=2eta$ by page nine above. Conversely on
a reflected quartet $u<=P d+C epsilon$ by (8)
and its linear coefficient. Choose $F_1$ and
then $C_0$ so this implies $u<eta/2$.

For a large fixed $M$ after $G$ and before $K$ put
$
            U_1=((n^M W^4 Y_0 J)^2-1)_+ .                   quad (14)
$
Use (14) above the following distance thresholds,
and zero below them. For $u>=eta$ use $d>=tau_1$,
and for $u<=eta$ use $d>=tau'=n^(-F_3/delta)$
with $F_3$ sufficiently large after $K$. Finally take
$C_0$ larger than $F_3$ and all earlier requirements.

On the outer collar $tau_1/2<=d<=2tau_1$, $u>=eta$,
there are no lifts or the angular estimate applies,
giving zero by choosing $K$ large after $F_1,M$.
On the inner collar $tau'/2<=d<=2tau'$,
$u<=eta$, only reflected quartets occur and
$u<=P d+C epsilon<=P d$. Hence
$
           n^M W^4 Y_0 J<= P exp(O(k)) d^(3/2),
$
which gives zero by the choice of $F_3$. The same
estimate applies at $tau'<=d<=2tau_1$ for $u<=eta$.

#pagebreak()
= The final test

The two definitions of $U_1$ agree on the lifts
near $u=eta$ since there $d>2tau_1$. The collar
bounds prove continuity and subharmonicity along
all holomorphic disks of solutions, using the
moduli description including the nonvanishing
denominator $R$. We also have
$
               U_1<= n^(O_(A,B)(1/delta)) Y_0^2
$
where used. Indeed on $d>=tau_1$ use the first
bound on page fifteen. At $tau'<=d<=2tau_1$ in
the inner region use $u<=P d$ in the last bound
of that page, before multiplying by $Y_0$.

Choose $M$ sufficiently large compared with $G$.
For $eta/2<=u<=2eta$, $d>=tau_2$, we have
$W>=eta/(2C)$, $J>=1$. Thus $U_1$ dominates
$(Y_0^2-1/2)_+$ there. Also $U_1>=1$ at physical
lifts with $u>=eta$. Define
$
                U=max(U_1,(Y_0^2-1/2)_+)
$
on $u<=eta$ with the selection of page fourteen.
Set $U=U_1$ elsewhere. The interface inequality
gives gluing at $u=eta$. There is no other boundary
by local constancy on page fourteen.

Consequently $U$ is again continuous and subharmonic
on holomorphic disks of solutions, throughout the
parameter disks on page eight with slack. At every
physical lift it is at least $1/2$, including those
with $X=0$. It vanishes below $d=tau'$ and satisfies
$
                 U<= n^(O_(A,B)(1/delta)) Y_0^2              quad (15)
$
above it. This prescribes a Borel majorant on the
whole graph, whether or not (7) holds.

#pagebreak()
= Applying the area estimate

For $d>=tau'$ the sum of $Y_0^2$ over all signs at
fixed position is at most $n^(O_(A,B)(1/delta))$.
Indeed average over edge signs, independent except
for one product constraint. The constraint costs
a factor two, and the mean per independent edge is
$
             (1+abs(Q(t_a)/Q(t_b)))/4
                  <=1/2 max(1,abs(Q(t_a)/Q(t_b))).
$
The halvings cancel the number of signs and threshold
integration costs $O(log(1/tau'))$ in the logarithm.
Use the right side of (15) above the cutoff and
zero below to majorize the weight in (1). This also
bounds $U$ uniformly throughout the parameter disks.

In Theorem 2 each parameter column uses one radical.
In Theorem 3 it uses at most two. The number of
parameters is $n$ in both cases. By invertibility
of the parameter maps, rank three follows from
any three distinct nodes in the original columns
by Vandermonde. The good set on page five exists
by regular values and constructibility. Indeed
the incidence is smooth of dimension $n$ by rank
and the generic projection is either finite with
simple fibers or misses a Zariski open set. Shrink
the good set to make the count constant.

Finally any point with $U>0$ is complex isolated.
Otherwise use an irreducible algebraic curve of
solutions through it. On the compact normalization
the bounded subharmonic function extends over the
finite omissions, hence is constant. But the ratios
of the $Q(t_i)$ cannot all be constant, since five
values recover the monic quartic up to its already
fixed scalar. Some ratio has a zero or pole, forcing
$d$ to approach zero and thus $U$ to vanish.
This contradiction gives isolation. Apply (3),
allow the two heights and use the physical lower
bound to prove both theorems.
