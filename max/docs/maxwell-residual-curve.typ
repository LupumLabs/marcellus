#set document(title: "One split site and the full Coulomb trace")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.3pt, lang: "en")
#set par(leading: 0.67em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let trdeg = math.op("trdeg")
#let re = math.op("Re")
#let tr = "maxwell-trace-obstruction.typ"
#let pm = "../proofs/Max/Hypotheses/PolyMax/Challenge/"
#let zz = math.op("sgn")

= One split site and the full Coulomb trace

Let $M(m)$ be the maximum number of isolated real equilibria of
$m$ distinct sites in $RR^3$ with arbitrary nonzero real strengths.
Consider the complex lifts of an $n$-site array
$
  r_i^2=(x-p_i) dot (x-p_i)!=0, quad
  sum_i a_i (x-p_i)/r_i^3 = 0 . quad (1)
$
The dot product is bilinear. A physical lift uses real $x$, positive
distance roots and the given real strengths $a=q$. A lift is simple
if the spatial derivative with the local distance roots is invertible.

We use the #link(tr)[complex degree and full-trace theorem].
At generic real sites and generic complex strengths the count of
all lifts is
$
  D_n= 2^(n-3) (n-1) (9(n-1)^2-9(n-1)+16).
$
For $R>1$ consider nonnegative plurisubharmonic functions $U$
on the incidence (1), including the strength variables, with
$1/R<abs(a_i/q_i)<R$ for every $i$. Require
$
       T(a):=sum_((x,r) " over " a) U(a,x,r)<=1
       quad "at generic strengths." quad (2)
$
Write $G_(R)(P)$ for the supremum of $U(P)$ with this normalization.
The constant test gives $1/D_n$.

*Result.* For $n=m+1$, $m>=6$, there are globally regular arrays
with exactly $M(m)+1$ physical equilibria. At $M(m)$ of them
simultaneously the optimal weight tends to $1/D_m$ along the
construction, for every fixed $R>1$. Thus one extra site suffices,
and the limiting gain over the constant test tends to two as
$m$ grows. The one remaining root has a different answer.
For boxes widening to infinity along the construction its
optimal weight tends to $1/2$. Its first correction is $8/(pi R)$.

These are paper proofs. The cited Lean theorems provide the
real maximum and the exact splitting step.

#pagebreak()
= The arrays and the order of limits

One can start from any $m$ distinct real sites with active strengths
and a finite nonempty list of distinct regular real roots.
Make an arbitrarily small preliminary perturbation to sites $B_i$
and strengths $c_i$, $1<=i<=m$, with *all* $4m$ entries algebraically
independent over $QQ$. Such choices are dense by countability of
the excluded polynomials. The specified roots persist.

Use $e=(1,0,0)$ and the array
$
  p_1=B_1, quad p_(star)=B_1+delta e, quad p_j=B_j quad (j>1),
$
$
  q_1=-1+epsilon c_1, quad q_(star)=1, quad q_j=epsilon c_j
    quad (j>1). quad (3)
$
Here $epsilon -> 0^+$ and $0<delta=o(epsilon)$. Dividing the
field by $epsilon$ gives convergence to the old field with all
derivatives locally off the sites. The physical lifts of the
continued roots are denoted by $P_l$. There will be one additional
physical lift $P_(star)$ close to $B_1$.

For *any prescribed* $R_h -> infinity$, $R_h>1$, we can take
$epsilon_h -> 0^+$ and then $0<delta_h<epsilon_h^2$
sufficiently small at each step so that
$
   G_(R_h)(P_l) -> 1/D_m, quad G_(R_h)(P_(star)) = 1/2+frac(8/pi+o(1),R_h). quad (4)
$
On this same sequence, for every fixed $R>1$,
$
   G_(R)(P_l) -> 1/D_m,
$
$
  L(R)<= liminf G_(R)(P_(star)) <= limsup G_(R)(P_(star))
     <= V(R). quad (5)
$
Here $L$ and $V$ are defined on pages 16–17 and both have the
same first two terms as in (4) when $R -> infinity$.
The upper bound $1/D_m$ in the limit for the old roots works
for any $delta=o(epsilon)$ with positive separations. Sharpness
will use the indicated choice of scales. There is no asserted
uniform rate in the initial array.

#pagebreak()
= The real count and the complex genericity

By #link(pm+"Maximum.lean")[`maxCount_certified`] one may start at
the maximum with every real root regular. After the preliminary
perturbation there are still $M(m)$ such roots, and all complex
lifts are simple. Indeed the generic degree theorem assumes no
three collinear sites, no four coplanar and no right triangles,
then a nonempty Zariski open condition in strengths. Algebraic
independence suffices. The good-strength condition is constructible
over the field of the sites by elimination, since existence of
exactly $D_m$ lifts and simplicity can be expressed by polynomial
equations, inequations and quantifiers. A constructible condition
containing an open dense set holds at every tuple algebraically
independent over that field. The old total charge is nonzero.

Use #link(pm+"Record/Exact.lean")[`exact_split_in`] with $t=1/epsilon$
at site 1 and separation $delta$. Scaling all the resulting
strengths by $epsilon$ gives exactly (3). For sufficiently small
$epsilon$, then all sufficiently small positive $delta$, there
are exactly as many real equilibria as before plus one, all regular.
For fixed $epsilon$ the extra one approaches $B_1$ as $delta -> 0$.
We may impose the #link(pm+"Record/Pair.lean")[same opposite-pair
condition] at every root with any preassigned positive tolerance,
even with tolerances tending to zero by diagonal choice.

The new sites satisfy the same geometric hypotheses for all
small positive $delta$. At $delta=1$ the two linked sites are
distinct and the other sites are generic relative to them.
The finitely many exclusion polynomials in $delta$ therefore
have only finitely many zeros. If desired choose $epsilon,delta$
algebraically independent over $QQ(B,c)$. Conditional on the sites
the $m$ strengths other than $q_(star)$ are then algebraically independent.
The good-strength condition is homogeneous, hence still generic
with $q_(star)=1$. All signings can thus simultaneously have only
simple lifts and nonzero total charge.

#pagebreak()
= A curve made by varying just one strength

On the old radical cover use $P=(x,y)$ with
$
   Q_(i)(x)=(x-B_i) dot (x-B_i)=y_i^2!=0, quad
   V=x-B_1, quad F=sum_i c_i (x-B_i)/y_i^3 .
$
The residual equation is that $F$ be parallel to $V$. It imposes
two linear conditions on $c$ of rank two. Indeed the columns
$x-B_i$ span $CC^3$ by affine span, and we quotient by $CC V$.
On this locus the unique strength correction is
$
       b=-y_1^3 frac(V dot F,Q_(1)(x)), quad F+b V/y_1^3=0. quad (6)
$

Let $Omega$ consist of those $b in CC$ for which all corrected
strengths are nonzero and there are exactly $D_m$ lifts, all simple.
It contains zero and is cofinite. For the latter assertion, the
good-strength condition contains a Zariski open neighborhood of
the original vector by the same algebraic independence argument
as on page three. Restrict to the indicated line. Over $Omega$
equation (6) defines a smooth algebraic curve $C$, with $b$
as local coordinate everywhere. Analytically $C -> Omega$ is
a covering of degree $D_m$. The local inverse branches already
supply this many distinct lifts, so no extra branch can appear.

*Curve lemma.* $C$ is irreducible and is a connected Riemann
surface admitting a compactification by finitely many points.

The main issue is reaching all old lifts with only one varying
strength. We prove irreducibility using two points of the curve
at different strength corrections. The argument works directly
at the selected real old parameters. No specialization assumption
on connectedness is required.

#pagebreak()
= Independence of four rows

Put $K=QQ(B)$ and consider two points $P=(x,y), P'=(x',y')$ on
$C$ with
$
  trdeg_(K(c)) K(c,P,P') >= 2. quad (7)
$
Their positions differ, since a common position would leave only
finitely many radical choices and one spatial parameter on the
curve. Let $d$ be the combined row rank of their two residual
systems in $c$. We claim $d=4$.

Otherwise, writing $V'=x'-B_1$, a row relation is given by
$
 u dot V=v dot V'=0, quad
 frac(u dot (B_i-B_1),y_i^3)=frac(v dot (B_i-B_1),(y'_i)^3)
 quad (i>1).
$
Choose $u,v$ of transcendence degree $4-d$ over $K(P,P')$ by
taking independent coordinates in this kernel. Both are nonzero
since each system alone has rank two. Write
$Q_(x)(p)=(x-p) dot (x-p)$. Every $p=B_i$, $i>1$, satisfies
$
 (u dot (p-B_1))^2 Q_(x')(p)^3
   =(v dot (p-B_1))^2 Q_(x)(p)^3 .
$
This is a proper equation in $p$. The two translated quadrics
are nonassociate irreducibles. Their quadratic part has rank
three, whereas a product of two affine linear forms has quadratic
part of rank at most two.

The tuple $x,x',u,v$ has transcendence degree at most ten over
$QQ(B_1)$ by the two perpendicularity conditions.
Each other site contributes at most two more. Subtracting
$3(m-1)$ independent site coordinates and then $4-d$ for the
chosen relation gives
$
   trdeg_K K(P,P') <= 10-(m-1)-(4-d).
$
The strengths contribute at most $m-d$ more. This bounds the
joint transcendence degree over $K$ by seven, contradicting $m+2>=8$ from (7)
and independence of $c$. This proves the claim.

#pagebreak()
= The component cannot depend on the lift

Choose small analytic disks about two arbitrary lifts over zero.
Take $P,P'$ in the first disk and $P''$ in the second. Choose
their $b$ coordinates successively transcendental over $K(c)$
and all points chosen earlier. This is possible by countability.
Both $(P,P')$ and $(P,P'')$ satisfy (7).

For either pair solve four of the strength coordinates using
the four independent rows. The six position coordinates together with
the $m-4$ remaining strength coordinates are algebraically
independent over $K$. Indeed they generate the field of the
pair and all strengths up to the algebraic distance roots.
The transcendence degree is at least $m+2$.

The $2m$ radicals are independent square roots over this
rational function field. Their radicands are distinct
nonassociate irreducible polynomials, in the first or second
position variables. Valuation at each such polynomial gives
independence of the square classes. To recall the elementary
field argument, after adjoining some roots their products over
subsets are an eigenbasis for independent sign changes. A square
root of a base element would be a simultaneous eigenvector,
thus a scalar times one product. Independence rules this out
for the next root, giving the assertion by induction.

Consequently the same four columns can be used for both pairs.
A minor nonzero at one pair is nonzero at the other under the
field isomorphism matching positions and named radicals. Use
those columns for both solves. The isomorphism matching also
the free strengths then matches all of $c$ by the row equations.
It fixes $P$ and takes $P'$ to $P''$. It extends to an
automorphism of $CC$ by matching transcendence bases of the
same cardinality over the two countable fields and extending
over their algebraic closures.

This automorphism preserves $C$ by its defining conditions.
Irreducible components of a smooth curve are disjoint, so it
preserves the component of $P$. Thus both disks lie on that
component. Every component meets the fiber at zero by path
lifting, proving algebraic irreducibility.


#pagebreak()
= Connectedness and compactification

Here is a direct analytic passage from irreducibility. Choose a
linear coordinate $w$ on the ambient affine space separating all
points above $b=0$. It is algebraic over $CC(b)$ in the function
field of $C$, since $b$ is nonconstant and the dimension is one.

If the covering had more than one connected component, each
would cover $Omega$ with positive finite degree. For one such
component form the monic polynomial
$
                 product_(P " in its fiber") (T-w(P)).
$
The coefficients are single-valued holomorphic functions of
$b$ on $Omega$. Near every missing value and infinity the
roots have at most polynomial growth, by the elementary root
bound applied to a monic equation for $w$ with coefficients in
$CC(b)$. Thus the coefficients extend meromorphically to the
sphere and are rational functions. The same holds for the
complementary components taken together.

Substituting $w$ on $C$ gives two rational functions whose product
vanishes identically. Neither is zero identically by the separation
at zero, contradicting irreducibility. This proves connectedness.

Finally restrict the finite covering to a punctured disk around
each missing value of $b$ and around infinity in coordinate
$1/b$. Each monodromy cycle of length $l$ gives a punctured
disk with projection $z mapsto z^l$ in centered coordinates.
Indeed taking the $l$-th root of the base coordinate by continuation
gives a single-valued parameter with the $l$ different values
on the sheets of that cycle. Fill the center of each such disk.
This yields a connected compact Riemann surface, by finiteness of
the cover over the remaining compact base and the finitely many
filled disks. In particular any bounded subharmonic function
on $C$ is constant, by removal of isolated punctures and the
maximum principle.

#pagebreak()
= Transferring the curve into the incidence

Fix $R>1$. By the #link(tr)[full-trace argument, page twelve],
(2) gives $0<=U<=1$ on the full incidence. We allow tests
initially defined off a proper algebraic strength exception,
using their plurisubharmonic upper-limit extensions.
At any one strength vector in the box the sum over any finite
list of distinct simple lifts is at most one, by the submean
inequality on the continued branches.

At $P$ above $b$ on $C$, change only $q_1$ in (3), to
$q_1+epsilon b$. This stays in the box on compact parts of $C$.
Use the radical at the displaced site near $y_1$, given by
$
     y_(star)=y_1 sqrt(1+frac(-2 delta V dot e+delta^2,Q_(1)(x)))
$
with square root near one. After division by $epsilon$ the field is
$
 F+b V/y_1^3+
    1/epsilon ((V-delta e)/y_(star)^3 - V/y_1^3).
$
The last term is holomorphic in local charts with size
$O(delta/epsilon)$ on compacta, including its first derivatives.
In fact it is $delta/epsilon$ times a function extending
holomorphically in $delta$ at zero.

The holomorphic implicit function theorem, using parameters
$delta$ and $delta/epsilon$, now continues each lift locally in
the same coordinate $b$. For all small parameters these lifts
remain simple. On overlaps the continued branches agree on
compact subsets for sufficiently small parameters by local
uniqueness. Thus we can pull back the tests to subharmonic
functions on any fixed relatively compact part of $C$, eventually
along the sequence. At $b=0$ the chosen positive branches give
exactly the tests at the transferred physical roots.

#pagebreak()
= A common limit and its size

Take any sequence $epsilon -> 0$, $delta=o(epsilon)$ and tests.
For the pullbacks $f_h$ extract a subsequence along which the
suprema on a countable basis of relatively compact coordinate
disks converge. This uses the eventual local identifications
of the preceding page. Put $f(P)$ equal to the infimum of the
limiting suprema on basis neighborhoods of $P$.

This function is upper semicontinuous. For any $P_h -> P$ one
has $limsup f_(h)(P_h)<=f(P)$, and there are recovering centers
$P_h -> P$ with values tending to $f(P)$. For the latter use
successively smaller basis disks and near maximizers once the
suprema are close to their limits. Applying the circle submean
inequality at the recovering centers and reverse Fatou gives
the submean inequality for $f$ in coordinate $b$. It lies
between zero and one, hence is a constant $gamma$ by page seven.

On a small disk in $b$ about zero we have all $D_m$ inverse
branches. Take a smaller concentric disk. For each branch its
area average there is at least $gamma-o(1)$ by the area submean
inequality at recovering centers over $b -> 0$. Translating the
disk back costs $o(1)$ by boundedness. All the continued branches
at each $b$ are distinct simple lifts over the same strengths.
Their sum is bounded by one. Thus
$
                      D_m gamma <= 1.
$
This proves the asserted upper bound at every transferred
root, since a sequence of near-optimal tests was allowed.

If instead $T$ is bounded by one only after averaging over
all strength sign changes, #link(tr)[the comparison on page
sixteen] gives the same argument with upper bound
$
       frac(1,D_m)(1+frac(4,R+1))^n .
$
Indeed on each compact part the strength
ratios used here tend to one, and one may first use any smaller
comparison radius and then increase it to $R$.

#pagebreak()
= Uniform bounds near a single merging pair

We next keep $epsilon>0$ small and fixed and take $delta -> 0^+$.
Allow the strengths $a$ to vary in any fixed compact subset of
$(CC without {0})^n$. Write $A=a_1$, $A'=a_(star)$, and put
$
 v=r_1/r_(star), quad t=delta/r_1, quad
 u_j=frac(delta r_j,r_1 d_j), quad d_j=norm(B_j-B_1)
    quad (j>1).
$
We will use that $v,1/v,t,u_j$ are uniformly bounded on all
lifts. Moreover $t,u_j$ tend to zero except possibly in the
scale $x=B_1+O(delta)$.

The ratio bound is the one-pair case of
#link(tr)[the uniformity proof, pages 17–20]. Here are details
also giving the extra bounds. Consider a sequence and pass to
limits. At a center other than $B_1$ the claims are immediate.
At $B_1$ the two forces add to a bounded vector. If one distance
root were negligible relative to the other, the two force norms
would still have ratio tending to one, since the larger force
norm diverges. Hence the corresponding displacement vector
would also be negligible relative to the other one. It would
be $o(delta)$ in norm, while the other distance root would have
modulus asymptotic to $delta$. This contradicts balance, as a
force has norm at least a positive constant times the inverse
squared modulus of its distance root.

At $B_1$, if $r_1/delta$ stays bounded, write $Z=(x-B_1)/delta$.
Multiplication of the pair balance by $r_1^3/delta$ gives
$
          (A+A'v^3) Z-A'v^3 e=O(delta^2).
$
Hence $Z$ is bounded. Otherwise its limiting unit direction is a
complex multiple of $e$, impossible since $Z dot Z$ is bounded.
Its limit is $tau e$, with $tau!=0,1$ by the equation and
$A A' v!=0$ in the limit. Both scaled radicals therefore stay
away from zero. If instead $abs(r_1/delta) -> infinity$, then
$t,u_j -> 0$.

#pagebreak()
= Excluding other small distance roots

At a finite off-center limit $Y$ take $rho=1$. At infinity
take $rho=norm(x)$, $X=lim x/rho$. If $abs(x dot x)/rho -> infinity$
all squared distance ratios tend to one and the bounds follow.
Otherwise pass to a finite limit for $(x dot x)/rho$ with
$X dot X=0$. Put $z_i=r_i/sqrt(rho)$ including $i=star$.
All $z_i$ are bounded. Let $I$ be the centers with vanishing
limiting $z_i$. The pair has the same limiting square. There
are at most three such centers at a finite point and two at
infinity, as in #link(tr)[the degree proof].

We claim that neither $z_1$ nor $z_(star)$ can be $o(sqrt(delta))$.
Write $l_i=a_i/z_i^3$, $L_1=l_1+l_(star)$, $L_j=l_j$ for $j>1$ and
$
          S=max(max_j abs(L_j),delta abs(l_(star))).
$
If either were that small then $S sqrt(delta) -> infinity$,
since $delta max(abs(l_1),abs(l_(star)))<=2 S$ for $delta<=1$.
Take limits $mu_j=lim L_j/S$, $nu=lim delta l_(star)/S$. These are
supported on $I$ with at least one nonzero coefficient.

If $nu!=0$ then $abs(l_1)$ and $abs(l_(star))$ are of order $S/delta$.
Since $S sqrt(delta) -> infinity$, each modulus grows faster
than $delta^(-3/2)$.
Thus both $z_1^2$ and $z_(star)^2$ are $o(delta)$. Since
$
   z_(star)^2-z_1^2=-2 delta (x-B_1) dot e/rho + delta^2/rho,
$
this gives $(Y-B_1) dot e=0$ or $X dot e=0$.

The direction $e$ is parallel to no center difference and is
nonorthogonal to $Y-B_1$ at each triple contact containing
$B_1$. For the latter, the two points are the circumcenter
plus or minus an imaginary multiple of the real normal, and
that normal has nonzero first coordinate by site independence.


#pagebreak()
= The normalized balance

At finite $Y$ the force equation divided by $S$ gives
$
              sum_j mu_j (Y-B_j)=nu e.
$
A nonzero $nu$ excludes triple contact. With two contacts,
taking the dot product with $Y-B_1$ forces the other coefficient
to be zero, since
$(Y-B_1) dot (Y-B_j)=-d_j^2/2$. This leaves a nonzero multiple
of $e$ proportional to a null vector, impossible also in the
one-contact case. Thus $nu=0$. The remaining null columns
are independent. For two or three columns their bilinear Gram
matrix has diagonal zero and nonzero off-diagonal entries, hence
is invertible. A lone column is nonzero. This contradicts the
normalization.

At infinity the same balance gives
$
        sum_j mu_j=0, quad sum_j mu_j B_j + nu e in CC X.
$
Indeed $(sum_j L_j/S)x$ stays bounded and we may pass to a limit
of its coefficient times $rho$. If $nu!=0$, a second contact
forces $X$ perpendicular to both $e$ and the center difference,
impossible for a nonzero null vector. With only one contact
the equations would force $e in CC X$. Thus $nu=0$. With at most
two contacts the remaining equations would make $X$ parallel to
a real center difference or all coefficients zero. This again
contradicts normalization.

This proves the claim on page eleven. The difference of the two
squared radicals is $O(delta)$, so an unbounded ratio or reciprocal
would force the smaller one in modulus to be $o(sqrt(delta))$
before squaring. Also $delta/z_1 -> 0$, proving $t,u_j -> 0$.
Together with the center analysis this gives all the uniform
bounds. The argument includes the case of complex strengths with
a finely tuned cancellation of the two large coefficients.

#pagebreak()
= From a branch count to an admissible test

We recall a step from #link(tr)[the sharpness proof, pages
22–23]. Keep $epsilon$ and $R>1$ fixed. Suppose a holomorphic
expression $H$ is bounded by $C>=1$ on all lifts over the closed
box of radius $2R$, uniformly for small $delta$. Assume that for
generic fixed $a$ at most $L$ lifts can retain $abs(H)$ bounded
away from zero as $delta -> 0$. More precisely, for each $s>0$
there are eventually at most $L$ lifts with $abs(H)>=s$.

For $beta>0$ take $U=abs(H/C)^beta$. Its generic trace is
plurisubharmonic, being a sum over simple branches, and is bounded
by $D_n$. It extends by upper limits across the exceptional set.
Along any sequence $delta -> 0$, almost every strength vector
is generic for each term and for the limiting branch count.
Thus the pointwise upper limit of the trace is at most $L$
almost everywhere in the larger box.

Its supremum on the smaller box has upper limit at most $L$
as well. Otherwise apply the area submean inequality on polydisks
of fixed small radius about a converging sequence of violating
points. Translating the integrals to the limiting center costs
$o(1)$ by boundedness. Reverse Fatou gives the contradiction.

Consequently, wherever $H$ tends to a nonzero value on a
specified branch over $q$, we have
$
              liminf_(delta -> 0) G_(R)(P)>=1/L.
$
Indeed divide the test by $L+o(1)$ using the trace bound and
then let $beta -> 0^+$. This works simultaneously at any finite
list of such branches. All uniform bounds here may depend on
$epsilon$ and $R$.

#pagebreak()
= Sharpness at the transferred roots

Take the one-pair version of the trace test
$
    H=(1+v)(A+A' v^3)(A^2-(A')^2 v^4).
$
It is uniformly bounded by pages 10–12. Near $B_1$ the last
factor tends to zero since it equals
$r_1^4 (F_1+F_(star)) dot (F_1-F_(star))$ for the two individual forces.
Their sum is bounded and $abs(r_1)^4$ times each force norm tends
to zero. Other centers cannot be limits since the single
diverging force there has no balancing term.

At a finite off-center or infinite limit with vanishing scaled
radicals, divide instead by $S_0=max_i abs(l_i) -> infinity$.
The displacement term then vanishes. The same independence and
infinite balance on page twelve force all $L_j/S_0 -> 0$.
Thus both pair coefficients have order $S_0$ and
$A+A'v^3=z_1^3 L_1 -> 0$.

For generic fixed strengths the remaining limits with $H$ away
from zero are finite and have $v -> 1$. Indeed the two squares
agree asymptotically, and the first factor excludes $v -> -1$.
For clarity, write $a^0=(A+A',a_2,...,a_m)$. At infinity with
$abs(x dot x)/rho -> infinity$ the balance would require a signed
sum of $a^0$ to vanish. In the other infinite case put
$w=lim (x dot x)/rho$ and $Z_j=lim z_j!=0$. Then
$
 Z_j^2=w-2 X dot B_j, quad sum_j a^0_j/Z_j^3=0, quad
 sum_j a^0_j B_j/Z_j^3 in CC X .
$
There are two complex parameters in projective $[X:w]$ with
$X dot X=0$, finitely many radical choices in each gauge, and
three independent linear conditions by affine span. This incidence
has dimension at most $m-1$, so its strength image misses generic
$a^0$ and hence generic $a$.

There are just $D_m$ simple lifts at $a^0$. At each limit the
two agreeing radicals give the same spatial derivative, so local
uniqueness bounds the retained branches by $D_m$. At every
transferred physical root $H -> 2 epsilon c_1 (A^2-1)!=0$ at
$a=q$. Page thirteen gives sharpness.

#pagebreak()
= A test for the new equilibrium

Use the other expression
$
 H_(star)= t (A-A' v^2) (t+kappa (1-1/v)) product_(j>1) (u_j+t),
 quad kappa=-zz(c_1).
$
All factors are uniformly bounded. If its modulus stays away
from zero, $t$ does too. By pages 10–12 we are at the scale
$x=B_1+delta Z$, $Z -> tau e$ with $tau!=0,1$. Write
$
 r_1/delta -> sigma tau, quad r_(star)/delta -> sigma' (tau-1),
 quad r_j -> sigma_j d_j
$
with signs in ${plus.minus 1}$. Multiplying the force by $delta^2$
gives the scalar limiting equation
$
 frac(sigma A,tau^2)+frac(sigma' A',(tau-1)^2)=0,
 quad A+sigma sigma' A' v^2=0
$
where $v$ now denotes its limit. The second factor of $H_(star)$
forces $sigma=sigma'$. Thus $v=tau/(tau-1)$ and
$t -> sigma(1-1/v)$. The third factor forces $sigma=kappa$.
Since $u_j -> sigma_j sigma (1-1/v)$, every $sigma_j=1$.

Only two choices remain from $v^2=-A/A'$. For generic strengths
each determines a finite $tau$ and a unique choice of all scaled
radicals. Each limit is simple in the scaled system. Indeed the
spatial derivative after solving the radical equations is
$
  (frac(sigma A,tau^3)+frac(sigma' A',(tau-1)^3))
  (I-3 e e^top).
$
The scalar is nonzero by the limiting equation and $tau!=tau-1$.
All radical equations have nonzero derivative in their own root.
The implicit function theorem gives at most two retained branches.

At the physical strengths the positive number
$v_0=sqrt(1-epsilon c_1)$ gives $tau=v_0/(v_0-1)$ outside
$[0,1]$ with sign $kappa$. This is a simple physical limit,
so it gives the unique new root for fixed small $epsilon$.
All factors of $H_(star)$ have nonzero limits there. Page thirteen
now gives the lower bound $1/2$.

#pagebreak()
= The two free strengths

We refine the estimate at the new root. Let $B=sqrt(R)$ and
$cal(A)_B={w:1/B<abs(w)<B}$. Write $V(R)$ for the supremum of
$g(1,1)$ over nonnegative plurisubharmonic functions on
$cal(A)_B^2$ satisfying
$
  g(-w,-s)=g(w,s), quad g(w,s)+g(-w,s)<=1. quad (8)
$
For fixed small $epsilon>0$ we have
$
      limsup_(delta -> 0) G_(R)(P_(star))<=V(R).
$

Indeed take $A=A_0 w^2$, $A'=s^2$, $A_0=-1+epsilon c_1$,
keeping all other strengths at their prescribed values. Write
$v_0=sqrt(-A_0)$. With $v=v_0 w/s!=1$, the limit from page
fifteen at $tau=v/(v-1)$ with $sigma=sigma'=kappa$, $sigma_j=1$,
is simple and holomorphic in these parameters. For positive
$delta$ the actual distance ratio need only tend to this $v$.

On compact subsets off the omitted divisor $v=1$ continue
the branch by the implicit function theorem. Pull back tests
and take an upper envelope as on pages eight and nine. It is
plurisubharmonic by submean on translated complex lines, bounded
between zero and one, and extends across the divisor by upper
limits. The simultaneous sign symmetry persists since the
branches and limiting coordinates agree. Changing just one
sign gives the other limiting branch over the same strengths,
where both are defined. Their continued test values sum to at
most one. This passes to the envelope by taking area submeans
on polydisks at the two recovering centers separately and
translating back before adding, as on page nine. Submean then
extends the bound across the omitted divisors. This proves (8)
and the upper estimate.

The same upper-envelope argument on increasing domains proves
$V(R') -> V(R)$ as $R' -> R^-$. Indeed use near maximizers
and pass both conditions (8) to the limit. Restriction gives
the reverse inequality.

#pagebreak()
= A lower estimate with an angular factor

For every fixed small $epsilon>0$ we claim
$
  liminf_(delta -> 0) G_(R)(P_(star)) >=
  L(R):= frac(1,2)+frac(2,pi) arctan(frac(4R,(R+1)^2)).
  quad (9)
$
Choose $R'>R$, $B'=sqrt(R')$. Use the original distance ratio
$v=r_1/r_(star)$ and set
$
 W=frac((v/v_0)(1+A')(1+A_0/A),(B'+1/B')^2).
$
Take a real odd polynomial $P$ such that
$abs(re P(z))<=1/2$ on the closed unit disk. With $C>=1$
bounding $abs(H_(star))$ on the larger closed box of radius $R'$,
use the test
$
 max(0, 1/2 + re P(W) + beta log abs(H_(star)/C)), quad beta>0 .
$
Take value zero where $H_(star)=0$. This is nonnegative,
plurisubharmonic and uniformly bounded on that box by pages
10–12. For generic fixed strengths the logarithm removes all
contributions except possibly the two limits on page fifteen.
There we may write $A=A_0 w^2$, $A'=s^2$ and
$
 W -> plus.minus frac((w+1/w)(s+1/s),(B'+1/B')^2).
$
Both limiting values have modulus at most one. The two
corresponding values of $1/2+re P$ are nonnegative with sum
one. Thus the generic trace has upper limit at most one.
The argument on page thirteen normalizes this test with a
divisor $1+o(1)$ on the smaller box.

At the physical lift $W -> 4/(B'+1/B')^2$ and $H_(star)$
has nonzero limit. Let $beta -> 0^+$. For $0<r<1$ approximate
$(2/pi)arctan(r z)$ uniformly by odd Taylor polynomials on the
closed disk. The real part lies strictly between $-1/2$ and
$1/2$, since arctangent maps the unit disk to the strip
$abs(re z)<pi/4$. Thus sufficiently close approximants qualify.
Let $r -> 1$ and then $R' -> R$ to obtain (9).

#pagebreak()
= From two annuli to two disks

We show
$
        V(R)<=1/2+frac(8/pi+o(1),R) quad (R -> infinity).
        quad (10)
$
Together with (9) this determines the first correction to
$1/2$. Start from (8) and symmetrize by averaging over inversion
in either variable independently. This preserves the value at
$(1,1)$ and both conditions.

Apply the same map to each variable,
$
             w mapsto frac(w+1/w,B-1/B), quad B=sqrt(R).
$
Its image contains the unit disk, since for a preimage of
modulus at least $B$ or at most $1/B$ the modulus of the
numerator is at least $B-1/B$. Every target has two preimages
counted with multiplicity, interchanged by inversion.
The symmetrized function descends to a plurisubharmonic function
$h$ on the bidisk, satisfying (8) there. Indeed take local
inverses off the branch locus and extend by upper limits.
The extended value agrees with the prescribed value at a branch
point by upper semicontinuity and submean upstairs, since the
removed analytic set has measure zero. For large $B$ the original
value is
$
            h(a,a), quad a=2/(B-1/B)<1.
$

Consider any sequence $a -> 0^+$ and functions $h_a$ as above
with $h_(a)(a,a)>=1/2$, since smaller values already suffice.
The upper-envelope argument on page sixteen gives, after
subsequence, a plurisubharmonic limit envelope $h$ satisfying
(8) and $h(0,0)>=1/2$. Thus $h(z,u)+h(-z,u)$ attains its
maximum one inside the bidisk. It is identically one, so
$h$ and $-h$ are both plurisubharmonic. In particular $h$
is pluriharmonic. This use of joint plurisubharmonicity will
control the sharp leading coefficient.

#pagebreak()
= The first mixed coefficient

Write $h=1/2+re F$ on the bidisk with $F$ holomorphic and
$F(0,0)=0$. Indeed $h$ is harmonic on every complex line,
hence smooth by the spherical mean property. Its mixed complex
Hessian is zero, so $2 partial h$ is a closed holomorphic
one-form with a primitive on the bidisk. Condition (8) and
the exact sign sum make $F$ odd in either variable. The
coefficient $c$ of $z u$ satisfies
$
                           abs(c)<=2/pi.
$
If nonconstant, $tan(pi F(z,z)/2)$ maps the disk to itself,
vanishes to order at least two and has quadratic coefficient
$pi c/2$. Apply Schwarz's lemma twice.

Fix $0<r<1$. On the torus $(r e^(upright(i) theta),r e^(upright(i) phi))$
use probability angular measure in each variable and write
brackets for the average. For $t=a/r$ small the iterated
Poisson inequality gives
$
 h_(a)(a,a)<=⟨ h_a P_(t)(theta)P_(t)(phi) ⟩,
 quad P_(t)(theta)=frac(1-t^2,1-2t cos theta+t^2).
$
Since $P_t -> 1$ uniformly, the average of $h_a$ tends to
$1/2$ by (8). On this torus $h_a<=h+o(1)$ uniformly by
compactness and the upper-envelope property. The average of
$h$ is also $1/2$, so there is convergence in $L^1$.

Split each kernel into its even and odd parts under rotation
by $pi$. The even-even integral is at most $1/2$ by (8), the
mixed integrals vanish by simultaneous symmetry and the odd
part is $2t cos theta+O(t^3)$ uniformly. Consequently
$
 h_(a)(a,a)<=1/2+4 t^2 ⟨ h cos theta cos phi ⟩ + o(t^2)
      =1/2+a^2 re c + o(a^2).
$
The average picks out $r^2 re c/4$ by the power series.
Since $a^2=(4+o(1))/R$, applying this argument to any violating
sequence proves (10).

#pagebreak()
= One sequence for all the conclusions

First take the real count and opposite-pair conditions on page
three, letting the pair tolerance tend to zero. This determines
how small $epsilon_h$ must be and then an upper threshold on
$delta_h$ at each step. For fixed $epsilon_h$ choose
$delta_h<epsilon_h^2$ small enough also for the lower bound on
page fourteen at radius $R_h$, up to error $1/h$. Impose both
estimates on pages 16–17 within $1/(h R_h)$ for the new root at
radius $R_h$ and at the first $h$ members of a fixed enumeration
of rationals greater than one.

The supremum $G_R$ decreases weakly with $R$ by restriction of
tests. Thus the transferred lower bound passes to every fixed radius. The
upper bound for the transferred roots on page nine at any
fixed radius applies also along the widening boxes. For the
additional root approximate each fixed radius by rational radii
from both sides, using continuity of $L$ and left continuity of
$V$. The matching estimates (9) and (10) prove (4) and (5).

The two sharp lower bounds use different tests. One cannot
simply add them with their full normalizations. In particular,
the new root can be detected with much higher weight than the
transferred ones even though *the same* opposite pair dominates
at every real equilibrium.

== Which records are obtained?

At $n=m+1$ the count $M(m)+1$ strictly beats every smaller
array of positive size by #link(pm+"Maximum.lean")[strict monotonicity]. Thus
the full physical list satisfies the
#link(pm+"Record/Test.lean")[minimal-size record hypothesis].
The $M(m)$ transferred roots alone do not have that strict
advantage. We make no claim that $M(n)=M(m)+1$.

Nevertheless for every $eta>0$ infinitely many $n$ have
$M(n)<=(2+eta)M(n-1)$, since otherwise geometric growth would
contradict $M(n)<=D_n/2$. Along a subsequence the transferred
count is therefore at least $M(n)/(2+o(1))$. More generally
any polynomial upper bound on the number of roots with
$G_(n)(P)<=3/D_n$ even on minimal-size records implies polynomial
Maxwell, since $D_n/D_(n-1) -> 2$.

#pagebreak()
= Integer arrays are possible

The conclusions on counts and optimal weights survive passage to
a sequence of integer arrays. We give the approximation details
because the test is optimized over a changing complex incidence.

Keep $e$ fixed. At stage $h$ take $epsilon_h$ rational and so
small that the real splitting conclusions hold at $B,c$ as on
page twenty. At this fixed $epsilon_h$ all the estimates on
pages 10–17 still apply to sequences with $delta -> 0^+$ and
simultaneously $B' -> B$, $c' -> c$. The limiting null columns
and nonorthogonality conditions are unchanged, and the compact
strength restrictions are uniform in a neighborhood. Use the
corresponding perturbed $d_j$ in the test. In the trace argument
use coordinates $a_i/q_i$ on fixed boxes, whose limiting map to
$a$ is invertible. The scaled simple branches and the annuli on
page sixteen converge in the same charts, with the limiting
ratio at the evaluation point still equal to $v_0$. Thus the same bounds hold within
the chosen error for all sufficiently small separations and
sufficiently close data. Otherwise a violating sequence would
contradict these arguments.

Choose such a small rational $delta_h$ for the unperturbed
$B,c$. There are exactly $D_n$ simple lifts since the $m$
strengths other than $q_(star)$ are independent over the site
field. Now take sufficiently close rational $B',c'$ satisfying
the good-strength condition. First choose rational centers
meeting the open geometric conditions. Then choose rational
strengths in a Zariski open good set with $q_(star)=1$, using
the invertible affine parametrization by $c'$. All $D_n$
original lifts persist and exhaust the new ones. Physical lifts
remain physical by real uniqueness, every other lift stays
nonphysical, and strict pair inequalities persist. Let the
approximation errors tend to zero. Page eight still applies
with these changes, since the normalized fields at bounded $b$
converge to exactly the same limiting equations.

Finally clear the two sets of denominators. Independent positive
dilations of positions and strengths give biholomorphic changes
of variables in (1), scaling $x,r$ with the sites and $a$ with
the strengths. They preserve the boxes in relative coordinates,
the trace normalization and all optimal weights.

#pagebreak()
= The exact maximum with expanding boxes

One can stay at the exact maximum if the radius may depend
on the whole array. Fix $n>=6$ and a
generic array with $D_n$ simple lifts over $q$, no four coplanar
sites, and consider *all* its lifts $P$ over $q$. Then
$
                  lim_(R -> infinity) G_(R)(P)=1/D_n .
$
This includes arrays with exactly $M(n)$ physical roots by the
preliminary perturbation on page three.

Indeed let the radii tend to infinity and use page nine's
upper-envelope argument in charts of the full incidence over
all nonzero strengths. The bounded envelope is plurisubharmonic
by submean on lines in each chart, or directly by translation
of smaller holomorphic disks. At fixed $x,r$ write
$l_i=a_i/r_i^3$. The allowed $l$ form the kernel of
$sum_i l_i (x-p_i)=0$ minus the coordinate hyperplanes.
Deleting any one site leaves full affine span. Hence no coordinate
vanishes identically on the kernel and these fibers are nonempty.
The envelope is constant there, since any two points lie on an
affine line with only finitely many punctures, where a bounded
subharmonic function is constant.

Local holomorphic sections exist by the constant row rank three
and openness of the nonvanishing conditions. Thus the envelope
descends to a bounded plurisubharmonic function on the radical
cover of position space. It is constant by the
#link(tr)[line argument on page fourteen]. Generic lines have
disjoint simple zeros of the squared distances, so loops flip
the signs individually. The connected line covers compactify
by finitely many points, and two such generic lines can meet at
a common endpoint. Finally take recovering centers and average
over one small strength polydisk on all $D_n$ branches at $q$,
as on page nine. This gives the upper bound. The constant test
gives equality in the limit.

This last argument gives no array-independent rate. Indeed (4)
shows why exchanging the array and radius limits is dangerous.
The exact-maximum question for prescribed radii such as $R=n$
remains separate.

#pagebreak()
= Appendix. A bound at nonzero separation

Keep the old array from page two fixed, and use the covering
$C -> Omega$ of page four. Write $D=D_m$. On the round unit sphere
of $b$ parameters let $Sigma$ be the complement of $Omega$, including
infinity. Put $s=abs(Sigma)$. Let $Delta$ be one hundredth of
the smaller of one and the least spherical separation among
$Sigma union {0}$. For each $sigma in Sigma$ choose a stereographic
coordinate $w$ after rotation sending $sigma$ to zero, so that
$abs(w)$ is the tangent of half the spherical distance to $sigma$.

For $t>=0$ remove the open disks $abs(w)<Delta exp(-t)$ about
these punctures. Denote by $K_t$ the full inverse image of the
remaining compact domain. These surfaces are connected by the
compactification on page seven. Let $J$ be the full derivative
in $x,y$ of the old distance equations $y_i^2-Q_i=0$ and the
corrected force in (6). Take $L_T$ to be the maximum on $K_T$ of
$
  10, m, max_i norm(B_i), max_i abs(c_i), abs(b),
  norm((x,y)), max_i abs(y_i)^(-1), norm(J^(-1)).
$
Use Euclidean norms and induced operator norms.

*Quantitative theorem.* Take $T>=2$, $epsilon,delta>0$ and
$
   epsilon L_T <= (1-1/R)/4, quad delta/epsilon<=L_T^(-60). quad (11)
$
At the physical continuations near the old roots,
$
  G_(R)(P_l)<= frac(1,D)(1+E/T),
  quad E=C_0 D^2 s^2 (1+log(1/Delta)), quad (12)
$
for a universal constant $C_0$. This applies to all the tests
in (2). For tests for which $log U$ is plurisubharmonic, allowing
$-infinity$ at zeros, we also give an estimate using the relative
oscillation of a positive harmonic function. The two arguments
are distinguished on page 28.

#pagebreak()
= Continuing every branch over a compact region

Write $L=L_T$, $r=L^(-20)$. At an old point $Z_0=(x,y)$ above
$b$, write $G$ for the square system on page 23 in variables
$Z=(x,y)$. In the ball of radius $2r$ about $Z_0$ use
$
 y_(star)=y_1 sqrt(1+delta (delta-2 V dot e)/y_1^2),
 quad W_delta=(V-delta e)/y_(star)^3.
$
For complex $abs(delta)<=L^(-5)$ the perturbation inside the
square root is bounded by $28/L^2$. Indeed $norm(V)<=3L$ and
$abs(1/y_i)<=2L$. In particular $norm(W_delta)<=108 L^4$ there.
On the old distance equations this formula gives the displaced
distance root. Set $A_delta=(W_delta-W_0)/delta$, extended at
zero, and add $delta A_delta/epsilon$ in the force rows.

For $abs(delta)<=r$ Cauchy's estimate gives
$norm(A_delta)<=216 L^9<=L^12$ throughout the $2r$ ball.
On the $r$ ball another Cauchy estimate on complex lines gives
$norm(D A_delta)<=L^32$. Also $norm(D^2 G)<=L^12$ there.
Indeed the distance rows cost at most $4 sqrt(m)$ together.
For each force term the second derivative costs at most
$
   2 L (6(2L)^4+36 L (2L)^5),
$
by differentiating the displacement and the inverse cube.

Apply the fixed inverse $J^(-1)$ at $Z_0$ in the Newton map
for this modified system. On the closed $r$ ball the derivative
of the map has norm at most
$
         L(L^12 r+L^(-60)L^32)<1/4.
$
The center moves by at most $L^(-47)$. Thus the map contracts
into the ball with fixed point within $r/4$ of its center.
The same computation without perturbation shows that distinct
old lifts over one $b$ are more than $r$ apart. The continued
lifts are distinct, simple and holomorphic locally by uniqueness.
The changed strength $q_1+epsilon b$ lies in the required open
box by (11). At the old physical lifts positivity persists
by real uniqueness and the lower bounds on the distance roots.

#pagebreak()
= Harmonic comparison with a trace budget

Pull back a test to $K_T$ as on page eight, writing $f$ for the
result. On each fiber its sum is at most one. On the boundary
choose continuous positive data $g<=1$ majorizing $f$, with
fiber sums at most $1+eta$ for arbitrary $eta>0$. Indeed a
bounded upper semicontinuous function on a compact metric space
is the decreasing limit of continuous majorants, here chosen
positive by taking a maximum with $1/j$ at step $j$. Their
fiber sums are continuous, and the nested closed sets where
the sum is at least $1+eta$ eventually become empty.

For general tests let $W$ be the harmonic extension of $g$.
Then $W>=f$ by comparison, and the sum of $W$ on each fiber
is at most $1+eta$ by the maximum principle on the base.
For the additional hypothesis that $log U$ is plurisubharmonic
we may instead extend $-log g$ harmonically, again calling the
extension $W$. Now
$
          W>=0, quad f<=exp(-W), quad
          sum_("fiber") exp(-W)<=1+eta.
$
Compare $log f$ with $-W$ and use subharmonicity of the sum
of exponentials. The second comparison with logarithms would
be unjustified for a general nonnegative plurisubharmonic test.

For clarity, the continuous Dirichlet problem here follows
by taking the supremum of continuous subharmonic minorants of
the boundary data. On any interior disk take an increasing
sequence approaching the supremum at the center, replacing on
the disk by harmonic extensions from its circle. The increasing
bounded limit is harmonic inside by the Poisson formula. It
dominates every competitor there, since repeating with the
maximum with that competitor gives a larger harmonic limit
equal at the center. At each boundary point a positive local
harmonic barrier vanishing just there exists in a straightened
coordinate with domain $u>0$, for example
$1-exp(-u) cos v$ centered at $(u,v)=(0,0)$. Clip above by a
small constant and extend by this constant elsewhere. The
resulting superharmonic barrier gives boundary continuity by
comparison from both sides.

#pagebreak()
= Harmonic flux through the collars

Let $W>=0$ be harmonic in the interior of $K_T$ and continuous
up to the boundary. Each collar outside $K_0$ is a flat cylinder
in conformal coordinates
$
    t=log(Delta/abs(w)), quad theta=arg w
        space "modulo" space 2 pi d, quad 0<=t<=T ,
$
where $d$ is the cycle length on page seven. Denote by $J_T$
the sum of the integrals of $W(T,theta)$ in $d theta$ over
these cylinders. This sum is unchanged at any common $t$ in the
collars, since its derivative is the total outward flux at
$partial K_t$, zero by harmonicity. In particular, with
$m_0=min_(K_0) W$, $M_0=max_(K_0) W$,
$
       2 pi D s m_0 <= J_T <= 2 pi D s M_0 .
$

Write $omega_i$ for the oscillation on $K_i$, $i=0,1$.
On each collar,
$
          m_0 (1-t/T)<=W<=M_0+P ,
$
where $P$ is harmonic with data zero at $t=0$ and $W$ at $T$.
Its angular integral at $t$ is $t/T$ times its far-end integral.
At $t=1$ the area mean on a disk of radius $1/2$ gives
$P<=4 J_T/(pi T)$, and the same bound holds on $0<=t<=1$
by comparison. Hence
$
           omega_1<=omega_0+C J_T/T .
$
Here and below $C$ denotes absolute constants.

We will use the energy bound
$
       integral_(K_1) abs(nabla W)^2 <= omega_1 J_T/(T-1). quad (13)
$
Dirichlet energy in dimension two and the boundary flux elements
are conformally invariant. In particular flux across a collar
at $t=1$ is integrated using $partial_t W d theta$ with the
orientation pointing out of $K_1$.

#pagebreak()
= Energy and oscillation on the core

Put $m_1=min_(K_1) W$. In a cylinder $1<=t<=T$ write
$
 W-m_1 = S+P-m_1 (t-1)/(T-1)
$
with $S$ harmonic of boundary values $W(1,theta)-m_1,0$ and
$P$ harmonic of values $0,W(T,theta)$. In the boundary formula
for the energy on $K_1$, integrate
$(W-m_1) partial_t W$ at $t=1$. The contribution from $S$ is
minus its own cylinder energy, by integration by parts with
opposite normal. The linear term is nonpositive. Since $P>=0$
vanishes at $t=1$, its derivative there is nonnegative.
Its angular integral is linear in $t$, so its contribution is
at most $omega_1$ times the far-end integral of $W$ divided by
$T-1$. Summing proves (13). The functions with zero data on
a circle extend smoothly there by odd reflection.

We need a cover of $K_0$ by at most
$
                 N<=C D s (1+log(1/Delta))
$
coordinate disks whose enlargements lie in $K_1$ with bounded
overlap. Here are details. In the spherical base at $z$ under
$K_0$ use radius $r(z)=min(1,"dist"(z,Sigma))/100$ and take
a maximal disjoint family of such open disks. Triple radii
cover the base core by the Lipschitz constant $1/100$.
Eightfold radii stay inside the base under $K_1$. They have
bounded overlap since radii of intersecting enlargements are
comparable and spherical disk areas are comparable to squared
radii in this range. Group centers by nearest puncture and
dyadic distance to it. Each group at one scale has bounded
size by the same area estimate, and there are at most
$C(1+log(1/Delta))$ scales. Lift each enlargement to the $D$
disjoint sheets over it.

The squared oscillation on each lifted triple disk is at most
$C$ times its energy on the eightfold disk. In stereographic
coordinates centered on the disk this follows by the area
mean for the harmonic gradient components on interior disks
of comparable radius and integration along line segments.

#pagebreak()
= The quantitative estimates and their scope

The graph of intersections of the triple disks is connected
since they cover the connected set $K_0$ and all meet it. Sum oscillations along a simple chain
joining points of minimum and maximum. Cauchy–Schwarz, bounded
overlap and (13) give
$
  omega_0^2 <= C N integral_(K_1) abs(nabla W)^2
      <= C N (omega_0+C J_T/T) J_T/T.
$
Thus $omega_0<= C N J_T/T$.

For a general test the first extension on page 25 gives
$J_T<=2 pi s(1+eta)$ and $m_0<=(1+eta)/D$.
Since $f<=W<=m_0+omega_0$ on $K_0$, sending $eta$ to zero
proves (12).

For a test with plurisubharmonic logarithm use the second
extension. Here $J_T<=2 pi D s M_0$ and
$M_0>=log(D/(1+eta))$ by the exponential sum. Thus
$m_0>=(1-E/T) M_0$, giving after $eta -> 0$
$
                U(P_l)<= D^(-1+E/T).
$
When $E>=T$ use the trivial bound one. This argument controls
relative variation of the logarithmic majorant. With the same
coarse geometric constant $E$, (12) is already stronger for
the degrees considered here. The trace restriction on the
boundary is important for (12).

Finally $L_T<=C_1 exp(C_2 T)$ for constants depending on the
old array. The coordinates, inverse radicals and entries of
the inverse derivative are algebraic in $b$ and holomorphic
on the cover. They grow at most polynomially at the finitely
many punctures by the root bound on page seven. Hence for
$epsilon -> 0$ and $delta/epsilon -> 0$ at fixed $R$ we have
$
 G_(R)(P_l)<=frac(1,D)
  + O(1/min(log(1/epsilon),log(epsilon/delta))).
$
Indeed take $T$ a sufficiently small fixed multiple of the
minimum in the denominator. The implicit constant can depend
on the old array and $R$.

#pagebreak()
= Why center separation alone does not suffice

The quantitative inputs include the exceptional strengths,
even for old sites in excellent position. In fact *every*
signed mass with sign one at the first site gives a puncture
$
         b_sigma=-c_1-sum_(j>1) sigma_j c_j,
         quad sigma_j in {plus.minus 1}.
$
These $2^(m-1)$ values are distinct by algebraic independence.

To see this, at $b=b_sigma+h$ assign signs $sigma_j$ to the
distance roots over real positions, taking the first positive.
Equivalently use signed strengths $a_1=c_1+b$, $a_j=sigma_j c_j$
on positive roots. At $h=0$ the total vanishes and the dipole
$
           d=sum_(j>1) sigma_j c_j (B_j-B_1)
$
is nonzero. Write $K(x)=x/norm(x)^3$. At $x=xi/h$, $h -> 0^+$,
the signed field divided by $h^3$ converges with first derivatives
in $xi$ near any nonzero point to
$
 K(xi)-D K(xi) d = frac(1,norm(xi)^3)
     (xi-d+3xi frac(xi dot d,norm(xi)^2)).
$
Indeed expand $K(xi-h B_j)$ and use the zero total at $h=0$.
The difference quotient extends smoothly in $h$ there. The
bracket vanishes at $xi=-2d$, with derivative one along $d$
and $-1/2$ transversely. Thus the implicit function theorem
supplies a simple escaping lift. If $b_sigma$ were in $Omega$,
all $D$ finite simple lifts would persist, contradicting the
degree bound in the presence of this additional branch.

Fix the old sites. Split the labels into two groups of sizes
differing by at most one. Choose positive rational strengths in
$(1/2,2)$ with equal group totals. The signed dipole is nonzero
by site independence. Perturb to algebraically independent
strengths with the signed total tending to zero from above.
The same smooth difference quotient applies jointly in the
strengths, writing the first signed strength as the total
minus the remaining signed strengths. The escaping lift is
now over $b=0$, so $L_T$ diverges and $Delta$ tends to zero
with *no* deterioration of site geometry. This concerns the
inputs to (11)–(12). It leaves open other estimates using only
site geometry.
