#set document(title: "Common roots, fibers and turns of inverse-power moments")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.70in), numbering: "1")
#set text(size: 15pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 10pt)
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let mo = link("maxwell-projective-moments.typ")[the full moment note]
#let lc = link("maxwell-logarithmic-contacts.typ")[the logarithmic contact argument]
#let an = link("maxwell-annulus.typ")[the annulus comparison]
#let av = math.op("Avg")
#let ord = math.op("ord")
#let re = math.op("Re")
#let im = math.op("Im")
#let ii = math.upright("i")

= Counting at a missing moment row

Take $t_1<dots<t_n$ real and $c_1,...,c_n$ nonzero real,
of either sign. Fix $d=2a$, $a>=1$ integral. Let $Q$ range
over real monic degree-$d$ polynomials strictly positive
on the entire real line. Write
$
  Q(T)=T^d+A T^(d-1)+sum_(k=0)^(d-2) x_k T^k, \
  M_k=sum_j frac(c_j t_j^k,Q(t_j)^alpha), quad
  Gamma_h={Q : M_k=0 " for " 0<=k<d-h}.
$
Here $alpha>=1$. We study the remaining curve $Gamma_1$
and in particular the number of times its coefficient $A$
takes a prescribed value. For the Coulomb exponent
$alpha=3/2$ we obtain three results.

+ Only one level of $A$ can have an infinite fiber,
  even allowing complex polynomials and arbitrary
  choices of the radicals away from zero.
+ With polynomial bounds on the nodes, inverse gaps and
  relative strengths and a quantitative nonresonance
  condition, each prescribed fiber has polynomial size
  for fixed $d$. The quartic case counts physical
  equilibria off the plane of a parabola.
+ A related condition gives polynomial control of
  all turns, with their orders on the regular locus.

We first bound a distinguished exceptional set with
*two* rows missing. This bound holds for every
$alpha>=1$, without any scale restrictions. It uses
the ordered degree theorem from #mo. The later
quantitative argument combines #lc with the low
variation of a fixed-degree polynomial on a line.

#pagebreak()
= Marking a common root

Put $D(T)=product_j (T-t_j)$ and define $N$ by
$
  frac(N(T),D(T))=sum_j frac(nu_j,T-t_j), quad
  nu_j=frac(c_j,Q(t_j)^alpha).
$
The expansion at infinity gives $deg N<=n-d+h-1$ on
$Gamma_h$. The polynomial $N$ is nonzero since
$N(t_j)=nu_j D'(t_j)$. Let $w$ be half the number of
sign changes in the ordered list $c$, rounded down.

*Theorem 1.* Take all pairs $(Q,u)$ with $Q in Gamma_2$,
$im u>0$ and $Q(u)=N(u)=0$. At each distinct upper root
$v$ of $Q$ set
$
    m_v=ord_v Q, quad
    l_v=m_v+ord_v N - bold(1)_(v=u).
$
Then
$
  sum_((Q,u)) m_u product_v binom(l_v,m_v)
              <= a binom(w,a).                                  quad (1)
$
In particular this bounds the number of pairs, including
all coincidences. The same result applies on $Gamma_1$.

*Row completion.* Put $B(T)=(T-u)(T-overline(u))$. Then
$
             sum_j frac(nu_j P(t_j),B(t_j))=0, quad deg P<d .
$
Indeed divide $P$ by $B$. The quotient is killed by the
$d-2$ known moments. The remaining fraction is a sum of
simple fractions at $u$ and $overline(u)$, killed by the
two common zeros. Thus the full moments hold with
coefficients $c_j B(t_1)/B(t_j)$, depending on $u$.
With one row missing the same proof works through degree
$d$. In particular this last case needs at least $d+1$
sign changes, by testing against a polynomial with one
root in each sign-changing gap.

#pagebreak()
= Counting with the mark in one slot

Order the upper roots of $Q$, including repetitions, as
$z_1,...,z_a$ with $z_1=u$. In the ordered theorem use
powers $2(alpha-1)$ except in the first slot, where we
add two. Thus the weights
$
    W_j=frac(nu_j Q(t_j),B(t_j))
$
agree up to common normalization with the ordered
weights for the *original* fixed $c$. Indeed in the
coordinates $y_i=(t_1-z_i)^(-1)$ the form
$1+(t_j-t_1)y_i$ is $(t_j-z_i)\/(t_1-z_i)$. Its two
extra inverse powers in modulus effect precisely the
coefficient change on the preceding page.

The row with weights held fixed is, up to a unit and
the coordinate change, the function
$
           sum_j frac(W_j,T-t_j)=frac(Q(T) N(T),B(T) D(T)).
$
This follows by dividing $Q$ by $B$ and subtracting its
values at $T$ and $t_j$ in the Cauchy sum. The difference
quotient has degree below $d-2$ or vanishes. Thus each
slot solves its row and the order at $v$ is exactly $l_v$.

The #link(pm+"Projective/Perturb.lean")[ordered upper bound]
allows $a! binom(w,a)$ tuples with distinct labels, each
slot at $v$ receiving a label in $1,...,l_v$. For the
pair $(Q,u)$ choose $m_v$ labels at each $v$, then one
of the $m_u$ labels at $u$ for the first slot, then order
the other $a-1$ letters arbitrarily. The tuples recover
$Q$ and $u$, proving (1) after dividing by $(a-1)!$.
The #link(pm+"Projective/Marked.lean")[marked Lean statements]
use the frozen row orders, summing over possible marked
slots. The curve and contact arguments below are on paper.

#pagebreak()
= Sharpness for two missing rows

At every fixed node set, orthant and $alpha>=1$ there is
a nonempty open set of magnitudes giving exactly
$a binom(w,a)$ *distinct* marked pairs on $Gamma_2$.
All upper roots involved can be required to lie in any
given open neighborhood of any given upper point.

Indeed take the first slot distinguished as above. The
#link(pm+"Projective/Sharp/Split.lean")[ordered splitting theorem]
for fixed nonnegative exponents supplies
$a! binom(w,a)$ distinct regular upper tuples with no
repeated slots, as close as desired to the chosen
diagonal tuple, at suitable magnitudes. This uses the
coordinate change on the previous page, a bijection of
the upper half-plane. The tuples persist under small
perturbations of the magnitudes.

For each tuple write $Q$ for the resulting monic product
over its roots and their conjugates, and $u$ for the root
in the first slot. The $d$ simple fractions at these
distinct roots span all fractions $P/Q$ with $deg P<d$
by partial fractions. Thus the frozen row equations and
their conjugates give precisely the full moments with
adjusted coefficients. Testing those moments against
$T-overline(u)$ and against $B(T) T^k$ for $0<=k<d-2$
gives $N(u)=0$ and the required original moments.

Each resulting pair costs at most $(a-1)!$ orderings,
since the mark fixes the first slot. This proves sharpness
by (1), including exhaustion in the prescribed
neighborhood. See
#link(pm+"Projective/Marked.lean")[the Lean theorem on nearby data].
No sharpness for $Gamma_1$ is inferred. The additional
moment need not vanish.

#pagebreak()
= The curve and its turns

From now on assume $n>=d$, since otherwise $Gamma_1$
is empty. A regular point of $Gamma_1$ means that its
$d-1$ equations have independent differentials in the
$d$ coefficients. This is automatic if $Q,N$ are coprime,
even if $Q$ has repeated roots.

In fact, writing $s=M_(d-1)$, every tangent to the
linearized equations satisfies
$
            alpha N dot(Q)+Q dot(N)=dot(s) D .                  quad (2)
$
The left side vanishes at every node by interpolation.
It has degree at most $n$, with the asserted leading
coefficient since $[T^(n-d)]N=s$. If $dot(s)=0$ and
$Q,N$ are coprime, $Q$ divides $dot(Q)$, so the tangent
vanishes. This proves regularity. Rank loss is therefore
covered by (1).

A *turn* here means a critical point of $A$ on a regular
arc, with $A$ locally nonconstant. Its order is the
vanishing order of the first derivative in a regular
parameter. It can occur even at coprime $Q,N$. For
example take $d=4$ and
$
 (t_j)=(-2,-1,1/5,1,3), quad Q=T^4+T^2+1, \
             c_j=frac(t_j Q(t_j)^alpha,D'(t_j)).
$
Then $N=T$, and at this point $s=1$,
$
  frac(d A,d s)=0, quad
  frac(d^2 A,d s^2)=frac(1+1/alpha,alpha) (-6/5)(29/5-1).
$
See the computation from (2) in the missing-row appendix
to #mo. Thus counting only the marks would miss even a
strict turn at zero on a physical quartic.

#pagebreak()
= A physical fiber

Hereafter $alpha=3/2$. For $d=4$ put charges $c_j$ at
$(t_j,t_j^2,0)$. At a point $X=(X_1,X_2,X_3)$ off the
site plane $X_3=0$, its squared distance to the parabola
is
$
       Q(T)= T^4+(1-2X_2)T^2-2X_1 T+norm(X)^2 .
$
The field vanishes exactly when $M_0=M_1=M_2=0$.
Indeed the last component is $X_3 M_0$ and the other
two are $X_1 M_0-M_1$ and $X_2 M_0-M_2$.

Thus count the fiber $A=0$ on $Gamma_1$, keeping the open
condition
$
       x_0>frac(x_1^2+(1-x_2)^2,4).
$
Each such polynomial gives two points. On each side the
coefficient map is a local diffeomorphism. In particular
isolated singular equilibria off the plane are included
when we count isolated points in this fiber.

For all $d$, write
$
  V_j=(1,t_j,...,t_j^(d-2))^top, quad r_j^2=Q(t_j)!=0, \
  F=sum_j frac(c_j V_j,r_j^3), quad
  J=det(-frac(3,2) sum_j frac(c_j V_j V_j^top,r_j^5)).
                                                               quad (3)
$
We use $F=0$ with all complex choices of $x,A,r$. The
positive radicals over positive $Q$ recover $Gamma_1$.
Locally $r$ is holomorphic in the coefficients, and $J$
is the determinant in $x$ of the derivative of $F$.
On the regular curve its order is that of the derivative
of $A$. Indeed the vector of alternating maximal minors
is a nonvanishing tangent and its $A$ component is $J$
up to sign.

#pagebreak()
= Where an infinite fiber could occur

For each $d$-element index set $I$ write
$
   Q_(I)(T)=product_(i in I)(T-t_i), quad
   A_I=-sum_(i in I)t_i, quad xi_i=frac(1,(Q_I)'(t_i)).
$
Fix $h=max I$. For each choice of the cube roots
$
    w_h^0=1, quad (w_i^0)^3=frac(c_i xi_h,c_h xi_i)
    quad (i in I, i!=h), \
    H(I,w^0)=sum_(i in I) xi_i (w_i^0)^2.                      quad (4)
$
Call $I$ resonant if $H=0$ for some such choice. These are
complex tests, even at real data.

*Theorem 2.* For any nonzero strengths, even complex,
an infinite complex fiber $F=0$, $A=A_*$ in (3) requires
$
                 A_*=-frac(d,n)sum_j t_j.                      quad (5)
$
Moreover the resonant $I$ with $A_I=A_*$ admit nonnegative
integer weights $m_I$ such that
$
            sum_(I: i in I) m_I=e>0 quad "for every" i.       quad (6)
$
In particular every label belongs to such a contact.
No quantitative bounds on the data are needed.

*Proof.* A positive-dimensional affine algebraic set contains
an irreducible algebraic curve, by successive sections. Use
reciprocals for the nonzero radicals to work in affine space.
Take the compact normalization of the projective closure of
such a curve. Its coefficient map to $[b:x] in PP^(d-1)$
extends across the finitely many missing points, by taking
local meromorphic coordinates and cancelling their common
order. It is nonconstant since each fixed polynomial allows
only finitely many choices of radicals.

#pagebreak()
= Counting the contacts on the normalization

Consider the sections
$
          L_i=b (t_i^d+A_* t_i^(d-1))+V_i^top x.
$
None is identically zero. Their zero divisors have the same
positive degree $e$, by pulling back the hyperplane bundle.
Equivalently, the quotients are meromorphic and thus have
total order zero. A section avoiding zero would put the
entire compact curve in an affine chart and force constancy.

At a zero of one section take the indices attaining maximal
vanishing order. They support a nontrivial relation among the
$V_i$. Indeed $(r_j \/ r_i)^2=L_j \/ L_i$, so multiplying
$F=0$ by $r_j^3$ for a maximal index $j$ and taking limits
keeps precisely these terms, with all their coefficients
nonzero. Vandermonde independence requires at least $d$ such
indices.

At $b=0$ a nonzero polynomial of degree at most $d-2$ would
vanish on them, impossible. Thus $b=1$ in an affine chart,
and exactly $d$ sections vanish, all to the same order.
Writing $I$ for their indices gives $Q=Q_I$, $A_*=A_I$.
The kernel of the matrix with columns $V_i$, $i in I$,
is generated by $xi$ by Lagrange interpolation. The ratios
$r_i \/ r_h$ therefore limit to one of the lists (4).
Interpolation of $Q-Q_I$ gives
$
                0=A_*-A_I=sum_(i in I)xi_i r_i^2 .
$
Divide by $r_h^2$ and pass to the limit to get $H=0$.
Adding these common orders by contact gives (6), hence
$d sum_I m_I=n e$ and $A_* sum_I m_I=-e sum_j t_j$.
This proves (5).

#pagebreak()
= The exceptional level can be infinite

Take nodes $-2,-1,1,2$ and $Q_0=T^4+T^2+1$. Use the
odd strength assignment
$
 c(1)=Q_(0)(1)^(3/2), quad c(2)=-frac(Q_(0)(2)^(3/2),2).
$
On the plane of even monic quartics $M_0=M_2=0$ identically.
Here $M_1=0$ at $Q_0$, and its derivative in $x_0$ is
$-3(Q_(0)(1)^(-1)-Q_(0)(2)^(-1))!=0$. Thus an arc of solutions
passes through $Q_0$. It has $A=0$ as in (5) and yields
actual off-plane equilibria. The full curve is regular there
since $N$ has degree zero.

At $n=d$ the radial freedom can be seen directly. The single
list $I$ consists of all the labels. Every solution has
$r_i=z w_i^0$ with $z!=0$ by the kernel computation.
Then $A=A_I+z^2 H$. In particular a vanishing $H$ gives an
entire constant-level complex family.

For any $n$, a constant-level arc in the positive real region
forces an infinite complex fiber. Every complex fiber has
dimension at most one. Otherwise a generic affine hyperplane
in the coefficients would avoid every $Q_I$ and still leave
a curve, contradicting the contact argument on page eight.
At a rank-deficient point we do not assume that an isolated
real intersection is complex isolated. At a *regular* real
point the analytic implicit function theorem has a
stronger consequence. An isolated real intersection with a
level is an isolated complex intersection of the local
curve, since a holomorphic constant would restrict to a real
constant and positivity of $Q$ is open. For the latter fact,
positivity persists on a large compact interval, and bounded
coefficients give uniform positivity outside it.

#pagebreak()
= Counts without size hypotheses

Let a regular isolated intersection count with the order
of $A-A_*$ on the curve. Count turns with the order defined
above, omitting locally constant arcs. For arbitrary nodes
and strengths as on page one the following bounds hold.
$
    "Regular isolated level cost"
      <= frac(1,2) binom(n,d-1) 2^(n-d+1) 3^(d-1), \
    "Turn cost"
      <= frac(1,2) binom(n,d) 2^(n-d) 3^(d-1) 5(d-1).           quad (7)
$
To include all rank-deficient points once in either count,
add at most $a binom(w,a)$ by (1). In particular the first
estimate with this addition bounds *all isolated* solutions
in a fiber, even when a real isolated point fails to be
complex isolated.

Indeed put $u_j=1/r_j$ in (3) and impose
$u_j^2 Q(t_j)=1$. With coefficient variables in one block
and the $u_j$ in another, the graph equations have
bidegree at most $(1,2)$, the $d-1$ force rows $(0,3)$.
For a level use $d-1$ coefficient variables. For turns
use all $d$ and the additional row $J=0$, of bidegree at
most $(0,5(d-1))$. Multihomogeneous Bézout gives twice
the respective bounds by extracting the top bidegree
in
$
     (X+2Y)^n (3Y)^(d-1)
$
with the extra factor $5(d-1)Y$ for turns. This bounds
isolated complex intersections with multiplicities, also
in the presence of other components. In the regular curve
charts these multiplicities are precisely the orders above.
Each positive solution also supplies its simultaneous
negative lift of identical multiplicity.

#pagebreak()
= Polynomial counts under separation

*Theorem 3.* Fix $d$ even, $C,B>=1$. Suppose
$
 abs(t_i)<=n^C, quad t_(i+1)-t_i>=n^(-C), quad
             n^(-C)<=abs(c_i)<=n^C,                           quad (8)
$
with the last condition allowed after common rescaling.
Use (4) at these initial strengths. The following two
assertions have separate hypotheses.

+ At a prescribed $A_*$, assume for every $I,w^0$
  $
      max(abs(A_*-A_I),abs(H(I,w^0)))>=exp(-n^B).             quad (9)
  $
  The entire positive fiber $A=A_*$ on $Gamma_1$ has
  size $n^(O_(d,C,B)(1))$, even counting local complex
  intersection multiplicities.
+ Assume for every $I,w^0$
  $
               abs(H(I,w^0))>=exp(-n^B).                      quad (10)
  $
  The sum of the orders of all turns on $Gamma_1$, plus
  the number of rank-deficient points, is
  $n^(O_(d,C,B)(1))$. There are no constant-level arcs.

Theorem 2 ensures the finiteness required by the first
assertion and excludes constant levels in the second.
For example, at positive nodes with $t_1>=n^(-C)$ the
physical quartic level $A_*=0$ meets (9) for sufficiently
large $n$, regardless of the values of $H$. This gives a
polynomial count of *all* off-plane equilibria under (8),
including degenerate ones. Neither assertion requires a
quantitative lower bound on a Jacobian at a real solution.

#pagebreak()
= The perturbed complex problems

We prove Theorem 3. All unnamed polynomial bounds $P$ are
powers of $n$ with exponents depending only on $d,C$,
allowed to increase. We say explicitly when $B$ enters.
We may take $n$ sufficiently large, by (1), (7) and the
same Bézout bound on all isolated complex intersections.

Replace $c$ by complex strengths $b$. Keep $F=0$ exactly.
For fibers use the nearby level $A=A'$ with $A'!=A_I$
for every $I$. For turns use all coefficients and
$J=delta$ with $abs(delta)<=1$, close to zero. We use
solutions of (3) with every $r_i!=0$.

Fix $A'$ or $delta$. Over a dense Zariski open set of
$b$ all solutions are simple and their number is a
constant $D_0<=2^n P$. Here and below, for turns take
$delta$ generic. To see this, first vary all parameters.
The incidence is smooth of complex dimension equal to
that of the parameters. The strength derivative of $F$
is onto by Vandermonde and the target derivative supplies
the remaining row for turns. For fibers one can simply
use $x$ and the parameters, with radicals locally solved.
Critical values of the projection therefore lie in a
proper algebraic subset by Sard and constructibility.
A generic fixed target leaves a dense open condition on
$b$. The simple count is bounded by Bézout as above,
and the sets where each count occurs are constructible
by projection of tuples of distinct solutions. Thus a
single count holds on a dense open set.

Shrink this good set to exclude zero strengths and every
vanishing $H$ from (4) at $b$. The latter exclusion is
proper by varying one cube root, with the product over
all choices algebraic and single-valued. Intersect also
over all sign changes. Indeed the lift correspondence
$(b,r) mapsto (sigma b,sigma r)$ for coordinate signs
$sigma$ preserves both $F$ and $J$.

#pagebreak()
= Compactness needed for the comparison

Take an initial good input $b^0$ arbitrarily close to
$c$. Vary the strengths independently in the annuli
$
         frac(1,2n)<abs(b_i \/ b_i^0)< 2n .
$
The bounds in (8) still hold up to adjusting constants.
At each good input the local holomorphic branches of
the $D_0$ simple lifts exhaust the fiber, by constancy
of the count. We need no compactification uniform in
these inputs. On each coordinate line through a good
point the excluded set is finite.

To pass back to the initial real problem, take a finite
list of the isolated complex zeros to be counted on the
positive lifts. For turns this means regular points of
the curve, hence isolated zeros of the square system
including $J=0$. In both problems choose disjoint small
balls away from the zero denominators, with no zeros on
their boundaries. The sum of holomorphic multiplicities
in each ball is preserved under all sufficiently small
perturbations of strengths and target. This is local
conservation of number, or equivalently invariance of
the Brouwer degree on the ball and positivity of local
holomorphic degrees. Thus we may count nearby simple
solutions, first taking the target sufficiently close,
then taking $b^0$ sufficiently close. We will see that
each such solution contributes at least one to a
nonnegative test, in a region where no subtraction
is needed.

Under (9), when $abs(A'-A_I)<exp(-n^(B+1))$ we can and
do require every $abs(H(I,w^0))$ at $b^0$ to be at least
$exp(-n^(B+1))$ for that $I$. Indeed (9) supplies the
stronger bound at $c$ when the level perturbation is
small enough. Likewise in the turn problem make the
same requirement at $b^0$ for every $I$ using (10).
We impose no such lower bounds along the annuli.

#pagebreak()
= An estimate including large coefficients

Put
$
    S=max(1,abs(A),max_k abs(x_k)), quad
    theta= min_i frac(abs(Q(t_i)),S).
$
All ratios $abs(Q(t_i))\/ S$ are at most $P$. When
$theta$ is sufficiently small, below an inverse power
of $n$, every complex solution of $F=0$ has a unique set
$I$ of $d$ small evaluations, with
$
  S<=P, quad norm(Q-Q_I)_infinity<=P theta, \
  theta<=abs(Q(t_i))<=P theta quad(i in I), \
  abs(Q(t_j))>=1/P quad(j in.not I).                          quad (11)
$
The coefficient norm uses the maximum modulus.

Indeed order the normalized moduli increasingly. The
$d$-th is at most $P theta$. Invert the first $d-1$
columns of $V$ in the relation $F=0$. Their inverse
has polynomial norm by the determinant formula and
(8). Thus the largest of their strength terms, at
least $P^(-1) (S theta)^(-3/2)$, is bounded by $P$ times
the inverse $3/2$ power of the $d$-th unnormalized
modulus. Interpolation at the first $d$ nodes now gives
$norm(Q-Q_I)_infinity<=P S theta$ since the difference
has degree below $d$. But $norm(Q_I)_infinity<=P$,
giving the first line of (11) by absorption. The last
line follows by separation. This proves uniqueness
also, with the obvious convention if $n=d$.

No positive $Q$ can occur this deep. At the midpoint
of the last two nodes of $I$, $Q_I$ is negative with
modulus at least $1/P$, and the evaluation error in
(11) is at most $P theta$. This uniform exclusion
will leave room for the small complex perturbations.

#pagebreak()
= Contact disks

List all $I$ for turns. For fibers list just those with
$abs(A'-A_I)<=1$. By (11) this includes every sufficiently
deep contact. For each $I$, take all $2^(n-d)$ choices of
the exterior square roots of $Q_(I)(t_j)$, $j in.not I$.
Denote these by $r_j^0$. We use them as analytic germs.
Put $ell_(i)(T)=xi_i Q_(I)(T)\/(T-t_i)$ and set
$
   r_h=z, quad r_i=z w_i quad (i in I), quad w_h=1, \
   Q=Q_I+z^2 sum_(i in I) w_i^2 ell_i .
$
For $z!=0$ these are local coordinates on the graph of
the radicals near the contact, before imposing the level
or determinant. The $d$ evaluations are independent
affine coordinates on monic polynomials. Now $z^3 F=0$
reads
$
       sum_(i in I) frac(b_i V_i,w_i^3)
           +z^3 sum_(j in.not I)frac(b_j V_j,r_j^3)=0 .        quad (12)
$
At zero the $3^(d-1)$ lists $w^0$ in (4), taken at $b$,
are all solutions and are separated by at least $1/P$.
Both $abs(w_i^0)$ and its inverse are at most $P$.

Each list has a unique nearby continuation
$w_(i)(z)=w_i^0+O(P abs(z)^3)$ on a common disk of
radius $r_0$ an inverse power of $n$. Indeed the columns
in $w$ at zero are $-3 b_i V_i (w_i^0)^(-4)$ for
$i!=h$, with polynomially bounded inverse matrix.
On inverse-power balls the exterior evaluations stay
within half their central moduli. All second derivatives
are polynomially bounded there. After applying the
inverse derivative, take the fixed point map given by
subtracting the normalized equations. On smaller balls
it has derivative norm at most $1/2$ and moves the center
by $O(P abs(z)^3)$, less than half the radius.

#pagebreak()
= The scalar equation on each disk

Conversely (11) puts every sufficiently deep solution in
exactly one such disk. Indeed $theta<=abs(z)^2<=P theta$
and the internal ratios and their inverses are polynomially
bounded. Invert the Vandermonde matrix in (12), leaving
the $h$ term on the right. This gives
$
          frac(b_i,w_i^3)=frac(b_h xi_i,xi_h)+O(P abs(z)^3)
$
for $i!=h$ in $I$. Thus $w$ is in the uniqueness ball at
exactly one list. The exterior germs are determined by
the actual radicals.

On a disk use the following scalar holomorphic function
$R(z)$. For fibers use
$
     A_I-A'+z^2 sum_(i in I) xi_i w_(i)(z)^2 .                    quad (13)
$
For turns put
$
   K(z)=-frac(3,2) (
      sum_(i in I) frac(b_i V_i V_i^top,w_(i)(z)^5)
       + z^5 sum_(j in.not I) frac(b_j V_j V_j^top,r_j^5) )
$
and use
$
                 R(z)= det K(z)-delta z^(5(d-1)).              quad (14)
$
Here $K$ is the matrix in (3) multiplied by $z^5$.
In both cases $abs(R)<=P$ on the disk. In (13) we used
precisely the restriction to listed $I$.

For a good input each nonzero root in the disk gives
a lift solving the whole perturbed problem. These roots
are simple by the invertible eliminations, shrinking
$r_0$ uniformly as needed. Distinctness across disks is
needed only for sufficiently small roots, where the
unique contact description applies. Within one disk
the coordinate $r_h$ itself distinguishes the roots.

#pagebreak()
= The two leading coefficients

For fibers $R(0)=A_I-A'!=0$ and $[z^2]R=H(I,w^0)$
at the current strengths $b$. For turns let $V_*$ be
the square matrix of columns $V_i$, $i in I$ except $h$.
Then
$
 R(0)=(-3/2)^(d-1)(det V_*)^2
    (product_(i in I, i!=h) frac(b_i,(w_i^0)^5))
     frac(H(I,w^0),xi_h).                                     quad (15)
$
Indeed $V_h=-sum_(i in I,i!=h) V_i xi_i \/ xi_h$. In
the basis $V_*$ the determinant of the diagonal matrix
plus the remaining rank-one term has relative factor
$
     1+b_h sum_(i in I,i!=h)
          frac(xi_i^2 (w_i^0)^5, xi_h^2 b_i)
         = frac(H(I,w^0),xi_h)
$
by the cube equations. All factors outside $H$ in
(15) and their inverses are polynomially bounded.

Thus $R(0)$ never vanishes at the good inputs, but there
is no uniform bound on $log abs(R(0))$ along strength
variation. The determinant costs exactly a logarithm of
a local holomorphic function of strengths, which will
be subtracted before comparison. Any continuation that
permutes cube roots simply permutes the disks in the sum.

For fibers even the constant correction can be arbitrarily
large at the initial input. In that case a *different*
coefficient, $[z^2]R$, is controlled there. We will
recover the correction at that input by a lower Jensen
estimate. The upper estimate everywhere else needs only
the uniform upper bound for $R$.

#pagebreak()
= An ordering with bounded variation

Order the labels by increasing $t_j$ and close the list
to a directed cycle. Consider
$
   Y(r)=product_(i arrow.r j) frac(1+beta r_i \/ r_j,2),
     quad 1-2/n<= beta <=1-1/n, \
   U_(0)(r)=max(0,5 log n+log abs(Y(r))) .                       quad (16)
$
At a zero of $Y$ set $U_0=0$. This test is continuous
and subharmonic on holomorphic branches. At a positive
real lift $Y>=beta^(n/2)$ by the arithmetic-geometric
mean inequality and cancellation of the ratios. Thus
$U_0>2$ for sufficiently large $n$.

For a subset $E$ of the edges let $Y_E$ be its product.
Suppose at all incident labels that $r_i^2=Q(t_i)$ and
$0<l<=abs(Q(t_i))<=u$. Then
$
     av_sigma abs(Y_(E)(sigma r))^2
          <= 2^(1-abs(E)) (u\/ l)^(2d+1).                     quad (17)
$
Indeed independent vertex signs give independent edge
signs on a proper subset. For the full cycle one
conditioning on product one costs at most two. Each
independent average is
$
   frac(1+beta^2 abs(Q(t_i) \/ Q(t_j)),4)
         <= frac(1,2) max(1,abs(Q(t_i) \/ Q(t_j))).
$
Integrate the count of edges descending through each
threshold $v in [l,u]$ against $dif v \/ v$. The count
is at most $2d+1$ almost everywhere because the real
polynomial $abs(Q(t))^2-v^2$ has degree $2d$ and the
closing edge adds at most one. Exponentiating gives
(17), including at contact centers on exterior edges.

#pagebreak()
= A single choice of bias and scale

Choose $beta$ in (16) so that every exterior edge,
meaning both endpoints outside $I$, satisfies
$
                abs(1+beta r_i^0 \/ r_j^0)>=1/P
$
at every center $Q_I$, for both relative signs.
Also require this inequality for every internal edge,
with $w_i^0 \/ w_j^0$ in place of the ratio, over all
lists (4) at the *initial* strengths $b^0$. This uses
$O_(d)(n^(d+1))$ tests. Each forbidden set
$abs(1+beta v)<epsilon$ has length at most $4 epsilon$
for $epsilon<1/2$, since a violation requires
$abs(v)>1/2$. An inverse-power $epsilon$ suffices.
Keep this bias fixed.

Choose $tau=n^(-K)$ for sufficiently large fixed
$K=K(d,C)$. All solutions with $theta<=2 tau$ are in
the unique contact description above, and all positive
solutions have $theta>2 tau$. Throughout $theta<=2 tau$
the exterior product $Y_"out"$, taken just over the
exterior edges, satisfies
$
      abs(log abs(Y_("out")(r))-log abs(Y_("out")(r^0)))<=1 .
$
Indeed (11) makes the change of each factor $O(P tau)$
with the continued signs. Divide by its lower bound at
the center and sum, increasing $K$ if necessary. The
powers used here were fixed before $K$.

On the collar $tau/2<=theta<=2 tau$ all other factors
are bounded by powers of $n$ depending also on this
fixed $K$, since the ratio of any two squared moduli
is at most $2P \/ tau$. There are at most $2d$ of
these factors. Thus on the collar
$
                 abs(Y(r))<=P abs(Y_("out")(r^0)).
$

#pagebreak()
= Enabling a polynomial number of disks

For each listed $I$ enable exactly the exterior tuples
with
$
               abs(Y_("out")(r^0))>=n^(-E)
$
for a fixed sufficiently large $E=E(d,C)$, chosen
after the collar bound. This test does not vary with
the current strengths $b$. At the center the exterior
squared moduli are between $1/P$ and $P$, and there
are at least $n-2d$ exterior edges. By (17) the
fraction enabled is at most $2^(-n) P$. Thus the
total number $N_"disk"$ of enabled disks is at most
$P$, including all listed $I$ and all cube choices.

Modify $U_0$ to $U$ by setting it to zero on inner
solutions $theta<tau$ with disabled exterior signs.
On such tuples the collar already has $U_0=0$ by
choice of $E$. Since the contact and exterior tuple
are locally constant in the inner region, this gives
a continuous subharmonic test on local holomorphic
branches.

Let $T(b)$ be its sum over all solutions at good
strengths, $T_("out")(b)$ the part with $theta>=tau$,
and $N_("in")(b)$ the number of enabled inner solutions.
Then uniformly throughout the strength annuli
$
       av_sigma (T_("out")(sigma b)+N_("in")(sigma b))<=P .       quad (18)
$
For the first term use the bijection changing signs
of both radicals and strengths. On each exterior-region
solution $U<=n^10 abs(Y)^2$, and (17) applies to the
entire cycle with $u\/l<=P\/tau$. On an inner solution,
changing signs samples the exterior tuple uniformly.
The contact is unchanged. Each average thus costs at
most $2^(-n)P$ per solution and $D_0<=2^n P$.

#pagebreak()
= Subtracting the logarithm

Write $b_I^+$ for the number of directed edges entering
$I$ from outside. This integer is at most $d$. On an
enabled inner lift in a disk with coordinate $z$, each
entering factor has modulus at most $P\/abs(z)$.
All remaining factors have polynomial upper bounds.
Thus
$
           U<= b_I^+ log frac(r_0,abs(z))+P .
$
Here $P$ absorbs the sum of $O(n)$ logarithms. By
Jensen's formula applied on each entire enabled disk,
$
 sum_(R(z)=0,abs(z)<r_0) log frac(r_0,abs(z))
      <= log frac(1,abs(R(0)))+O_(d,C)(log n).
$
Use increasing radii if needed. The summands on the
left are nonnegative, so this upper bound applies to
the sum restricted to inner lifts in our disk.

Define
$
    L(b)=sum_("enabled disks") b_I^+ log frac(1,abs(R(0))), \
    W(b)=max(0,T(b)-L(b)).
$
On good inputs $L$ is locally pluriharmonic by (13)
and (15). Every cube choice is taken over each enabled
exterior tuple. Thus $W$ is a single-valued nonnegative
continuous function, separately subharmonic there.
We have pointwise
$
     W(b)<= T_("out")(b)+P(N_("in")(b)+N_"disk").
$
Consequently (18) gives
$
                      av_sigma W(sigma b)<=P .                quad (19)
$
In particular no control is needed on the number of
roots in an individual disk or on the sizes of the
logarithms being subtracted.

#pagebreak()
= Comparing the initial input with the signs

Here is the one-variable step from #an.
Let $u>=0$ be continuous on $1/n<=abs(z)<=n$ away
from finitely many exceptional points, subharmonic
in the interior away from those points. Suppose
$(u(z)+u(-z))/2<=M$ wherever defined and $1,-1$
are good points. Then
$
                 u(1)<=(1+frac(4,n+1))M .
$
Enlarge the exception set by negation and conjugation.
On the right half-annulus compare
$
 v(z)=frac(u(z)+u(overline(z)),2) quad "with" quad
 g(z)=M re (1+frac(2z,n+z)+frac(2,1+n z)).
$
On the imaginary axis $v<=M$ by the paired bound.
On both circular arcs $v<=2M$ by nonnegativity.
The fractions have nonnegative real parts, and one
has real part one on each arc. Hence $v<=g$ on the
good boundary. Subharmonic comparison applies also
at punctures by adding to $v-g$ a small positive
multiple of $sum_b log(abs(z-b)\/(3n))$ over the
excluded points. Indeed $v<=2M$ throughout and the
correction drives the difference to minus infinity
at the punctures. Let the multiple tend to zero.

Apply this with $z=b_j \/ b_j^0$ and $u$ the average
of $W$ over signs of the first $j-1$ entries, starting
at $j=n$ and descending. At each step the later
entries are fixed at their initial values and the
earlier ones are arbitrary in their closed annuli of
radii $1/n,n$ relative to their initial entries.
For a good evaluation at $z=1$ each such line has only
finitely many exceptions, common to all sign choices.
The paired bound is exactly the previous estimate,
starting with (19). Hence
$
           W(b^0)<=(1+frac(4,n+1))^n P<=exp(4)P .             quad (20)
$

#pagebreak()
= Recovering the correction

Write $P_B=n^(O_(d,C,B)(1))$ for polynomial bounds now
allowed to depend on $B$. In the turn problem (15) and
the choice of $b^0$ give $L(b^0)<=P_B$ immediately.
Then (20) gives $T_("out")(b^0)<=P_B$.

For fibers we must allow $A_*=A_I$. Even at nearby good
inputs $abs(R(0))$ in (13) can be arbitrarily small.
We claim that the inner sum at $b^0$ is at least
$L(b^0)-P_B$. Enabled disks with
$abs(A'-A_I)>=exp(-n^(B+1))$ cost at most $d n^(B+1)$
each and need no recovery. Fix any remaining enabled
disk, so $abs([z^2]R)>=exp(-n^(B+1))$.

For $rho=n^(-K')$ with $K'$ sufficiently large, all
roots with $abs(z)<rho$ give inner lifts and these
are distinct across disks. Indeed $theta<=abs(z)^2$,
and the reconstruction is in the prescribed uniqueness
balls with exterior signs continued from $Q_I$. On
these roots,
$
                    U >= b_I^+ log frac(rho,abs(z)).            quad (21)
$
To see this, each entering factor has modulus at least
$P^(-1) abs(z)^(-1)$, and each leaving factor at least $1/4$.
The internal factors have modulus at least $1/P$ by
the initial bias choice and the estimate
$w_(i)(z)=w_i^0+O(P abs(z)^3)$. The exterior product
has modulus at least $n^(-E)\/exp(1)$. Thus for
$b_I^+>=1$ an inverse-power $rho$ absorbs all losses,
and for $b_I^+=0$ (21) is automatic. All choices can
be made before taking the final closeness required
for the real positive lifts.

#pagebreak()
= Lower Jensen estimate and conclusion

Take $rho$ as above, shrinking by at most a factor two
to avoid boundary zeros. By Cauchy's estimate at radius
$rho/2$, some point there satisfies
$
          abs(R(z))>= exp(-n^(B+1)) (rho/2)^2.
$
Normalize by a polynomial upper bound $P$ on the disk.
Since $log abs(R\/P)<=0$, the subharmonic Poisson
inequality there and the lower bound $1/3$ for the
Poisson kernel relative to the uniform circle probability
at radius $rho$ give
$
          av_(abs(z)=rho) log abs(R(z))>=-P_B .
$
Indeed the interior value of the normalized logarithm
is at most one third of its boundary mean. Hence
$
 sum_(R(z)=0,abs(z)<rho) log frac(rho,abs(z))
                     >= log frac(1,abs(R(0)))-P_B.
$
Apply (21) and add over the polynomial number of
enabled disks. This proves the claim. Subtracting
the inner sum from $T$ now gives, also for fibers,
$
                   T_("out")(b^0)<=W(b^0)+P_B<=P_B.
$

Each selected positive lift has $theta>2 tau$ and
$U_0>2$. By continuity each nearby simple lift contributes
at least one to this last outer sum. The neighborhoods
can be taken uniformly over the permissible biases
by compactness of their interval. The collar scale is
uniform too. Thus no dependence of the bias on $b^0$
affects passage to nearby data. Conservation of number
as above proves the assertions with multiplicity, adding
(1) for the rank-deficient points in the turn problem.
This completes Theorem 3.

#pagebreak()
= Scope of the contact conditions

For fixed $d$ these tests use polynomially many lists
of bounded length. For example suppose the nodes and
strengths are rational with numerators and denominators
of at most $n^B$ bits. Every *nonzero* value in (4)
then has modulus at least $exp(-n^(O_(d,B)(1)))$.
Indeed adjoining $d-1$ cube roots has degree at most
$3^(d-1)$. Multiplication by an integer of polynomial
bit size makes $H$ integral over the integers, since
a denominator clears a cube root of a rational number.
All conjugates have modulus at most exponential in a
polynomial, so the nonzero integer norm gives the
lower bound. The analogous statement holds for
$A_*-A_I$ at a rational level of the same bit size.
This gives a sufficient arithmetic check under (8).
Exact resonances at the prescribed level still matter.

There are two distinct exceptional phenomena. A shared
upper root of $Q,N$ on the positive locus gives the
unconditional count (1). In contrast, (4) tests
complex limiting points with *zero* evaluations, away
from the positive locus. If both leading quantities
at one such point vanish, the logarithmic correction
may require a lower bound on later coefficients of
the analytic disk equation. The exceptional arc on
page nine shows that even the entire equation may
vanish at the original data. Condition (6) restricts
such exact families, without quantifying how small
all coefficients can simultaneously be.

Thus the polynomial bounds above have explicit
restrictions on the data. They do not count the
in-plane equilibria of the parabola, or establish a
polynomial bound for arbitrary spatial sites.
