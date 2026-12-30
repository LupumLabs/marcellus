#set document(title: "Choosing denominators for Coulomb counts on curves")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let dir = "../proofs/Max/Hypotheses/PolyMax/"
#let ann = "maxwell-annulus.typ"
#let dif = "maxwell-diffuse.typ"
#let ob = "maxwell-carrier-scales.typ"
#let avg = math.op("Avg")
#let re = math.op("Re")
#let im = math.op("Im")
#let ii = math.upright("i")

= Choosing denominators for Coulomb counts on curves

We count isolated zeros in all of $RR^3$, away from the sites, of
$
         F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3).
$
The $n$ distinct sites $p_i$ are real and the signed strengths
$q_i$ are real and nonzero. Let $Q=max_i abs(q_i)$ and call a
label *strong* if $abs(q_i)>=Q n^(-A)$ for a fixed $A>0$.
There is no lower bound on the other strengths.

*Integer grid theorem.* Use
$
         p(t)=(t,t^2,t^3), quad t=1,...,n .
$
If every $m$ consecutive labels contain at least $epsilon m$
strong labels, $1<=m<=n$, the count is at most
$
               exp(C_(A,epsilon) (m+log n)) . quad (1)
$
In particular, polynomial growth holds at $m=O(log n)$, even if
there are arbitrarily weak runs of length comparable to $log n$.

*One long gap.* Suppose all labels outside a central block of
$m$ consecutive labels are strong. Write $c$ for its center and
assume $n/4<=c<=3 n/4$. For fixed $delta>0$, the number of
isolated zeros with $norm(x-p(c))>=delta n^3$ is at most
$
              exp(C_(A,delta) (log n+m^2/n)) . quad (2)
$
In particular $m=O(sqrt(n log n))$ suffices for a polynomial
bound in this region.

Throughout $n>=4$ and constants in a hypothesis involving
$O$ are fixed. Here $0<epsilon<=1$. The estimates are uniform in the signs and
require no regularity or separation of the zeros. They extend
the #link(dir+"Challenge/Annulus/Twisted.lean")[Lean grid result]
by replacing a global strength comparison with local conditions.

#pagebreak()
= Overview

In the #link(ann)[annulus argument] the labels form a path.
Agreement of radius signs along the path pays for an entire
exponential factor in the complex degree. Large ratios of
radius moduli can be expensive. Even on this integer grid a
few very small strengths can give very deep complex contacts.

We use every label in the numerator of the sign test, and
freely distribute the denominator mass. This separates
three costs.

+ The total variation of a *clipped* logarithmic distance
  profile. On a bounded number of rational curves of fixed
  degree it is $O(log n)$ under a polynomial geometric margin.
+ The largest denominator mass times the possible contact depth
  at that label. We can assign zero mass to any weak label.
+ An error in replacing the counting measure on the labels by
  the weighted measure in the logarithmic profile. Only an
  upper bound is needed on complex arguments. At the real roots
  under consideration only a lower bound is needed.

The #link(dif)[geometric mean method] also uses nonuniform
denominators for subexponential bounds. Here a cyclic product
and estimates for logarithmic quadrature give polynomial
bounds. The simplest criterion is bounded gaps between strong
labels along an ordered curve. Even the choice of denominator
can depend on the individual root, at polynomial overhead.

For (1) we redistribute mass locally, matching two moments
per block. For (2) we move mass out of a weak interval by
harmonic measure on two rays, smooth the distribution, and
round it back to the grid. The last construction makes use of
the one-sided error criterion.

The #link(ob)[obstruction for the same grid] concerns the case
where almost all of the sites can be extremely weak. We leave
the unrestricted polynomial bound open. The new arguments
in this note are on paper.

#pagebreak()
= Profiles and a weighted theorem

Normalize the sites by a similarity so $norm(p_i)<=1$. Assume
the least singular value of every four distinct columns from
$
 P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1)
$
is at least $n^(-A)$. Enlarge $A>=1$ as necessary. Put
$
 g_i (z)=s norm(p_i)^2 - 2v dot p_i + t,
 quad z=(s,v,t) in CC^5, quad s t=v dot v.
$
The dot denotes the complex bilinear product and norms use
absolute squares. Always take $z!=0$. A physical position
corresponds to $z_x=(1,x,norm(x)^2)$, so $g_i (z_x)$ is its
squared distance to $p_i$.

Fix a sufficiently large $h=h(A)$, for instance $100(A+10)$.
Define
$
 d_i (z)=log frac(16 norm(z),abs(g_i (z))), quad
 ell_i (z)=min(d_i (z),h log n)
$
with $d_i=+infinity$ at zeros. Order the labels cyclically and put
$
 V=sup_z sum_(i arrow.r j) abs(ell_i (z)-ell_j (z)).
$
For $w_i>=0$, $sum w_i=n$, define
$
 P_w (z)=sum_i (w_i-1) ell_i (z), quad
 D_w (x)=sup_z P_w (z)-P_w (z_x),
$
$
 G_w=max_i w_i (log n+log (Q/abs(q_i))).
$
The suprema range over all the complex vectors specified above.

*Weighted theorem.* The number of isolated zeros $x$ for which
there exists such a $w$, possibly different for each zero, with
$D_w (x)<=D$ and $G_w<=G$, is at most
$
                 exp(C_A (log n + V + D + G)). quad (3)
$
One can replace the cyclic order by one chosen per root if
one has a polynomial-size list of candidate orders.

#pagebreak()
= Facts about the complex lifts

Use variable complex strengths $a_i$ with
$
      abs(q_i)/(2n)<=abs(a_i)<=2n abs(q_i)
$
and the lifts in $x in CC^3$ and nonzero complex radii
$
 r_i^2=g_i (z), quad z=(1,x,x dot x), quad
       sum_i a_i (x-p_i)/r_i^3=0 . quad (4)
$
Temporarily suppose the sites affinely span space. We recall
the needed estimates, also valid if the sites have norms at
most two and the margin is weakened by a factor two.

- Off a proper algebraic subset of strengths the number of
  complex lifts is constant and bounded by $64 n^3 2^n$.
  They are simple and continue locally holomorphically. See #link(ann)[page three of the annulus argument]
  and the #link(dir+"Annulus/Degree.lean")[degree bound].
- At any complex null vector $z$ at most three $d_i$ exceed
  $h log n$. At any lift in (4), for each label,
  $
      d_i <= C_A (log n + log (Q/abs(q_i))). quad (5)
  $
  These are the geometric exclusion and the individual
  distance estimate of #link(dif)[page four of the averaged
  denominator proof]. Indeed use its margin exponent $A+1$.
  It compares every other squared modulus to $abs(r_i)^2$
  by a power of $n Q/abs(q_i)$, and at least one other label
  has bounded depth or label $i$ itself does.

At a real position off the sites, at most one $d_i$ exceeds
$h log n$. Indeed testing two columns with coefficients $1,-1$
gives $norm(p_i-p_j)>=c n^(-A)$. If $norm(x)<=4$, use separation
and the definition of $h$. For $norm(x)>4$ all squared distances
are comparable to $norm(z_x)$.

All estimates below can be used for sufficiently large $n$.
A bounded initial range can always be covered by enlarging
constants using the degree bound and regularization on page six.

#pagebreak()
= A cyclic sign test

On (4) take
$
 U(r)=frac(product_(i arrow.r j) abs((r_i+r_j)/2)^2,
                    product_i abs(r_i)^(2w_i)).
$
It is locally a squared holomorphic modulus using logarithms
of nonzero radii. Let
$
          C_i=16 norm(z) exp(-ell_i (z))>=abs(r_i)^2.
$
Changing the radii by independent uniform signs $sigma$,
the relative signs on an open path obtained by deleting one
edge are independent. For an edge on the path the mean square
factor is $(abs(r_i)^2+abs(r_j)^2)/4<=max(C_i,C_j)/2$.
For the closing edge the factor itself is at most $max(C_i,C_j)$.
Hence
$
 avg_sigma U(sigma r)
   <=2^(1-n) exp( V/2+P_w (z)+sum_i w_i (d_i-ell_i)).
$
Indeed replace each maximum by the geometric mean times
$exp(abs(ell_i-ell_j)/2)$, and the means telescope against
the denominator using $sum w_i=n$. By (5) the last sum is
at most $C_A G_w$, since at most three labels contribute.

For positive physical radii,
$
                U(r)>=1/16 exp(P_w (z_x)). quad (6)
$
If no label was clipped, use the arithmetic-geometric mean on
each edge. If one label was clipped upward to $sqrt(C_i)$,
every other radius already exceeds or equals this value.
Replacing the one radius in the numerator increases each of
its two incident linear factors by at most two. Apply the same
mean inequality to the changed numerator and leave the
denominator unchanged. This proves (6) and avoids a lower
bound on the distance of a physical zero to any site.

#pagebreak()
= Paying only for the discrepancy

Take the sum of $U$ on the whole generic fiber. Its average over
signs of strengths is bounded by
$
           128 n^3 exp(V/2+sup_z P_w (z)+C_A G_w).
$
Indeed simultaneous radius and strength flips identify the
fibers, and we can make the generic open set sign invariant.
Apply the #link(ann)[annulus comparison] centered at an input
arbitrarily close to $q$, using factors of moduli in $[1/n,n]$
in each variable. This costs at most $(1+4/(n+1))^n<=exp(4)$.
The comparison uses subharmonicity on each variable line,
which follows from the local squared moduli. The generic
line exceptions are finite and the sign average bound gives
local boundedness of the nonnegative trace near them.

Positive lifts at any finite set of regular physical zeros
persist by simplicity and can be followed to those generic
inputs. Thus (6) proves (3) with a fixed $w$. In fact for the
isolated zeros in question the same fixed-weight bound follows
by #link(dir+"Splitting/Strength.lean")[strength regularization
in an open set]. Apply it to a finite sample with the open
condition $D_w (x)<D+1$. The sites are noncollinear by the
margin, and the strengths can be changed arbitrarily little,
so we can allow $G_w+1$.

If the original sites did not affinely span space, make a further
arbitrarily small perturbation to obtain full span after
regularizing. Keep the selected regular roots by the implicit
function theorem. The relaxed geometry holds, and $V$ and
the $D_w$ change arbitrarily little by joint continuity of the
clipped profiles on a compact set of unit null vectors. No
ordering or denominator has to be recomputed.

#pagebreak()
= Moving references and strong gaps

For a moving choice of $w$, observe on the unit null vectors that
each $ell_i$ has Lipschitz constant $O(n^h)$. This follows by
writing it as a constant minus
$
             log max(abs(g_i),16 n^(-h)).
$
All the $P_w$ therefore have Lipschitz constant $O(n^(h+1))$,
since $sum_i abs(w_i-1)<=2 n$. Cover the real unit vectors by
$n^(O_(A)(1))$ cubes of diameter at most $n^(-h-2)$. In each
occupied cube of normalized physical vectors choose a single
witness $w$ from one of the zeros counted there. It works for
all the others in the cube with $D+1$. Summing over the cubes
proves (3).

For any ordering write
$
        K=max_(1<=j<=n) abs(sum_(i=1)^j (w_i-1)).
$
Summation by parts gives $abs(P_w)<=K V$ everywhere, since the
last partial sum is zero. In particular if every run of weak
labels has length at most $b$ in cyclic order and there is a
strong label, reindex starting with a strong label. Move each
weak unit of mass to the preceding strong label. Then $K<=b$,
$max_i w_i<=b+1$, and the logarithm of one plus the count is
$
                 O_A ((b+1)(V+log n)). quad (7)
$

On $r$ rationally parametrized curves with coordinate numerators
and a common denominator of degree at most $d$, assign each
site to a curve and order by its real parameter, concatenating
the lists. A threshold on $ell_i$ is a polynomial inequality
of degree at most $4d$ on each list after clearing the squared
modulus. It changes truth value $O(d+1)$ times even with
equalities. Integrate threshold crossings over $[0,h log n]$ to
get $V=O_(A)(r(d+1)log n)$. Thus bounded strong gaps suffice
for a polynomial count at fixed $r,d$. The general
#link(ann)[low-crossing order] gives $V=O_(A)(n^(2/3)log n)$
without a curve hypothesis.

#pagebreak()
= The grid as a logarithmic quadrature problem

Return to $p(t)=(t,t^2,t^3)$ for $t=1,...,n$, using $p(t)/(2n^3)$
in the normalized estimates on the previous pages. The required
geometric margin holds with an absolute exponent. Before scaling,
any four finite columns have an integral Vandermonde minor of
modulus at least one. With $P_infinity$ present, use a
three-column Vandermonde minor and the last row. The scaling
only loses a fixed power of $n$, so use the cofactor formula.
Enlarge $A$ to cover this exponent. Here $V=O_(A)(log n)$.

At a fixed complex unit null vector the profile values use the
polynomial
$
    g(t)=s frac(t^2+t^4+t^6,4n^6)
               -frac(v dot p(t),n^3)+t_0 ,
$
where $t_0$ denotes the last vector coordinate. This polynomial
cannot be identically zero by inspection of its coefficients.
Write its complex roots with multiplicity as $alpha_1,...,alpha_k$,
$k<=6$. For $a in CC$ define
$
 L(u,a)=log max(1,abs(u-a)), quad
 E_w (a)=sum_(i=1)^n (w_i-1) L(i,a).
$
If $0<=w_i<=B$ and $sum w_i=n$, then uniformly
$
       P_w (z)=-sum_(j=1)^k E_w (alpha_j)+O_(A)(B log n). quad (8)
$
To check this, factor $g$ and replace every log distance by $L$.
The constant term disappears since the weights have the right
sum. The replacements agree with the original depth up to
that common constant except at at most $2k$ labels within one
of a root, and at most three clipped labels. Any two of the
modified sums of $L$ at grid points differ by at most
$6 log(n+1)$. Thus the exceptional errors after clipping are
$O_(A)(log n)$ each, by comparison with a nonexceptional label
for sufficiently large $n$. This proves (8).

#pagebreak()
= Two moments per block

We prove (1). We can assume $n>=8m$, since otherwise the
initial degree bound suffices. Partition the grid in order
into blocks of sizes between $8m$ and $16m$, absorbing a
short remainder. On a block of size $l$ use just the strong
labels among its first and last $m$ positions. Each end has
at least $epsilon m$ usable labels.

The means of the two usable lists lie on opposite sides of the
block center. Choose a mixture of their uniform probabilities
with mean exactly that center, and multiply by $l$ to get
the weights. They are bounded by $16/epsilon$. On each block
$
                   sum_i (w_i-1)=sum_i i (w_i-1)=0.
$
In particular $G_w=O_(A,epsilon)(log n)$.

For every $a in CC$ we have
$
                     abs(E_w (a))<=C_epsilon m . quad (9)
$
Indeed first take blocks within distance $32m$ of $re a$.
There are boundedly many. If $abs(im a)>=m$, $L$ there has
bounded oscillation. Otherwise subtract $log m$ on each such
block. The positive part of the result is bounded, and
the sum of the negative parts over the entire integer grid
is $O(m)$. For the latter, count at most $2m exp(-u)+1$
integers within distance $m exp(-u)$ of $re a$, then integrate
from $0$ to $log m$.

On every other block $L$ is an ordinary log modulus and the
second derivative in its first variable has modulus at most
$1/r^2$ with $r$ the distance of the block to $re a$.
Subtract the affine Taylor polynomial at the block center.
The remainder costs $O(m^3/r^2)$ on the block after summation
since the total absolute mass is at most $2l$. Summing in
both directions proves (9). By (8) we can take
$D=O_(A,epsilon)(m+log n)$, so (3) proves (1).

#pagebreak()
= A one-sided criterion for one gap

Suppose all labels outside a consecutive block of size $m$
and center $c$ are strong. Let
$
                 d=min(c-1,n-c).
$
We assume $d>=8m$. For $R>=8m$ we will count physical
isolated zeros $x$ such that every root $a$ of the polynomial
$
                g_x (t)=(x-p(t)) dot (x-p(t))
$
satisfies $abs(a-c)>=R$. Here $x$ is in the original units.
After normalization the polynomial used in (8) is just a
nonzero scalar multiple of this polynomial.

*Claim.* The count in this region has logarithm, using
$log(1+"count")$ to allow zero, at most
$
               C_A (log n + m^2/d + m^2/R). quad (10)
$
It suffices to construct weights supported outside the gap,
of total mass $n$ and bounded by an absolute constant, with
$
 E_w (a)>= -C(log n + m^2/d) quad (a in CC),
$
$
 E_w (a)<= C(log n + m^2/d + m^2/R)
              quad (abs(a-c)>=R). quad (11)
$
Indeed the first estimate bounds the complex supremum of
$P_w$ by (8), and the second bounds it below at the selected
real positions. Apply (3).

In the construction translate the real parameter by $-c$,
including in $L$ and in the test argument $a$. Thus the missing
grid labels satisfy $abs(t)<=m/2$ in the new coordinate.
The grid has step one and may consist of half integers. We
replace each missing unit by a probability outside the gap.
The first step is a continuous redistribution to two infinite
rays. It has exactly the right sign against *every* test
$L(dot,a)$.

#pagebreak()
= Sweeping a unit to two rays

For $m<=r<=2m$ and one missing label $t$, let
$
 Z(w)=frac(2r w,1+w^2), quad
 w_t=frac(t,r+sqrt(r^2-t^2)).
$
Thus $Z(w_t)=t$ and $abs(w_t)<1/3$. Take Poisson probability
on the unit circle from $w_t$, and use the image
$
             s=Z(exp(ii theta))=frac(r,cos theta).
$
Ignore the two poles, of probability zero. For any $a in CC$,
$
 E log abs(s-a) - log abs(t-a)>=0, quad (12)
$
where $E$ here denotes expectation. To see this, factor
$Z(w)-a$ into linear factors and a constant, with poles only
at $plus.minus ii$. The two zeros for $a!=0$ have product one
and hence at most one lies in the disk. When $a=0$ the
numerator is linear. Each zero $b$ in the open disk contributes
$
                    log abs(frac(1-overline(b) w_t,w_t-b))
$
to (12), with value $+infinity$ if $b=w_t$. Zeros and poles
on or outside the circle contribute zero. These are the
Poisson identities for a linear factor, obtained by reflecting
an interior zero and using the harmonic mean formula. Boundary
factors follow by radial limits, since their log singularities
on the circle are integrable with uniformly vanishing integrals
on small arcs.

For $abs(a)>=7m$ the error in (12) is at most $C m/abs(a)$.
Indeed $Z(b)=a$ gives $1-abs(b)^2<=2 r/abs(a)$, so $b$ is
separated from $w_t$, and
$
 abs(1-overline(b) w_t)^2-abs(w_t-b)^2
              =(1-abs(w_t)^2)(1-abs(b)^2).
$
Averaging (12) over $a+exp(ii phi)$ gives the same one-sided
estimate for $L$, with the upper estimate for $abs(a)>=8m$.
This uses the circle mean identity for the logarithm. Fubini
applies since the positive parts have finite mean and the
circle-averaged log is nonnegative.

#pagebreak()
= Smoothing and replacing the tails

Also average $r$ uniformly over $[m,2m]$. The estimates just
obtained persist. The density of the resulting distribution
of $s$ is at most
$
      C/m quad (abs(s)<=4m), quad
      C m/s^2 quad (abs(s)>4m). quad (13)
$
Indeed the Poisson density on angles is bounded by an absolute
constant. Changing variables with fixed $r$ gives a bound
$
      frac(C r,abs(s) sqrt(s^2-r^2)) quad (abs(s)>r)
$
and zero otherwise. Integrate this bound with respect to
$d r/m$, using the elementary primitive of $r/sqrt(s^2-r^2)$.

Keep the part with $abs(s)<=d$, and distribute the rest uniformly
on $[d/2,d]$. For each missing unit, this alters the average
of $L(s,a)$ in absolute value by at most $C m/d$, uniformly
in $a$. To verify the bound put $y=s/d$, $b=a/d$ and cancel
$log d$ using preservation of mass. The absolute change is at
most $C m/d$ times
$
 integral_(abs(y)>=1/2)
 frac(abs(log max(1/d,abs(y-b))-log(1+abs(b))),1+y^2) d y.
$
This integral is bounded uniformly. The positive part inside
the absolute value is at most $log(1+abs(y))$. For bounded
$b$ the negative part has at worst a translated integrable
log singularity. For $abs(b)>=4$ it is bounded by a constant on
$abs(y)<=abs(b)/2$. On the rest use the bound
$
    log(1+abs(b))+ max(0,-log abs(y-b)).
$
The first term is integrated against a tail of mass $O(1/abs(b))$
and the second has bounded integral on the line. This proves
the claimed tail estimate. The normalization by $log(1+abs(b))$
is legitimate because the two replaced masses agree.

#pagebreak()
= Rounding and the physical region

After summing over the $m$ missing units, the added density
is bounded by a constant by (13) and the tail estimate on
mass. Its support is in $m<=abs(s)<=d$. Round to the nearest
grid label. Every destination is outside the missing block,
since the outermost missing label has modulus $(m-1)/2$.
Endpoint ties may be resolved toward the outside of the block.
The original endpoints in the translated grid include
$-d,d$ or extend beyond them.

Rounding changes the total against any $L(dot,a)$ by at most
$C log n$. Indeed a displacement of at most $1/2$ gives a
change at most $C/(1+abs(s-re a))$ by the derivative of
the truncated log, and we integrate a bounded density over
an interval of length at most $2n$. The rounded masses at each
label are bounded. Add one at every original label outside
the block, and put zero inside it.

For the first inequality in (11), the initial redistribution
had the correct sign by (12), and the two corrections cost at
most $C(m^2/d+log n)$. For the second inequality, the first
step cost at most $C m/R$ per missing unit. This proves (11)
and hence (10).

*Back in space.* For $abs(a-c)<=n$ one has
$
                 norm(p(a)-p(c))<= C n^2 abs(a-c).
$
If $norm(x-p(c))>=delta n^3$, a root of $g_x$ must therefore
have $abs(a-c)>=c_delta n$. Indeed a complex perturbation
$u$ of a nonzero real vector $v$ with $norm(u)<=norm(v)/4$
cannot make its bilinear square vanish, by expansion.
For a central block this gives (2) using (10). If either
$d<8m$ or $c_delta n<8m$, the degree bound suffices after
enlargement of the constant in (2), since then $m>=c'_delta n$
for large $n$.

#pagebreak()
= Scope

For (1) the local placement of the strong labels suffices,
even when a positive proportion of all labels have arbitrarily
small strengths. For (2) all the weak labels can be consecutive.
This costs a restriction on the roots. The estimate inside or
near the long gap may be substantially worse, since a real root
there can see a deep drop in the weighted profile.

The integer parameters enter twice. They give the initial
polynomial geometric margin and make the logarithmic quadrature
uniform near the zeros of a degree-six polynomial. The proof of
(1) through (9) also works with a fixed-degree parametrization
on a uniform real grid whenever one has the four-column margin.
For a rational curve, take the difference of the profiles at
two unit null vectors first, so the fixed denominator cancels
at every label where neither depth was clipped. Factor both
numerators in the grid index as on page eight. Again only
boundedly many exceptional labels occur and their errors are
$O_(A)(log n)$ at fixed degree, by the same comparison with a
nonexceptional label. No bound on the coefficients is needed.

For example (7) applies on any ordered low-crossing sample
with a bounded run of weak labels. It does not require that
such runs be well spaced in the parameter. In (1), by contrast,
one can take runs whose lengths tend to infinity. The constants
implicit in that result allow any fixed positive density
$epsilon$ of strong labels in the prescribed windows.

The results concern isolated physical equilibria. No additional
zeros have been assumed to persist under an arbitrarily large
change of strengths. The annulus estimate, geometric
exclusion, regularization and complex degree bound have
separate Lean proofs. The weighted criterion, logarithmic
quadrature and one-sided redistribution here are paper proofs.
