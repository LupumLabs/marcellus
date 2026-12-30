#set document(title: "A square-root saving for the unrestricted Coulomb count")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.74in), numbering: "1")
#set text(size: 13.3pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let orth = link("maxwell-orthant.typ")[the orthant argument]
#let maxc = link("../proofs/Max/Hypotheses/PolyMax/Challenge/Maximum.lean")[the maximum theorem]
#let lean = link("../proofs/Max/Hypotheses/PolyMax/Challenge/Concentration/SquareRoot.lean")[Lean proof]
#let limit = link("maxwell-window-limit.typ")[sharpness example]
#let sgn = math.op("sgn")
#let card = math.op("card")

= A square-root saving for one signing

Let $M(n)$ be the maximum number of isolated equilibria of
$n$ distinct point charges of arbitrary nonzero real strengths
in three dimensions. Count only points off the sites.

*Theorem.* There is an absolute constant $C$ such that
$
                      M(n) <= C 2^n n^(5/2) .
$

The full complex count has order $2^n n^3$. The previous
concentration bound from #orth saves a factor of order
$sqrt(n)/(log n)$. Here the full factor $sqrt(n)$ survives.
There is no separation, height, strength ratio, regularity
or general position hypothesis in the final statement.
The exponential base remains two.

We use three changes together.

+ Ask for agreement of selected signs with reference
  signs. On the accepted sheets a polynomial of degree
  linear in $n$ cancels the remaining parity.
+ Use a greedy ordering of the references to give rational
  weights concentrated near the observation point, without
  taking a growing power of any individual distance.
+ Charge the spatial degree allowance only on branches
  of the rank computation that exhaust the ratio degree.
  This permits a linear spatial allowance and a constant
  shift of the central binomial cutoff.

The #lean gives $M(n)<=10^155 2^n n^2 (floor(sqrt(n))+1)$ for
every $n>=1$. The constant is generous. The earlier estimate
remains smaller at practical sizes.

#pagebreak()
= Which real roots to keep

Write $p_i$ for the sites, $q_i$ for their strengths and
$
              F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3) .
$
By #maxc we can start with a configuration attaining
$M(n)$ with every equilibrium nondegenerate. We work at
sufficiently large $n$. The known finite bound covers each
of the remaining sizes. Perturb the sites first if necessary
to span space affinely, keeping the selected roots by
the implicit function theorem.

Fix any anchor $a$ and any unit vector $e$. Use small $t>0$
and write
$
       d_i=sqrt(norm(x-p_i)^2+t^2), quad d=d_a, quad
       R_(i j)=norm(p_i-p_j).
$
For signs $sigma_a=1$, $sigma_i=plus.minus 1$, put
$v_i=sigma_i d/d_i$. Use the three equations
$
    G=sum_i q_i v_i^3 (x-p_i)-t(d^2-t^2)e=0.               quad (1)
$
On the all-positive branch the equations at $t=0$ are
$d^3 F=0$, so the selected roots persist for small $t>0$.
For such a fixed $t$ vary the strengths slightly so that
all real roots on all signings are simple. The strength
derivatives span at every point by affine spanning, so this
follows by Sard's theorem on each of finitely many sheets.

All these roots form a finite list. The ratios are smooth
and bounded for fixed positive $t$, and the quadratic tilt
dominates at infinity. Compactness and simplicity suffice.
The list includes any roots at sites of the softened system.
Our task is to bound the all-positive part of the list.
The following estimates work simultaneously for every
$x$ and $t>0$.

#pagebreak()
= A rational choice of nearby references

Fix any nonempty subset $T$ of labels. Write
$r=min_(l in T) d_l$. Order $T$ by starting with any one
site and always taking a site farthest from the chosen set.
Write $lambda_l$ for the distance to the chosen set on
insertion, with $lambda_l=infinity$ at the start. Put
$
   a_l=d_l^(-16) (frac(lambda_l^2,d_l^2+lambda_l^2))^2 .
$
Use one for the parenthesized factor at the first site.
These weights are rational in the squared distances. We
claim
$
   sum_(l in T) a_l (d_l/r)^12 <= C_0 sum_(l in T) a_l         quad (2)
$
with an absolute $C_0>=1$.

For every $s>0$ the labels with $lambda_l>=s$ have pairwise
distance at least $s$ and cover $T$ within distance $s$.
Indeed the insertion distances are nonincreasing, and the
first omitted site was farthest. At $s=r$ some such label
therefore has $d_l<=2r$, so $sum_l a_l>=c r^(-16)$.

For $D>=r$ consider $D<=d_l<2D$. All such sites lie in the
three-dimensional ball of radius $2D$ about $x$. Those with
$lambda_l>=D$ number $O(1)$ by packing. Those with
$2^(-b-1)D<=lambda_l<2^(-b)D$ for $b>=0$ number
$O(2^(3b))$, and the squared factor in $a_l$ is at most
$2^(-4b)$. Its sum over the shell is bounded. Thus the
shell costs $O(D^(-4) r^(-12))$ on the left of (2).
Sum over $D=2^k r$, $k>=0$, to prove (2).

#pagebreak()
= Which labels to test

For each site $i$ choose a nearest other site $h(i)$ once
and for all. Abbreviate $h=h(i)$ in expressions indexed by
$i$ and put $rho_i=R_(i h)$.
Now take $r=min_i d_i$ over *all* sites. Choose a minimizing
label $o$. For $i!=o$ set
$
       B_i=(frac(rho_i,d_i))^6
           (frac(r,d_i)+frac(r,d_h)+frac(r^2,d_i d_h))^6 .
$
We claim $sum_(i!=o) B_i<=C_1$ for an absolute $C_1$.
Always $rho_i<=d_i+r<=2 d_i$ for $i!=o$.

First take indices with $d_h>=d_i/4$. On each shell
$D<=d_i<2D$ the open balls of radii $rho_i/2$ about these
sites are disjoint and contained in a ball of radius $4D$
about $x$. Hence $sum rho_i^3<=C D^3$ there. The sum of
$B_i$ on this part of the shell is $O((r/D)^6)$.

Now take $d_h<d_i/4$ and use shells $D<=d_h<2D$.
Then $rho_i>=d_i-d_h>3d_i/4$. There are $O(1)$ such
labels with $d_i<=16D$ by packing. For the remaining
ones write $b_i=(p_i-x)/d_i$ in the closed unit ball.
For two of them with $d_i>=d_j$,
$
 d_i-2D<=rho_i<=R_(i j)<=d_i-d_j+d_j norm(b_i-b_j) .
$
Thus their $b_i$ are separated by at least $1/2$, giving
$O(1)$ further labels. Each contributes $O((r/D)^6)$.
Both shell bounds are summable, proving the claim.

#pagebreak()
= One of finitely many blocks succeeds

There is a fixed collection of sets $E$ with all the following
properties, for sufficiently large $n$.

+ There are at most $L$ sets, each of size at least $n/L$,
  for an absolute $L$.
+ For every set, $a in T$ and $h(i) in T$ whenever $i in E$,
  where $T$ is the complement of $E$.
+ At every $x,t$ some set has $o in T$ and
  $sum_(i in E) B_i<=1/(2C_0)$.

Indeed mark all sites independently with probability one
half. The expected number of marked non-anchor labels
with unmarked neighbor is $(n-1)/4$. Fix a marking attaining
at least this number. From these labels take $b$ disjoint
equal blocks, discarding fewer than $b$ labels, where
$b>1+2C_0 C_1$ is a fixed integer. Take $L$ sufficiently
large compared with $b$. At most one block contains $o$,
and averaging the bound of page four over all other blocks
gives the assertion.

The choice of blocks precedes the observation point. For
each fixed block order its complement as on page three.
The root list may be counted separately for each block.
This costs a constant. There is no partition by the
identity of a nearest site in the signed count.

In the following pages fix such a block. Put
$
             m=card E, quad s=card T-1, quad n=m+s+1 .
$
In particular $m$ is comparable to $n$. The letters $s$
and $t$ denote a number of reference variables and the
softening parameter, respectively.

#pagebreak()
= Two blocks for the same sheets

Use a first block of dimension $4+s$ with entries
$u,x$ and $w_l$ for $l in T without {a}$. A second block
of dimension $m$ has entries $v_i$ for $i in E$. Set
$
      D_i=u+norm(p_i)^2+t^2-2 x dot p_i, quad w_a=D_a .
$
The graph rows are
$
      u-norm(x)^2=0, quad w_l^2-D_l D_a=0 quad (l in T without {a}),\
      D_i v_i^2-D_a=0 quad (i in E).
$
On them $D_i=d_i^2$ at every real point. We use
$v_l=w_l/D_l$ for references, so $w_l=sigma_l d d_l$.
Write $P=product_(l in T without {a}) D_l$. Use the force
rows $P^3 G=0$ from (1), with $d^2$ replaced by $D_a$.
Write these as polynomials, using $P v_l=w_l (P/D_l)$
off the anchor, $P v_a=P$. With $A=3s+1$ the row bidegrees are
$
       (2,0) " repeated " s+1 " times", quad
       (A,3) " three times", quad
       (1,2) " repeated " m " times".
$
Use the same order of labels for variables and equations.
All real roots are simple. Indeed we changed variables
from all ratios to the new ones with Jacobian $P>0$,
multiplied each reference row by its $D_l$ and each force
row by $P^3$. Locally these multiplications are invertible.

There is no real root at projective infinity. If the first
homogenizing coordinate vanishes then $x=0$ by the norm
row, and all homogeneous $D_i$ equal $u$. The monic
rows give $w_l^2=u^2$, so $u!=0$. In either spatial
chart every $D_i$ is therefore nonzero at a candidate
root. The last rows force the second homogenizing
coordinate nonzero. At first-block infinity the remaining
force is the nonzero tilt times $P^3$ after setting the
second homogenizing coordinate to one.

#pagebreak()
= Testing agreement

On a real lift let $r_i=sigma_i d_i$ for every label.
For $i in E$ and $l in T$ put
$
  U_i=frac(r_h,r_i)-1, quad
  V_(i l)=frac(R_(i l) R_(h l),r_i r_h)-1,
                 quad h=h(i) .
$
Accept precisely when
$
       sum_(i in E,l in T) a_l U_i^6 V_(i l)^6
                        < sum_(l in T) a_l .                  quad (3)
$
If $sigma_i!=sigma_h$, then $U_i < -1$ and
$V_(i l)<= -1$ for every $l$. Thus acceptance implies
agreement on every tested pair.

Conversely on an all-positive lift,
$
 abs(U_i) <= frac(rho_i,d_i), quad
 abs(V_(i l)) <= frac(d_l,d_i)+frac(d_l,d_h)+frac(d_l^2,d_i d_h) .
$
The second inequality follows by expanding the product,
since $abs(R_(i l)-d_i)<=d_l$ and likewise for $h$.
Use the block on page five with $o in T$ and small sum.
Because $d_l/r>=1$, the left side of (3) is at most
$
      sum_(i in E) B_i dot sum_(l in T) a_l (d_l/r)^12
                         <= frac(1,2) sum_(l in T) a_l .
$
This proves coverage.

There is no need to remove each reference sign by a
separate test. For
$
    J=product_(l in T) w_l dot product_(i in E) w_(h(i)),
             quad chi=product_k sigma_k ,
$
on *every* accepted lift we have $sgn(J)=chi$. Indeed
$sgn(w_l)=sigma_l$ and all tested signs agree with the
indicated reference signs. This cancellation holds even
when many reference signs are negative.

#pagebreak()
= The two polynomial signs

On the graph
$
       U_i=frac(w_h v_i,D_a)-1, quad
       V_(i l)=frac(R_(i l) R_(h l) w_h v_i,D_h D_a)-1 .
$
In (3) clear all denominators by a common positive
polynomial to write the test as $B>0$. For example use
$
       D_a^12 product_(l in T) D_l^14
                    product_(l in T without {l_0})(D_l+lambda_l^2)^2 ,
$
where $l_0$ is the first reference in the greedy ordering.
Each summand uses $D_l^8$ in its weight and $D_h^6$ in
the second factor, allowing $l=h$. Each numerator after
clearing has degree $O(n)$ in the first block and at most
twelve in the second. The correction $J$ has bidegree at
most $(n,0)$.

Subtract from $B$ a sufficiently small positive constant
to obtain $B'$ nonvanishing on the finite real list, with
$B'>0$ at exactly the accepted points. The total number
accepted is
$
              frac(1,2) sum_"roots" chi (sgn(J)+sgn(J B')) .  quad (4)
$
We used $J!=0$ everywhere on the list. A test of agreement
may accept many different signings. All of these contribute
positively in (4).

It thus suffices to bound
$
             abs(sum_"roots" chi sgn(Q))
                         <= C 2^n n^(5/2)                    quad (5)
$
for every nonvanishing real polynomial test $Q$ of the
indicated bidegrees, with a fixed linear first-degree
bound. The distinction between linear first degree and
constant second degree will be essential.

#pagebreak()
= The signature comparison

Recall pages three and six to eight of #orth.
With all signed ratios as variables there is a polynomial
$H$ of bidegree $(6,15)$ such that $sgn(H det D F_0)=chi$
on the simple real sample, where $F_0$ is the full system
there. This follows by taking the determinant of the
derivative of (1) along the graph, scaled by $D_a$ before
taking the determinant. The remaining pivots are one and
$2D_i v_i$ for all non-anchor labels. Substitute the new
ratios and multiply $H$ by $P^15$. Its bidegree is now at
most $(6+15s,15)$, since each substituted numerator
$P v_i$ has bidegree at most $(s,1)$. The sign identity
persists by positivity of the changes on page six.

Deform the full system toward a product of linear forms
in general position in the two projective blocks, of
the given row bidegrees. At generic parameters the number
of complex roots is
$
 N_0 &= [X^(4+s) Y^m] (2X)^(s+1) (A X+3Y)^3 (X+2Y)^m \
     &= 2^(s+1) sum_(k=0)^3 binom(3,k) A^(3-k) 3^k
                                binom(m,k) 2^(m-k) .
$
We take $m>=3$. The product model has exactly this
number of affine simple roots by selecting one factor
per row. Simplicity and absence of roots at infinity
then hold off finitely many parameters by projectivity
and elimination, and the count is constant there.
At good real parameters near the original system the
real sample is exactly the continuation of the simple
real roots, by compactness and the boundary check.
The signs of the corrected multiplier times the
Jacobian persist.

#pagebreak()
= Where to truncate

Multiply the determinant of the divided differences of
the deformed rows by the new $H$ times $Q$ at the first
endpoint, perturbing this multiplier by a small real
constant to keep it nonzero on the entire complex sample.
The matrix of values is diagonal, with the indicated
multiplier times the Jacobian on the diagonal. On
conjugation-symmetric weights this is a nonsingular real
quadratic form in $N_0$ dimensions. Each nonreal pair adds
one sign of each kind. Thus its signature is the signed
sum in (5).

Across the two endpoints each monomial has total
bidegree bounded by
$
                         (m+c,m+36)
$
for $c=O(n)$ sufficiently large. Indeed subtract the
number of variables in each block from the sum of row
degrees, then add the degrees of the multiplier. In
the second block this gives $2m+9-m+15+12$. Take
$c>=3A+s+1$. Put $h=floor((m+36)/2)$. Every separated
term has at least one side in bidegree $(m+c,h)$,
using inclusive bounds.

Let $R$ be the evaluation rank at this bidegree on the
full complex sample. The real weights annihilating that
space have dimension $N_0-R$, by complexification.
They are totally isotropic by the separated expansion.
Both indices are therefore at least $N_0-R$, giving
$
              abs(sum_"roots" chi sgn(Q))<=2R-N_0 .          quad (6)
$
We may bound $R$ by the dimension at this bidegree
modulo the row multiples of the product model. Indeed
evaluations kill the multiples on each good fiber, and
any nonzero minor of the matrix of multiples at the
product model survives off finitely many parameters.
Choose the good parameter near the original system to
respect this bound too.

#pagebreak()
= A charge only at exhaustion

Split product rows as on page eight of #orth. Selecting
a factor costs the degrees of its skipped predecessors.
The inequality follows by imposing the first factor,
then covering the kernel of this quotient by its
multiples modulo the residual product. Keep spatial
factors first.

Select one factor from each of the $s+1$ quadratics,
then one per force row. If $k$ force rows select a
ratio factor there are
$2^(s+1) binom(3,k) A^(3-k) 3^k$ choices. There remain
$k$ spatial slots and $m$ binary rows. The ratio
degree $b$ still available is at most $h$, and the
spatial degree $x$ satisfies $m<=x$ and $x+k<=m+c$.
Indeed at most $s+1+3A$ spatial and six ratio degrees
have been spent, and at least $k$ spatial degrees.

With $l$ binary rows left the corresponding bounds
are $l<=x$ and $x+k<=l+c$. At $b=0$ stop, using at
most $binom(x+k,k)<=binom(l+c,k)$ spatial monomials
modulo the selected linear equations. Otherwise the
three children have $(l,k,b)$ replaced by
$
     (l-1,k-1,b), quad (l-1,k,b), quad (l-1,k,b-1).
$
Omit the first if $k=0$ by excess spatial equations.
An overfull block kills the quotient whenever there
is still positive degree in that block. At $l=0$,
$b>0$ there is thus at most one dimension if $k=0$
and none otherwise.

The earlier estimate allowed for a spatial excess on
all branches. Here only the branches using up the last
ratio degree need this allowance. We keep the number of
ways to arrive at exactly that boundary.

#pagebreak()
= The central coefficient

Put $S(l,b)=sum_(j=0)^b binom(l,j)$. Use the bound
$
 V(l,k,b) &= binom(l,k) S(l-k,b) + E(l,k) binom(l,b), \
 E(l,k) &= binom(l+c,k)-binom(l,k) ,
$
with first term zero for $k>l$. This gives exactly
$binom(l+c,k)$ at $b=0$ and handles the terminal cases
at $l=0$. The first term satisfies the three-child
recursion by Pascal's identity. For the second term
use
$
 E(l,k)=E(l-1,k)+E(l-1,k-1)
$
for $k>=1$. The two ratio children together use
$E(l-1,k) binom(l,b)$, and the spatial child uses
$E(l-1,k-1) binom(l-1,b)$, which fits. At $k=0$
the excess vanishes.

For $0<=k<=3$, $b<=h$ and $m$ comparable to $n$,
$
 V(m,k,b) <= frac(1,2) binom(m,k) 2^(m-k)
                           + O(2^m n^(k-1/2)) .
$
Indeed by symmetry $S(m-k,h)$ exceeds half the mass by
at most a constant number of central coefficients.
The second term costs $O(n^k)$ times *one* central
coefficient, also within this bound since
$binom(m,floor(m/2))=O(2^m/sqrt(m))$.

Multiply by the choice counts on page eleven and sum.
Since $A=O(n)$ we get $R<=N_0/2+O(2^n n^(5/2))$.
This proves (5) by (6). Equation (4) and the fixed
collection of blocks prove the theorem.

The #limit attains this order for the general signed
estimate (6) with different force rows. It leaves open
whether $M(n)$ is subexponential or polynomial.
