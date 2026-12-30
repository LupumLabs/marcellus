#set document(title: "Several central windows in a signature estimate")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.74in), numbering: "1")
#set text(size: 13.3pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let rk = math.op("rank")
#let sym = math.op("sym")
#let sig = math.op("sig")
#let sgn = math.op("sgn")
#let refs = link("maxwell-reference-signs.typ")[the reference sign argument]
#let sharp = link("maxwell-window-limit.typ")[the single window example]

= Several windows in a signature estimate

In #refs one degree cutoff saves a square root in the
signed estimate. We give a linear algebra criterion under
which $k$ such savings multiply. The factors in the test
have to act separately on the $k$ degrees. We allow errors
measured by rank. Whether one can meet the criterion for
all the required Coulomb factors is a separate question.

Take a finite-dimensional real space $A$ graded by tuples
$a in RR^k$. Write $A_a$ for the summands, only finitely
many of which are nonzero. On $A$ fix a nonsingular
symmetric form $D$ with
$
           D(A_a,A_b)=0 quad "unless" quad a+b=0 .
$
Fix widths $d_i>=0$ and endomorphisms $T_i$ for $1<=i<=k$.
Each $T_i$ must send $A_a$ into the sum of $A_b$ with
$b_j=a_j$ for $j!=i$ and $abs(b_i-a_i)<=d_i$.
Assume the following bounds with a common $r>=0$.
$
  dim ker T_i <= r, quad rk(D T_i-T_i^top D) <= r, \
  rk(T_i T_j-T_j T_i) <= r .                                   quad (1)
$
Use $sym B=(B+B^top)/2$ and let signature mean positive
index minus negative index, ignoring the kernel.

*Theorem.* Put $C_0=0$, $C_k=32 k^2+20 C_(k-1)$ for $k>=1$.
Then
$
 abs(sig sym(D T_1 dots T_k))
 <= sum_(a: forall i, 2 abs(a_i)<=d_i) dim A_a + C_k r .         quad (2)
$
In particular $C_k<=64 dot 20^(k-1)$ for $k>=1$, by summing
$sum_(j>=1) j^2/20^(j-1)<2$. No separate reflection symmetry
of the dimensions in each coordinate is needed.

#pagebreak()
= A nonsingular first factor

We prove (2) by induction on $k$. At $k=0$ the sum of the
dimensions is $dim A$, so the bound holds. We use two
elementary facts. Restricting a symmetric form to a subspace
of codimension $s$ changes its signature by at most $s$, since
each index drops by between zero and $s$. Changing a symmetric
matrix by rank $s$ thus changes its signature by at most $2s$,
by restricting both forms to the kernel of the difference.

Assume $k>=1$. Replace $T_1$ by
$
            B=(T_1+D^(-1) T_1^top D)/2 .
$
The change has rank at most $r$ and preserves the required
degree bounds by the opposite pairing of $D$. The signature
in (2) changes by at most $4r$ after symmetrization. Put
$H=D B$. Then $H$ is symmetric with nullity at most $2r$.
For $i>1$,
$
     rk(B T_i-T_i B)<=3r, quad rk(H T_i-T_i^top H)<=4r ,
$
by (1) and the rank of the change.

We may perturb $B$ further by an arbitrarily small real
multiple of the identity to make $H$ nonsingular. Both last
bounds persist. To charge this perturbation, the nullity
before perturbing of $sym(H T_2 dots T_k)$ is at most
$
           (k+1+4(k-1)+binom(k-1,2))r <= (k+2)^2 r .
$
Indeed the unsymmetrized product has nullity at most $(k+1)r$.
To compare with the transpose, move each factor across $H$ and
reverse the remaining order using adjacent interchanges.
Each move costs at most $4r$ and each interchange at most $r$.
Here and below rank does not increase on multiplying by other
matrices. By continuity, for a sufficiently small perturbation
the signature changes by at most this nullity, as all the
nonzero eigenvalues keep their signs.

#pagebreak()
= Removing the first degree

From now on $H=D B$ uses the perturbed factor. Keep the
grading by the last $k-1$ coordinates, called the remaining
grading. The pairing of $H$ is still opposite for that
grading. Take the subspaces spanned by the indicated summands
$
        L={a_1 < -d_1/2}, quad U={a_1<=d_1/2} .
$
Then
$
                   L subset.eq L^(perp_H) = B^(-1) U .
$
Indeed $U=L^(perp_D)$ by the opposite perfect pairing, and
$B L subset.eq U$ by the degree condition.

Choose complements homogeneous for the remaining grading,
$
                 L^(perp_H)= L ⊕ W, quad A= L ⊕ W ⊕ Z .
$
The restriction $D'=H|_W$ is nonsingular since the radical
of $H$ on $L^(perp_H)$ is $L$. This form still pairs opposite
remaining grades. In each remaining grade the dimension
of $W$ is precisely the dimension in $A$ with that grade and
$abs(a_1)<=d_1/2$, since $B$ is invertible in each remaining
grade.

Every $T_i$ with $i>1$ preserves $L$. Its block from $W$ to
$Z$ has rank at most $4r$. Indeed pairing this block against
$L$ by $H$ detects its full rank, since $H$ pairs $L$ and
$Z$ perfectly. And for $v in L$, $w in W$, we have
$
  H(v,T_i w)=H(v,T_i w)-H(T_i v,w) ,
$
so the estimate on page two applies.

For each $i>1$ set this block to zero, calling the resulting
operator $U_i$. It respects the same remaining degree bounds
as $T_i$ because the projections are homogeneous. Each $U_i$
preserves both $L$ and $L ⊕ W$.

#pagebreak()
= Passing the error bounds to the quotient

For $i,j>1$ we have
$
 dim ker U_i <=5r, quad rk(H U_i-U_i^top H)<=12r, \
 rk(U_i U_j-U_j U_i)<=17r .                                quad (3)
$
These follow from the preceding estimates by charging $4r$
per changed factor per product. The $U_i$ induce operators
$S_i$ on $(L ⊕ W)/L$, identified with $W$. They satisfy (1)
for $D'$ with $20r$ in place of $r$.

Indeed the nullity of any diagonal block of an upper block
triangular matrix is bounded by the nullity of the full
matrix. One way to see this is to take the invariant flag
defining the blocks. On a subquotient the kernel dimension
is at most that of the restriction to the larger subspace,
by taking the inverse image of the smaller subspace.
Commutators descend, and the middle block of
$H U_i-U_i^top H$ is $D' S_i-S_i^top D'$, since $H(W,L)=0$.
This proves all three bounds.

It remains to compare signatures. Changing $T_i$ to $U_i$
for $i>1$ costs at most $16(k-1)r$ in signature after
symmetrizing. Put
$
            Y=sym(H U_2 dots U_k) .
$
As on page two, the unsymmetrized product has nullity at
most $5(k-1)r$. Moving factors and reversing order using (3)
gives
$
             dim ker Y<=17 binom(k,2) r .
$
In the order $L,W,Z$ the symmetric form $Y$ has blocks
$
   mat(0,0,J; 0,Y',E; J^top,E^top,F), quad
     Y'=sym(D' S_2 dots S_k).
$
The zero blocks and the displayed middle block follow from
the invariant flag and $H(L,L ⊕ W)=0$.

#pagebreak()
= The signature comparison

The matrix $J$ is square since $dim L=dim Z$. Put
$e=dim ker J$. The left kernel of $J$ in $L$ lies in the
radical of $Y$, so $e<=dim ker Y$. Delete the right kernel
in $Z$, keeping any complement. This restriction changes
signature by at most $e$. Now discard the left kernel in
$L$, which costs nothing in signature.

The remaining pairing between the two outside blocks is
perfect. Hence the signature after these restrictions is
exactly $sig Y'$. Indeed add vectors from the first block
to those of the middle block to cancel their pairings
against the last one. This keeps the middle form unchanged.
The outside blocks together are nonsingular with a totally
isotropic subspace of half their dimension, giving signature
zero.

The total signature cost before invoking induction is thus
at most
$
  (4+(k+2)^2+16(k-1)+17 binom(k,2))r <=32 k^2 r .
$
Apply induction on $W$ with error parameter $20r$. The
dimension statement on page three identifies the surviving
grades with the full central window in (2), counting
dimensions. This proves the theorem.

*Why the factors matter.* To remove the first degree we
used all of the following facts together.

+ The first factor preserves every other degree. Hence
  the dimensions in the quotient are known in each of
  the remaining grades.
+ Every later factor preserves the first degree. Thus it
  preserves $L$, and approximate self-adjointness controls
  its failure to preserve $L^(perp_H)$.
+ The rank errors incurred in passing to the quotient can
  be paid before the next step, independently of the number
  of grades or their dimensions.

#pagebreak()
= Transferring from a finite sample

Let $V$ be a real space with a nonsingular symmetric form
$K$. Let $M_i$ be commuting invertible endomorphisms
self-adjoint for $K$. Suppose $A,D,T_i$ have the degree and
pairing properties on page one. We now deduce (1) from errors
in a map $P:A -> V$. Assume
$
 dim ker P <=r, quad dim V-rk P <=r, \
 rk(M_i P-P T_i)<=r .                                      quad (4)
$
Assume also *either* of these bounds.
$
 rk(P^top K P-D)<=r, quad rk(K^(-1)-P D^(-1) P^top)<=r .  quad (5)
$
Then the conclusion is
$
 abs(sig(K M_1 dots M_k))
 <=sum_(a: forall i, 2 abs(a_i)<=d_i) dim A_a + (6 C_k+4k+9)r .  quad (6)
$
All ranks are on the full spaces in question. A bound per
grade or per summand of a multiplier needs to be combined
before using the theorem.

To prove (6), either hypothesis in (5) gives
$rk(P^top K P-D)<=2r$. For the second, multiply $P^top K P-D$
on the left by $P D^(-1)$, obtaining
$
      (P D^(-1) P^top-K^(-1))K P .
$
Use $dim ker P<=r$. Now $dim ker T_i<=2r$ by (4) and
invertibility of $M_i$. Commutators of the $T_i$ have rank
at most $5r$, by multiplying on the left by $P$ and using
(4) twice for each product. Also $D T_i$ is within rank
$3r$ of $P^top K M_i P$, a symmetric matrix. Thus (1)
holds with $6r$.

The product $D T_1 dots T_k$ is within rank $(k+2)r$ of
$P^top K M_1 dots M_k P$. After symmetrizing,
apply (2), paying $4(k+2)r$ for this comparison and $r$ for
restriction to the image of $P$. Pullback along a surjection
preserves signature. This proves (6).

#pagebreak()
= Agreement tests and binary grades

Take a finite set with an involution called conjugation.
For $V$ take the real space of complex-valued functions
respecting conjugation, and put
$
 K(f,g)=sum_z w(z) f(z) g(z)
$
for a nowhere zero $w in V$. Let $M_i$ multiply by nowhere
zero $p_i in V$. A real point is a fixed point of conjugation.
Accept a real point if every $p_i$ is positive there.
Suppose $w$ is positive at every accepted point. Then the
number accepted is
$
          2^(-k) sum_(epsilon in {0,1}^k)
                sig(K M_1^(epsilon_1) dots M_k^(epsilon_k)) .
$
Indeed each conjugate pair contributes zero signature,
and at each real point we average $sgn w$ times the chosen
product of signs. Under (4) and (5) the bound in (6)
therefore holds for the count. Omitted multipliers and
their models can be replaced by the identity with the
same width bounds.

Suppose the graded dimensions of $A$ come from disjoint
binary cubes. In each cube, $a_i$ is the number of chosen
bits in a block of $m_i$ bits minus $m_i/2$, with disjoint
blocks and $m_i>=m$. Extra bits can be left ungraded. For
each cube the fraction in the window is bounded by
$
                product_(i=1)^k frac(floor(d_i)+1,sqrt(m+1)) .
$
There are at most $floor(d_i)+1$ allowed counts. Each has
mass at most $1/sqrt(m_i+1)$ by the central binomial bound.
For $m_i=2h$ square the central mass
$product_(j=1)^h (2j-1)/(2j)$ and compare termwise with
$product_(j=1)^h (2j-1)/(2j+1)=1/(2h+1)$. For $2h+1$
bits multiply the even central mass by $(2h+1)/(2h+2)$.

For fixed $k$, this gives a product of $k$ square-root
savings up to the widths, plus an additive rank error.

#pagebreak()
= A mixed factor can lose every further saving

Let $n$ be odd and use the real functions on the sign cube
${-1,1}^n$. Partition the indices into $k>=2$ groups, with
$k$ fixed and sizes as equal as possible. Use the character
basis $chi_(S)(x)=product_(j in S) x_j$ and the grades on
page seven. For $I$ the full index set take
$
           D(f,g)=2^(-n) sum_x chi_(I)(x) f(x) g(x) .
$
Each basis vector pairs only with its complement. Multiply
by $sum_j x_j$ to define $T$. This is an invertible
self-adjoint operator for $D$. It is a sum of operators,
one per group, each preserving all other degrees and
shifting its own degree by at most one. Each entry of $T$
itself changes just one degree by one.

Nevertheless, with $h=(n-1)/2$ we have
$
 sig(D T)
   &= 2 sum_(l=0)^h (-1)^l binom(n,l) \
   &= 2(-1)^h binom(n-1,h) .
$
Reversing all signs gives the first equality and Pascal's
identity the second. The absolute signature is asymptotic
to $2^n sqrt(2/(pi n))$ by Stirling's formula. With unit
widths the product of the $k$ windows would give only
$O_(k)(2^n n^(-k/2))$.

Thus even one extra mixed multiplier of this kind can
invalidate the product estimate. Equivalently one cannot
replace the opposite pairing condition by a bounded
displacement from opposite grades, since $D T$ itself has
displacement one. This obstruction is on a cube. Like
#sharp it does not show that the physical Coulomb count
has the same growth. In particular a use of (6) with a
residue form must account for the sign of the Jacobian
when checking positivity on accepted points.
