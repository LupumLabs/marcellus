#set document(title: "A linear saving for oriented Coulomb counts")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.87em)
#show heading: set text(fill: rgb("#18494a"))
#let degree = link("maxwell-trace-obstruction.typ")[complex degree theorem]
#let spin = link("maxwell-forests.typ")[spinor interpolation]
#let sample = link("../proofs/Max/Hypotheses/PolyMax/Challenge/Sheets.lean")[a maximizing family]
#let ref = link("maxwell-reference-signs.typ")[reference sign proof]
#let idx = link("maxwell-index.typ")[global index identity]
#let sgn = math.op("sgn")
#let sig = math.op("sig")
#let rk = math.op("rank")
#let ii = math.upright("i")
#let id = math.upright("I")

= A linear saving for oriented counts

Fix $n>=3$ distinct sites $p_i in RR^3$ and nonzero real
strengths $q_i$. Use the complex lifts $z=(x,r)$ solving
$
 Q_i (x)=(x-p_i) dot (x-p_i)=r_i^2 != 0, quad
             sum_i q_i frac(x-p_i,r_i^3)=0 .                    quad (1)
$
The dot product is bilinear. Assume that no three sites
are collinear, no four coplanar and no triangle right.
Use a full fiber $Z$ of (1). Thus every lift is simple and
by the #degree their number is
$
           D=2^(n-3)(n-1)(9(n-1)(n-2)+16) .
$
Such data exist even in #sample for the unrestricted
maximum. A lift with real $x$ has real $r$.
Write $sigma_i=sgn r_i$ on these lifts. Its orientation
is $epsilon(z)=sgn det J_z$, where
$
     J_z=sum_i q_i (frac(id_3,r_i^3) -
                       3 frac((x-p_i)(x-p_i)^top,r_i^5))
$
is the derivative along its sheet.

*Theorem.* For every subset $U$ of the labels and every
real polynomial $P(x,r)$ of total degree at most $d$,
$
    abs(sum_(z in Z " real") epsilon(z)
            (product_(i in U) sigma_i) sgn P(z))
     <= C 2^n (d+1)(n+d+1)^2 .                                quad (2)
$
We take $sgn 0=0$. The constant is absolute. The result
holds with either choice of sign at ties as well.

This paper proof concerns a signed sum. The factor
$epsilon$ is essential to the argument.

#pagebreak()
= Selecting signs and testing regions

For bounded $d$ this saves a full factor of order $n$
over the degree. The same bound holds after inserting
the indicator of any prescribed signs, even of a coset
of a subgroup of the sign cube. Indeed the indicator of
a compatible list of parity requirements is a product of
factors
$
      (1 plus.minus product_(i in S) sigma_i)/2 .
$
After expansion the sum of absolute coefficients is at
most one. In particular we can keep only the physical
lift, where all radii are positive.

We may simultaneously restrict the sum to a region given
by a conjunction of polynomial sign conditions. Add their
degrees to $d$. For a strict or weak inequality use
$(1+sgn P)/2$ after a tiny shift on the finite list.
For equality use half the difference of two shifted signs
of the same polynomial, taking one term at a time in the
expansion. This again costs at most one in absolute
coefficient sum. These restrictions apply also to
sign-dependent polynomial tests.

The #idx gives far more for the whole physical sheet
with no cut. Here, for example, a single estimate applies
to a prescribed sign class inside a region defined
by simultaneous polynomial inequalities on position and radii,
with total degree charged to that class of inequalities.

We will prove a matrix version too. For a Hermitian
polynomial matrix $P$ of size $b$, meaning that its
coefficient matrices are Hermitian, replace $sgn P$
in (2) by $sig P$. Multiply the right side by $b$.
Signature is positive index minus negative index.

The proof combines scalar and spinor coordinates in a
single determinant. The scalar labels in $U$ provide the
requested signs. At every other label we use the two
spin coordinates of #spin instead.

#pagebreak()
= Two choices at each label

Write $w=(y,s)$ for a second lift, $X_i=x-p_i$ and
$Y_i=y-p_i$. At label $i$ we use a scalar overlap $o_i$
and three scalar entries $c_(i k)$, collected into $c_i$.
For $i in U$ put
$
                o_i=r_i+s_i, quad c_i=X_i+Y_i .
$
For $i in.not U$ write $L(u)=sum_(k=1)^3 u_k tau_k$,
using the Pauli matrices
$
 tau_1=mat(0,1;1,0), quad tau_2=mat(0,-ii;ii,0),
       quad tau_3=mat(1,0;0,-1) .
$
Since $L(u)^2=(u dot u) id_2$, the matrix
$
        (id_2+L(X_i)/r_i)/2=v_i (z) ell_i (z)
$
is a rank-one projector. Choose a column and row in
this factorization with $ell_i (z)v_i (z)=1$. Choose
$ell_i (overline(z))=v_i (z)^*$ and
$v_i (overline(z))=ell_i (z)^*$, possible since conjugate
lifts give adjoint projectors. At real lifts take unit
columns. Put
$
     o_i=ell_i (z)v_i (w), quad
     c_(i k)=ell_i (z) tau_k v_i (w) .
$
For both types we have
$
          c_i dot (x-y)=(r_i-s_i)o_i.                          quad (3)
$
For spinors use the eigenvalue equations on the left and
right. On the diagonal $z=w$ the ratio $c_i/o_i$ equals
$X_i/r_i$ in either case, using the trace of the projector
times $tau_k$ for the second type.

#pagebreak()
= A diagonal kernel

Write
$
  a(w)=sum_i q_i/s_i^3, quad
  N_i=r_i^2+r_i s_i+s_i^2, quad
  omega_i=frac(N_i,r_i^3 s_i^3) .
$
Use the kernel
$
    B(z,w)=(product_i o_i) det(
       a(w) id_3 - sum_i q_i omega_i X_i (c_i/o_i)^top ).      quad (4)
$
Expand before evaluation. Multilinearity in the columns
and the repeated vector $X_i$ show that at most three
labels are selected, each at most once. Cancel their
overlaps, so even zero overlaps are allowed.

We claim
$
  B(z,w)=bold(1)_(z=w) det J_z product_(i in U) 2r_i .         quad (5)
$
The diagonal follows from page three. For $x!=y$ and
nonzero overlaps, the matrix in (4) kills $x-y$ by (3)
and the force equations, since
$omega_i (r_i-s_i)=s_i^(-3)-r_i^(-3)$. If some overlaps
vanish, choose $e$ with $e dot (x-y)=1$ and replace
$o_i,c_i$ by $o_i+t,c_i+t(r_i-s_i)e$. This preserves
(3). Let $t$ tend to zero in the expansion.

Finally suppose $x=y$ but the signs differ on a nonempty
set $S$. All its overlaps vanish. For spinors this uses
the distinct eigenvalues on the left and right.
Subtracting the forces gives
$
           sum_(i in S) q_i (r_i^(-3)-s_i^(-3)) X_i=0 .
$
Any surviving term of (4) must select all these labels.
Its determinant vanishes by this dependence.

#pagebreak()
= Rank and the two contacts

Consider the block matrix on $Z$ with entries
$
                       A_(z w)= P(z) B(z,overline(w)).
$
By (5) it is Hermitian. Assume first that $P$ is
invertible at every lift. This gives rank $b D$.
Each nonreal pair contributes signature zero and the
real diagonal gives the signed sum in (2) in its matrix
version. We will compare $A$ with a matrix of the form
$
      V mat(0,H; H^*,0) V^*,                                  quad (6)
$
where the two groups of columns of $V$ each have size
$
    b dot 27 dot 2^(n-3) binom(n,3) .
$
The difference in rank we allow, meaning the rank of
the difference of the matrices, is
$
              O(b 2^n (d+1)(n+d+1)^2).                        quad (7)
$
The matrix between $V$ and $V^*$ in (6) has equally
many positive and negative eigenvalues, by negating
the second block of coordinates. Its dimension differs
from $b D$ by $O(b 2^n n^2)$. Neither index of (6)
can exceed half the displayed total dimension. Since
either index changes by at most the rank of a perturbation
and $A$ has full rank, this proves (2).

For a singular $P$ replace it by $P plus.minus delta id_b$
for sufficiently small positive $delta$ away from
the finitely many singular parameters of this pencil on
the complex sample. Average the two answers to count zero eigenvalues
with sign zero. A one-sided shift gives either convention
at zero.

We now construct (6). Its two groups come from the two
nonreal points where a triple of squared distances
vanishes. No choice at another triple affects that split.

#pagebreak()
= The spaces with fewer poles

Before conjugating the second endpoint, use on the
left the tensor product of the spin rows $ell_i (z)$,
on the right the columns $v_i (w)$. The other labels
supply scalar factors. At one endpoint allow up to
two distinct poles $r_i^(-a_i)$ with $1<=a_i<=3$.
Allow also a polynomial in $x$ of degree $l=O(d+1)$
and one factor $1$ or $r_i$ for each scalar label
outside the poles. Use the corresponding convention
at the right endpoint.

We count the dimension of one such space, summed over
all choices of pole sets. The spin coordinates and
the scalar choices together cost at most $2^n$. Apart
from this the bound is
$
       O((l+1)^3+n(l+1)^2+n^2 (l+1)) .                         quad (8)
$
For no poles this counts spatial monomials. With one
pole reduce the numerator modulo $Q_i^2$. At two poles
reduce modulo $(Q_i^2,Q_j^2)$. In each reduction a
multiple of one of these squares loses a pole and
passes to the earlier count.

For one label, divide in one spatial coordinate by a monic
quartic. The remainder has degree at most three there.
For two labels put the origin at $p_i$ and the first
axis along $p_j-p_i$. Then $x_1$ is affine in $Q_i-Q_j$
and $x_3^2=Q_i-x_1^2-x_2^2$. Reduce to powers zero and
one of $Q_i,Q_j,x_3$ and $O(l+1)$ powers of $x_2$.
These substitutions at most multiply the degrees by an
absolute constant. At a dropped pole move any positive
power of $r_i$ into the spatial polynomial except for
one scalar bit or one spin matrix, as detailed next.

#pagebreak()
= Three poles at a time

When a spin row is evaluated we can replace multiplication
by $r_i$ with placing $L(X_i)$ immediately to its right,
and use the analogous convention for a column. At a scalar
label replace $r_i^2$ by $Q_i$. Thus even if all the scalar
bits already occur, a multiplier monomial of degree $d$
adds at most $2d$ spatial degrees. Each consumed bit is
charged to a factor of the multiplier.

In (4), terms selecting fewer than three labels have their
left sides in (8), with the stated degree allowance.
The factor $a(w)$ uses only the other endpoint. Hence the
rank cost of these terms, including $P$, is within (7).
This is a single space for all terms and all columns.

For each remaining term fix its triple $I$. The factor
$a(w)$ is absent. At each endpoint use the common
denominator $product_(i in I) r_i^3$ or its analogue in
$s$. Keep the positive powers of the three active radii
in the numerator for now. Its degree in $x$ and these
three radii is $O(d+1)$ after reducing the exterior bits.
At the other endpoint it is bounded by an absolute constant.

For this triple reduce at the first endpoint in the ring
$
   cal(A)_I=CC[x,r_i:i in I]/
        (r_i^2-Q_i (x), r_i^3:i in I) .                       quad (9)
$
Use a separate copy at the second. For each active spin
slot at the first endpoint, further quotient its input
column by the image of $L(X_i)-r_i id_2$. At the second
endpoint quotient rows by right multiplication by the
corresponding matrix. Call these the two numerator spaces.
The matrix relations do not change evaluated entries.
Multiples of $r_i^3$ at either end pass to (8) at that end.

#pagebreak()
= The two local rings

Let $c$ be the triple's circumcenter, $R>0$ its radius
and $nu$ a chosen real unit normal. As in #spin, subtract
the first squared distance from the other two. Before
even truncating, this gives
$
   x=c+u+h nu, quad
   h^2=r_i^2-(c-p_i+u) dot (c-p_i+u),
$
where $u$ lies in the triangle plane and is linear in
the differences of the squared radii, and $i$ is the
first label. This identifies the untruncated ring with
the three radii and $h$ subject just to this last monic
quadratic. The identification works in both directions
by substitution.

Modulo the cubes of the radii the right side has constant
term $-R^2$. There are two roots separated by a unit,
by the finite Taylor expansion in the nilpotent terms.
Thus (9) is a product of two rings, each of dimension
$27$ over $CC$. They are based at
$
             Y_±=c plus.minus ii R nu .
$
In either ring the spin quotient at each active label
has rank one. Indeed the determinant of $L(X_i)-r_i id_2$
vanishes, and some entry is a unit since $Y_± != p_i$
and $L$ is injective. A pivot gives the assertion,
and similarly for rows.

For each choice of contact there are consequently
$27 dot 2^(n-3)$ numerator coordinates per endpoint.
Every exterior scalar label contributes two choices of
power, every exterior spin label two vector entries.
The quotient may be represented by polynomials of bounded
degree. For clarity we give the error estimate for using
these representatives and then identify the surviving
matrix blocks.

#pagebreak()
= Keeping the error linear in the degree

The normal form before truncating uses only powers zero
and one of $h$, with arbitrary polynomials in the three
radii. Give $h$ weight two and the radii weight one.
Eliminating $x$ and reducing $h^2$ costs at most a
constant times the original degree in this weight.
Separate the monomials divisible by any $r_i^3$.
After cancellation of that denominator they are terms
with at most two poles and numerator degree $O(d+1)$.

In the finite quotient, choose representatives for the
contact coordinates. A difference in the images of
the spin matrices is a sum of their products with inputs
in the finite quotient. Lift every input using the same
normal form of degrees below three in the radii and
below two in $h$. Subtract these matrix products upstairs.
Their evaluation is zero. Reducing again now leaves only
multiples of the cubic factors, still within the same
degree allowance. All positive powers left over after
dropping a pole reduce as on page seven.

These steps apply to each side separately. Before
symmetrizing, the total error is a sum of two matrices,
one with columns in the common lower space on the first
side, the other with rows in its analogue on the second.
In particular we do not pay the dimension (8) afresh
for every original triple or every entry of $P$.
Vector-valued evaluations cost just a factor of $b$.

Use conjugate representatives at conjugate contacts on
opposite endpoints, interchanging columns and rows by
adjoint. This is possible by the Hermitian Pauli matrices
and the real spatial coordinates. Then evaluating the left
representatives gives the columns of $V$ in (6), grouped
by contact sign and repeated for the $b$ components.
After replacing $w$ by $overline(w)$, the right
representatives give the adjoint rows in the opposite
contact group.

#pagebreak()
= Why opposite contacts do not interact

Work before conjugating $w$. A fixed triple contribution
in (4) contains the two determinants with columns $X_i$
and rows $c_i^top$ for $i in I$, and the three factors
$N_i$ in the numerator. Its two endpoints use the same
triple. The left multiplier $P$ and the exterior factors
will not affect the following vanishing.

Contract the matrix with rows $N_i c_i^top$ against
$x-y$. By (3) its $i$-th entry becomes
$
     N_i (r_i-s_i)o_i=(r_i^3-s_i^3)o_i=0
$
in the two numerator spaces. For a spin slot this is
an identity of classes of matrices. In fact $c_(i k)$
is represented by $tau_k$ and the overlap by $id_2$.
Left multiplication by $L(X_i)$ is $r_i$ and right
multiplication by $L(Y_i)$ is $s_i$ in the quotients.
The rows use distinct slots. The alternating product
defining their determinant uses each slot just once.

If the endpoints use opposite contacts, a coordinate
of $x-y$ is a unit, since its value at the two centers
is a component of $plus.minus 2 ii R nu$ that we may
choose nonzero. One column is a linear combination of
the others. Alternation gives zero, also for the tensor
of slot classes, by expanding the repeated columns.
This holds to all the orders retained in (9).

Only equal contacts can therefore interact before
conjugation. After conjugation they occupy opposite
blocks. Taking the Hermitian part gives (6), at most
doubling the error rank. Pages five and six now prove
the theorem.

#pagebreak()
= Testing a partial derivative matrix

For a subset $S$ of $m$ labels let $J_(S,z)$ denote the
sum restricted to those labels in the formula for $J_z$.
On real lifts each is symmetric and trace free. Thus
$
            sig J_(S,z) = -sgn det J_(S,z)
$
including at singular matrices. In the nonsingular case
one sign occurs twice and the other once. In the singular
case the nonzero eigenvalues, if any, cancel.

Multiply $J_(S,z)$ by $product_(i in S) r_i^6$, strictly
positive on all real lifts. Its entries are now polynomials
of degree at most $6m$ for $m>=1$. Consequently, on any
fixed sign class, the number of lifts at which $J_(S,z)$
predicts the full orientation correctly differs from the
number at which it gives the opposite sign by at most
$
                         C 2^n (m+1)n^2 .                     quad (10)
$
Singular predictions count on neither side. One may
also insert the product of signs on any other subset.
At $m=0$ the matrix is zero and the assertion is immediate.

More generally, a matrix classifier of size $b$ and degree
$d<=n$ whose signature agrees on average with the
orientation to correlation $eta>0$ gives a count at most
$C b 2^n (d+1) n^2/eta$. Here correlation means the average
of $epsilon(z) sig P(z)$ on the class in question, up to
overall sign. This applies at a full regular maximum.

Using the full derivative in (10) costs $m=n$, losing
the saving. To improve on the #ref this way one needs,
for example, $b(d+1)/eta=o(sqrt(n))$ at some maximizing
array for each size. The proof supplies no such uniform
correlation. No change in the unrestricted exponential
base follows from the oriented estimate.

#pagebreak()
= A limit for orientation tests on a line

For every $n>=2$ there is a collinear array with exactly
$n-1$ physical equilibria, all simple, for which *every*
Hermitian polynomial matrix $P(x,r)$ of size $b$ and
degree at most $d$ satisfies
$
  abs(sum_(z " physical") epsilon(z) sig P(z)) <= b(d+1).
$
The coefficients may depend on the array. Thus a uniform
correlation on all such arrays would require
$b(d+1)/eta>=n-1$. This example lies outside the full
general position hypotheses on page one. It gives no
such obstruction at a regular maximum.

Take distinct axial sites $a_i>1$. Prescribe $n-1$ distinct
zeros in $(0,1)$ for the axial field
$F(t)=-sum_i q_i f_(i)(t)$ with $f_(i)(t)=(a_i-t)^(-2)$.
The homogeneous linear conditions have a nonzero solution.
Every sublist of $s$ functions has nonvanishing Wronskian
on this interval.
Indeed its row of order $l$ has entries
$(l+1)! (a_i-t)^(-l-2)$, giving a scaled Vandermonde.
Thus any nontrivial combination of $s$ functions has at
most $s-1$ zeros with multiplicity. To see this, divide
by the first function and differentiate. Each initial
Wronskian of length $j$ of the resulting shorter list is
the old one of length $j+1$ divided by the first function
to power $j+1$, by the product rule. Apply induction and
Rolle's theorem, the constant case being immediate.

Hence every $q_i$ is nonzero and the zeros are simple.
The #link("maxwell-meridian-pencil.typ")[meridian formula]
at order one says the total axial order plus twice the
off-axis meridian order is at most $n-1$. This exhausts
the physical equilibria. Their orientations alternate
since the derivative has diagonal entries
$F',-F'/2,-F'/2$ in axial coordinates.

Here $r_i=a_i-t$, so $P$ restricts to a polynomial matrix
of degree at most $d$. Shift by $plus.minus delta id_b$
for sufficiently small $delta>0$ so both are nonsingular
at the sample. Each signature sequence has total variation
at most $2b d$. A jump costs at most twice the nullity,
which is bounded by the vanishing order of the determinant. Indeed use
a constant basis of kernel vectors completed to a basis,
and factor one linear zero from each corresponding column.
Average the two shifts to recover the original signatures.
Twice the absolute alternating sum is bounded by the two
absolute endpoint values plus total variation, as claimed.
