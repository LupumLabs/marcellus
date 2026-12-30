#set document(title: "Rank losses in two bordered Coulomb calculations")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let oriented = link("maxwell-oriented-contacts.typ")[oriented count]
#let degree = link("maxwell-trace-obstruction.typ")[degree proof]
#let parity = link("maxwell-parity-moments.typ")[parity example]
#let rk = math.op("rank")
#let sig = math.op("sig")
#let sgn = math.op("sgn")
#let diag = math.op("diag")
#let ii = math.upright("i")
#let id = math.upright("I")

= Rank losses in two bordered calculations

The #oriented saves a factor of order $n$ for polynomial
tests of bounded size and degree. Testing with the force
derivative would remove orientation from the count. One
can realize that derivative by taking a Schur complement
with a separate block for each label. We show why the
resulting factor of $n$ in the rank error can be real.

Use $n>=4$ distinct sites $p_i in RR^3$ and nonzero real
strengths $q_i$. Assume no three sites collinear, no four
coplanar and no triangle right. Take a full simple complex
fiber $Z$ of the equations
$
    X_i=x-p_i, quad r_i^2=X_i dot X_i!=0, quad
                 sum_i q_i X_i/r_i^3=0 .
$
Write $z=(x,r)$. The dot product is bilinear. By the
#degree the sample size is
$
  D=2^(n-3) (n-1) (9(n-1)(n-2)+16).
$
Use all the triples of labels in the contact construction
of the #oriented. The number of scalar coordinates is
$
      R=54 dot 2^(n-3) binom(n,3), quad
      R-D=2^(n-3) (n-1)(9n-34).
$
Thus $R/D -> 1$ and $n(R-D)/R -> 1$.

*Results.* For two polynomial borders the direct contact
comparison incurs rank error at least $(2-o(1))D$, on
every such fiber. For a rescaling that removes the singular
diagonal blocks, we give a lower bound of
$(1/54-o(1))D$ for a specified class of contact models
of the couplings on an open family of actual examples.
All estimates concern the rank of the difference. They
give no lower bound on the physical count.

#pagebreak()
= Two polynomial borders

Use the spatial derivative along a sheet,
$
    J=sum_i J_i, quad
    J_i=q_i (id_3/r_i^3-3 X_i X_i^top/r_i^5).
$
It is nonsingular on $Z$. At real lifts it is symmetric
and traceless, so $sig J=-sgn det J$.

For each label take a matrix $C_i$ of size $b$ and a
coupling $A_i$ with three rows. Put
$
 C=diag(C_1,dots,C_n), quad A=(A_1,dots,A_n), quad
                    B=mat(0,A; A^top,-C).
$
Either of the following choices has $A_i C_i^(-1) A_i^top=J_i$.
$
 b=3, quad A_i=id_3, quad
 C_i=q_i^(-1)(r_i^3 id_3-frac(3,2) r_i X_i X_i^top), \
 b=4, quad A_i=(id_3,X_i), quad
 C_i=q_i^(-1) diag(r_i^3 id_3,-r_i^5/3).
$
For the first use the projection $frac(X_i X_i^top,r_i^2)$.
For the second the two blocks give the two terms directly.
In particular $C_i$ is invertible on every lift. On real
lifts $sig B=sig J-sig C$ by completing the square.

Let $K$ be the sample matrix with entry
$bold(1)_(z=overline(w)) det J(z)$ in row $z$, column $w$.
For a matrix test $P$ use blocks $P(z) K_(z w)$ as in the
#oriented. The full test for $B$ is Hermitian. Its
restriction to the auxiliary coordinates has rank $b n D$,
since after permuting the sample columns it has the
invertible blocks $-C_(i)(z) det J(z)$.

In the auxiliary block at $i$ we allow either the ordinary
spinor formula for $K$ or the raw scalar overlap at $i$.
The latter gives $2 r_i K$, so in that case divide the
polynomial multiplier by $2r_i$. Both choices still leave
polynomials.

#pagebreak()
= The diagonal rank deficit

For a triple $I$ let $c_I,R_I,nu_I$ be the circumcenter,
radius and a real unit normal. The two contacts are
$Y_±=c_I plus.minus ii R_I nu_I$. Recall pages seven to ten
of the #oriented. At each contact the numerator space
consists of $2^(n-3)$ copies of the ring
$
     cal(R)_I=CC[r_j:j in I]/(r_j^3:j in I) .
$
The denominator at this endpoint is $product_(j in I) r_j^3$.
Each exterior slot supplies either two spin coordinates or
the bits $1,r_j$. An active spin quotient is free of rank
one. Multiplication by an active $r_i^l$, $0<=l<=3$,
has rank fraction $(3-l)/3$.

For the direct model keep the auxiliary blocks separate.
At the left contact multiply by $C_i$ or $C_i/(2r_i)$
as on page two, reduced in the numerator space. Allow
arbitrary subsequent evaluation on the left and arbitrary
input to this multiplication from the right. Factors of
$-1$ are immaterial. We bound rank before taking a
Hermitian part. The same estimate holds for the usual
Hermitian contact formula when the local multiplication
acts on either endpoint with the same result.

For $i in I$ and $b=3$ the rank on that contact is at
most $4/3$ times its scalar dimension. Ignore unit scalars
in the raw choice. Write $r=r_i$, $X=X_i$ and choose a
basis $e,f,g$ with $X^top e=1$, $X^top f=X^top g=0$.
This is possible since some entry of $X$ is a unit.
The three images are $r^2 e-3 X/2$, $r^2 f$, $r^2 g$.
Their respective spans cost at most $1,1/3,1/3$.
But $r^2 X$ spans a space of relative dimension $1/3$
in both the first span and the sum of the last two.
Indeed $r^4=0$ and $X-r^2 e$ belongs to the span of
$f,g$. This gives the bound. The ordinary choice only
multiplies further by $2r_i$.

For $b=4$ the raw choice has just three entries
proportional to $r_i^2$ left, giving rank at most one
scalar dimension. Again the ordinary choice cannot increase it.

#pagebreak()
= Summing over all the labels

Every triple has three active labels. Thus in units of
the full scalar dimension $R$ the auxiliary principal
matrix loses at least $3(3-4/3)=5$ when $b=3$ and
$3(4-1)=9$ when $b=4$. Write these constants as $l_b$.
The rank of the difference from the actual bordered matrix
is at least
$
            b n D-(b n R-l_b R)=l_b R-b n(R-D) .
$
This uses only the auxiliary restriction. Even arbitrary
changes to the central rows and columns cannot improve
the comparison. In units of $D$ the two lower bounds
tend to two and five.

In the direct determinant model the polynomial factors
used here can indeed be moved between endpoints inside
each triple term. Before conjugating the second endpoint
the coefficient contains
$
     product_(j in I) (r_j^2+r_j s_j+s_j^2)
$
where $s_j$ denotes the second radius. Multiplication
by any $r_j-s_j$ kills this product in the two truncated
rings. For equal contacts the spatial coordinates are the
same polynomials of their respective active radii, by
the two local ring formulas in the #oriented. Hence a
difference of spatial coordinates also kills the term.
For an exterior label, multiplying its overlap by $r_i-s_i$
gives $Q_i (x)-Q_i (y)$ in the raw case and the matrix
element of $L(X_i)-L(Y_i)$ in the spin case. Both vanish
against the retained coefficient for the same reason.
Terms between unequal contacts vanish by that argument
on page ten of the #oriented. With adjoint representatives
the Hermitian part therefore still factors through the
same left multiplication. We do not claim that taking
a Hermitian part of an arbitrary matrix preserves rank.

*Changing the normalization.* In the four-dimensional
block use congruence by
$diag(r_i^(-1) id_3,r_i^(-2))$. The new entries are
$
   C'_i=q_i^(-1) r_i diag(id_3,-1/3), quad
   A'_i=(r_i^(-1) id_3, r_i^(-2) X_i).
$
Now the raw choice removes the whole radial factor from
the diagonal. We next examine the singular couplings.

#pagebreak()
= The class of coupling models

We need only one spatial coordinate and its matching
first-block entry at each label in $A'_i$. This gives
the vertical stack of $M_i K$, where $M_i$ is diagonal
on $Z$ with entry $1/r_i$. Use the all-spin formula at
the central endpoint and the raw slot $i$ with the other
slots spin at auxiliary endpoint $i$.

Use the standard contact columns on the central side,
with evaluation matrix $P$ of size $D$ by $R$, and those
on side $i$ with matrix $P_i$. We fix representatives
on page six. Use the central formula
$
                  K=P H P^*+E, quad rk E=O(D/n)              quad (1)
$
from the #oriented, with $H$ the unsymmetrized principal
coefficient. At the right endpoint choose adjoints of
the left representatives at conjugate contacts.

The dual of the right numerator space contains the
functionals taking the *constant* active coefficient at
a specified contact, with arbitrary exterior functional.
On the left let the *socle* at that contact mean the
subspace of multiples of $product_(j in I) r_j^2$, with
all exterior coordinates allowed. It is the subspace
annihilated by each active radius. The product on page
four implies that $H$ sends those right functionals to
the matching left socle. In fact taking the constant
coefficient in all $s_j$ leaves precisely the squared
radii as factors. Contacts here are matched before
conjugating the right representatives.

Consider any simultaneous models
$
                       P_i H_i P^* quad (1<=i<=n).            quad (2)
$
For the contacts selected below require that $H_i$ send
the same right functionals into the sum of the selected
left socles on side $i$. This includes local couplings
given by any maps of modules over the active ring after
$H$, since these preserve the socle. Coefficients may
depend on the strengths without any bound.

#pagebreak()
= Representatives and the weak sample

Label the sites $1,...,n$. Set $q_n=1$ and
$q_i=epsilon^6$ for $i<n$, with $epsilon>0$ small. Choose
one contact, say $Y_+$, for every triple $I$ of weak
labels $i<n$. Restrict rows for now to the branches
tending to these selected contacts. By the #degree and
the calculation in the #parity, for each fixed contact,
$
  r_j/epsilon^2 -> v_j !=0 quad (j in I), quad
  r_j -> s_j !=0 quad (j in.not I).
$
All exterior signs occur. For each choice thereof,
each $v_j$ independently ranges over three cube roots
of a fixed nonzero number.

Use the Pauli matrices of the #oriented and
$L(X)=sum_j X_j tau_j$. For a spin slot take as left
eigenrow on these branches
$
              ell_(j)(z)=a_j^top (r_j id_2+L(X_j)).
$
Generic fixed columns $a_j$ make every limiting row
nonzero. Indeed each displayed matrix has rank one at
the limit, including at a nonzero null vector. These
rows have eigenvalue $r_j$ for $L(X_j)$. The two
limiting rows at an exterior label are independent by
their distinct eigenvalues. Choose normalized right
eigenvectors at the simple lifts and use the conjugate
adjoint convention on the omitted conjugate branches.
Other lifts can use any compatible choices.

For the socle representatives use the denominator
$product_(j in I) r_j$ after cancellation. In the
numerator put an affine spatial selector equal to one
at the chosen contact and zero at its mate. At each
active spin slot take a fixed column pairing nontrivially
with the limiting eigenrow. These choices generate the
socle over the exterior coordinates, since the selector
and active spin entries act there through their values
at the contact. Complete to any bounded-degree standard
representatives as in the #oriented, using the adjoint
convention on the right.

#pagebreak()
= A common loss for reciprocal multipliers

Let $U$ be the direct sum of the selected socles for
the central columns, $U_i$ its analogue on side $i$.
Their common dimension is
$
                   S=2^(n-3) binom(n-1,3) .
$
We claim that for all sufficiently small $epsilon>0$,
$
   u in P U, quad M_i u in P_i U_i " for every " i
                        quad ==> quad u=0 .                  quad (3)
$
Restrict to the selected rows. Multiply each socle column
by $epsilon^6$. At every other triple its limit is zero,
since at least one pole is missing. On its own triple
the limit is a function of the exterior signs times
$
                       product_(j in I) v_j^(-1).
$
The exterior functions are a basis on all exterior signs,
by tensoring the independent spin rows or the two raw
values $1,s_j$. All the active spin factors have nonzero
limits independent of the cube choices. Thus each limiting
socle matrix on the selected rows is injective.

In (3) replace each $M_i$ by $epsilon^2 M_i$, which has
finite limits on these rows. At a triple containing $i$
it multiplies the limiting socle value by $1/v_i$.
For fixed exterior signs this new function of the cube
choices is independent of the original one. Consequently
a limiting central vector satisfying all the inclusions
must vanish at each triple, by using any one of its
active labels.

Formally, take the linear system equating the stacked
central images to the corresponding auxiliary images,
with separate unknown socle coefficients on all sides.
The scaled limiting matrix has zero kernel by the last
paragraph and the injectivity for the auxiliary matrices.
It retains full column rank for small positive $epsilon$,
proving (3). The same proof works for $1/r_i^2$ with
$epsilon^4$ in place of $epsilon^2$.

#pagebreak()
= Returning to the matrix difference

Let $W$ be the $S$-dimensional space of selected right
functionals on page five. In sample coordinates take
$
       T={v in CC^D : P^* v in W, E v=0} .
$
Since $P^*$ has target dimension $R$, we have
$
                  dim T>= S-(R-D)-rk E .
$
For $v in T$, the vector $u=K v=P H P^* v$ belongs
to $P U$ by (1) and the socle property. If the stacked
difference between $M_i K$ and (2) kills $v$, then
$M_i u in P_i U_i$ for every $i$. Equation (3) forces
$u=0$. Invertibility of $K$ gives $v=0$.

Thus even the restricted stack has error rank at least
$
                S-(R-D)-rk E=(1/54-o(1)) D .
$
Here $n$ tends to infinity and the weak strengths can
be taken sufficiently small for each $n$. The rank test
on page seven is open for the finitely many selected
simple branches. Hence for each $n$ one can also use a
nonempty real open neighborhood of the example within
full fibers, retaining the specified gauges and
representatives. For a full bordered comparison the
rank of the difference cannot be smaller than for this
stack of submatrices.

*Scope.* Both obstructions allow additional corrections
of total rank $o(D)$ without changing the asymptotic lower
bounds. The second uses the stated choice of contact
representatives and the socle condition in (2). It does
not cover arbitrary gauges, maps that change active
orders outside that condition, or new spaces beyond the
given contact coordinates. Neither obstruction rules out
cancellation in signature without a small rank difference.
The examples on pages six to eight need not maximize the
number of equilibria.
