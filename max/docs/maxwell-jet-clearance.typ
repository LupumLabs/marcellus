#set document(title: "Transverse estimates after adding small Coulomb terms")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let inv = link("maxwell-jet-invariant.typ")[harmonic jet test]
#let pro = link("maxwell-jet-product.typ")[product estimate]
#let tiers = link("maxwell-tiers.typ")[changing active charges]
#let pol = math.op("poly")

= Adding small charges near their poles

Suppose a sum of Coulomb fields has a quantitative
transverse jet at a complex center. We add a collection
of charges of very small strength. Even one of them
can change every Taylor coefficient substantially if
its squared distance is close enough to zero.

Here is a test that survives the addition. It uses
the #inv on the original field and allows up to three
of the added charges to have arbitrarily small nonzero
squared distance. It also deals with one or two further
contacts in the sense of #tiers.

For one new charge with field $q d/r^3$, $r^2=G$,
write $F$ for the old field. On the new zero set
$
           G^3 F_l^2-q^2 d_l^2=0, quad d times F=0 .
$
At $q=0$ the first equations alone introduce the
whole cone $G=0$. The cross product keeps only a
contact with that cone. The #inv tests this extra
system even at its vertex.

With several charges, first take the product over
their radical signs. Then project out each charge
in turn *before* taking the product over the others.
The extra systems at zero strength now include
pairwise intersections of cones. We give a bounded
power identity to handle the resulting multiplicities.
The smallness required of the strengths is independent
of the smallest new distance. The cost of recovering
a minor for the actual field will depend on that distance.

#pagebreak()
= Data at the center

Use ordinary complex spatial coordinates $x$, bilinear
dot and cross products and Hermitian norms. Write
$
     d_i=x-p_i, quad G_i=d_i dot d_i
$
for distinct real sites of norm at most one. Assume
$norm(p_i-p_j)>=e^(-h)$ for different sites and
$norm(x)<=e^h$ at the center, with $h>=1$.
Take an integer $k>=0$. Use $pol(k)$ for changing
bounds by absolute polynomials with positive coefficients.

We specify orders on page three. For a holomorphic
field $F$ let $I(F)$ be the polynomial vector for
order $k$ of the #inv, with the least permitted
truncation order there. Suppose
$
     norm(I(F))>=e^(-h), quad
            abs([w^alpha]F(x+w))<=e^h                       quad (1)
$
through the final order, componentwise for the
upper bound. No reality or harmonicity is needed.

Add a holomorphic field $B$ and a list $E$ of at
most three terms,
$
                 f=F+B+sum_(i in E) q_i d_i/r_i^3 ,
$
with any local choices $r_i^2=G_i!=0$. For a number
$H>=h$ and a large enough absolute polynomial $P$,
assume
$
  abs(G_i) >= e^(-H) quad (i in E), \
  abs(q_i), quad abs([w^alpha]B(x+w)) <=e^(-P(k) h) .          quad (2)
$
Here too take coefficients through the final order.
In an application $B$ contains all the other added
terms, where ordinary perturbation is adequate.
The ratio $H/h$ need have no upper bound.

#pagebreak()
= Transverse estimates

At order $Q$ write $N_Q=binom(Q+2,2)$. On an
orthonormal real two-frame $V$ take the matrix for
a list $u$ with columns the coefficients through
order $Q$ in two variables $y$ of
$
                  y^beta u_l (x+V y), quad abs(beta)<=Q .
$

*Proposition.* There are integers $K=pol(k)$,
$Q=10^6 (K+2)^2$, with this $Q$ the final order in
(1) and (2), such that each list
$
              f, quad (G_o,d_o times f), quad (G_o,G_s)     quad (3)
$
admits a frame and minor of size $N_Q-K$ of modulus
at least
$
                          exp(-pol(k) H).                     quad (4)
$
Here $o,s$ are distinct extra sites outside $E$
with the same separation assumption. There is no
smallness requirement on $G_o,G_s$.

One can also make the lists in ordinary coordinates
and then change variables by a local biholomorphism
fixing the origins in displacement coordinates. We
allow Taylor coefficients of this map and its inverse
through degree $Q$ of size at most $e^H$. In that
case the frame for (4) is taken in the new variables.

We will first work in the old coordinates at cost
$pol(k) h$, on *polynomial* equations before going
back to the radicals. The change of coordinates will
only be used after absorbing the errors in those
polynomials. This order matters in (2).

#pagebreak()
= The individual systems

Write $K_0,Q_0$ for the orders of the #inv, so
$K_0=binom(2k+8,2)$ and $Q_0=K_0 (K_0+6)$.
Take the lists
$
      A=F, quad A_i=(G_i,d_i times F), quad
                        A_(i j)=(G_i,G_j),                  quad (5)
$
with indices among $E$ and the extra sites. Each
has a minor of size $N_(Q_0)-K_0$ with modulus
at least $exp(-pol(k) h)$ in some real frame.
For $A$ and for $A_i$ with sufficiently small
$abs(G_i)<=exp(-pol(k) h)$ this follows from (1)
and the certificates on page three of the #inv.
For a larger $abs(G_i)$ use its constant term.
The shifted columns for this entry alone give a
triangular matrix with that term on its diagonal.

For $A_(i j)$ one may likewise assume both values
are smaller than $e^(-C h)$ for a sufficiently large
absolute $C$. Their gradients are $2d_i,2d_j$, and
$
           2d_i dot d_j=G_i+G_j-norm(p_i-p_j)^2 .
$
The bilinear Gram determinant thus has modulus at
least $e^(-C' h)$. By the sum of squared minors
some pair of coordinate axes works for the two
linear terms with inverse bound $e^(O(h))$.

For clarity, on the chosen plane subtract the
constant terms of the two quadratics and change
the two rows by this linear inverse. The new
functions start with the coordinate variables.
For each nonconstant monomial choose a shift of
one of these two functions with that initial
monomial. This gives a unit triangular matrix on
the nonconstant rows.

#pagebreak()
= Orders and inverse bounds

At order $Q_0$ that triangular matrix has inverse
cost $exp(pol(k) h)$ by its size and entry bounds.
Returning the constant terms preserves a right
inverse with this bound if they have modulus below
$exp(-P_(0)(k) h)$ with $P_0$ sufficiently large.
Otherwise use the constant term argument instead.
Expanding the determinant of the identity on
the desired rows gives the asserted minor. This
proves all the claims for (5).

Apply the #pro, first without a change of variables,
to at most seven lists from (5). Use the family
of functions
$
                     (product_i a_i)^16                     quad (6)
$
where $a_i$ is any one entry from the $i$th list.
Use an intermediate order $Q_1=10^6(K_1+2)^2$,
$K_1=pol(k)$ as supplied there. The result gives
a minor of size $N_(Q_1)-K_1$ with modulus at least
$exp(-pol(k) h)$. Take common orders for the
finitely many list sizes, repeating a list if
necessary. In the latter case the added factors
can be absorbed in the multipliers below.

We will obtain the same intermediate estimate
for each list in (3), with the larger $H$ in
the cost. Apply the #pro a second time to that
single list, with exponent one and the prescribed
coordinate change or the identity. Its output
orders are $K,Q$ in (4). They are determined by
$k$ alone. Indeed through any of these orders the
jets of (3) in the original coordinates are
bounded by $exp(pol(k)H)$, by (1), (2) and binomial
expansion at nonzero $G_i$. This also explains
why only the finite jets of a change of variables
are required.

#pagebreak()
= Clearing a short list of radicals

For a sublist $J subset.eq E$ set
$
   m_J=2^abs(J), quad
   a_J=cases(3m_J/2 & "if" J!=emptyset, 0 & "otherwise").
$
For a scalar expression $U$ and entries $V_i$
define the polynomial
$
  cal(N)_J (U,V)=
  (product_(i in J) G_i^(a_J))
  product_(epsilon in {1,-1}^J)
    (U+sum_(i in J) epsilon_i q_i V_i/r_i^3) .              quad (7)
$
The empty list gives $U$. For nonempty $J$ the
clearing factor equals $product_(i in J) r_i^(3m_J)$.
Expansion removes all denominators, and changing
a single radical sign merely permutes factors.
Thus only even powers of the radicals occur. Replace
$r_i^2$ by $G_i$ to get the polynomial, of bounded
absolute size and degree. Its value with all new
strengths zero is
$
                     U^(m_J) product_(i in J) G_i^(a_J).     quad (8)
$

Use one of the linear functionals $ell$ on fields
given by a coordinate, or by a coordinate of
$d_i times dot.c$ for a specified label $i$. In the
second case the functional has variable coefficients
and kills $d_i$ identically. Set
$
               U=ell(F+B), quad V_j=ell(d_j).
$
For the first case use $J=E$, for the second use
$J=E without {i}$. On the chosen branches the
all-positive factor in (7) is then $ell(f)$.

#pagebreak()
= The limiting products

For the first list of (3) take
$
             A, quad (A_i)_(i in E), quad
                (A_(i j))_(i,j in E, i<j) ,
$
at most seven lists. Consider one product in (6).
In its unpowered monomial, at most one label
$i in E$ has no chosen $G_i$ from a single or pair
list. Indeed two such labels are impossible by
their mutual pair list.

+ If every label has a chosen $G_i$, the powered
  product is divisible by
  $
             F_l^(m_E) product_(i in E) G_i^(a_E),
  $
  where $F_l$ was chosen from $A$.
+ If one label $i$ is missing, the choice from
  $A_i$ was a component $ell(F)$ of $d_i times F$.
  The powered product is divisible by
  $
                ell(F)^(m_J) product_(j in J) G_j^(a_J),
                      quad J=E without {i}.
  $

Divisibility here just means factoring the indicated
formal product, before evaluating the entries.
In both cases the displayed factor is (8) with
$B=0$. We used $m_J<=8$ and $a_J<=12$.

For the second list of (3) use $A_o$ and the
$A_(o j)$, $j in E$. If any choice is $G_o$, use
that factor unchanged. Otherwise the choices are
a component of $d_o times F$ and *all* $G_j$ for
$j in E$. This gives (8) for $J=E$ with functional
a coordinate of the cross product with $d_o$.
The last list of (3) already occurs in (5) and
can use (6) with just that list.

#pagebreak()
= Returning to the given branches

Replace the displayed factor of each applicable
product by (7) including $B$, leaving the rest of
the product unchanged. The coefficients through
order $Q_1$ of the difference from (6) cost at most
$
                         exp(-P(k) h+pol(k) h).
$
Indeed use the polynomial form of (7). Each changed
term contains a factor from $B$ or a new strength.
The rest of the product contains only entries of
(5), coordinates of the $d_i$ and bounded scalar
factors. The numbers of shifted rows and columns,
degrees and coefficient costs under frame substitution
all fit the stated allowance. Thus determinant
expansion preserves the intermediate lower bound,
up to a factor two, for large enough $P$. In
particular the choice of $P$ has no dependence
on $H$.

Now use the factored form of (7). The modified
products are multiples of entries of (3), or
sums of such multiples for the first list when
a cross product is used. The multipliers have
coefficients bounded through order $Q_1$ by
$exp(pol(k) H)$. Use (2) for the remaining radical
factors. No multiplier needs the reciprocal of
a new strength or of a component of $F$.

Consequently each shifted column in the intermediate
minor is a linear combination of shifted columns
for the corresponding list in (3). Truncation is
valid since all powers of the displacement are
nonnegative. The coefficient sums cost at most
$exp(pol(k) H)$. Expand the determinant once more.
We obtain the intermediate minors required on page
five. That page now proves (4).

#pagebreak()
= Inversion at a marked charge

In the coordinates of #tiers take
$
 z=(x-p_1)/G_1, quad u=z dot z=1/G_1, quad
 b_i=p_i-p_1, quad v_i=r_i/r_1, \
  g_i=v_i^2=u G_i, quad e_i=z-u b_i=u d_i, quad
             f_* = sum_i q_i e_i/v_i^3 .
$
In this paragraph $G_i$ still means the ordinary
squared distance, and the sum is over the terms
making up $f$. Assume the anchor is among them.
Then $f_*=r_1 f$, with the common anchor branch
$r_1^2=1/u$. At $norm(z)<=e^H$,
$e^(-H)<=abs(u)<=e^H$, the inversion and its inverse
have coefficients through degree $Q$ bounded by
$exp(pol(k) H)$. This follows by geometric series
using $x=p_1+z/u$. The same bounds hold for the
units $u,r_1$ and their reciprocals.

It follows that (4) applies also to
$
            f_*, quad (g_o,e_o times f_*), quad (g_o,g_s)
$
in the $z$ coordinates. Indeed use the change of
variables with enlarged $H$, then multiply by
the units. Their inverses express the old columns
in terms of the new ones with coefficient sums
$exp(pol(k) H)$ as on page eight. Extra entries
can be appended, in particular the other three
entries of the first list in #tiers.

This application requires control of the inversion
at the center. At $u=0$ the conclusion of this
last page does not follow from the proposition.
