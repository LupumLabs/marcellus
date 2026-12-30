#set document(title: "One harmonic jet test for all single contacts")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.1pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let plane = link("maxwell-harmonic-planes.typ")[harmonic plane estimate]
#let pair = link("maxwell-transverse-pair.typ")[transverse pair]
#let jets = link("maxwell-weighted-jets.typ")[weighted jets]
#let grad = math.nabla
#let res = math.op("Res")
#let ii = math.upright("i")
#let deg = math.op("deg")

= One test for all single contacts

Suppose we have a field $F$ in three ordinary spatial
coordinates, the gradient of a real harmonic potential.
At a real point some Taylor coefficient of $F$ through
order $k$ is large. We want to follow this information
holomorphically to complex points, where we need two
transverse equations. Along the way we may need to
remove a term from a site $p$ near a complex contact
$
           G=(x-p) dot (x-p) approx 0 .
$
We do not know the site in advance.

We give a single polynomial vector of the field jet.
A lower bound for its norm certifies a large transverse
minor both for $F$ itself and for
$
           G^2 F, quad (x-p) times F                      quad (1)
$
at *every* sufficiently close contact, including
at the vertex $x=p$. The vector does not use $p$.
The large coefficient at the real point gives a
lower bound for its norm. All losses in logarithmic
precision are polynomial in $k$ and linear in the
input logarithmic precision. The norm has
plurisubharmonic logarithm along holomorphic families.

The minors are those needed in the #pair.
In (1) the second block annihilates the extra site's
field, and the first multiplies its inverse cube
by the fourth power of the distance. This use of
the two blocks comes from the #jets. Our point here
is to protect every possible single contact without
paying a separate cost for each site.

#pagebreak()
= Data and bounds

Use the bilinear dot and cross products, Hermitian
vector norms and ordinary Taylor coefficients.
Let $k>=0$ be an integer. Put
$
  K=binom(2k+8,2), quad Q>= K(K+6), \
  N=binom(Q+2,2), quad r=N-K, quad m=Q+2 .
$
Here $Q$ is an integer. One may take the least such $Q$.
Write $h$ for displacement from a center, and take
the jet of a triple $F(h)$ through degree $Q$.

For a list $u$ use a real orthonormal two-frame $E$
and the matrix with columns the coefficients through
order $Q$ of
$
         y^beta u_j (E y), quad abs(beta)<=Q .              quad (2)
$
Rows correspond to monomials in the two variables $y$.
Our minors use precisely the $r$ rows of degrees
$2k+7,...,Q$. We take $E$ in a fixed list of at most
$m^C$ frames. As in the #pair, use rotations on a
product grid of $2Q N+1$ equally spaced Euler angles
per coordinate. Each minor is of degree at most $Q N$
in frame entries. By finite Fourier inversion the
maximum over all real frames is at most the number
of grid points times the maximum on this grid.

*Theorem.* There is a polynomial vector $I(F)$ of degree
at most $m^C$ with the following properties, for absolute
constants $C$. Assume the jet coefficients have modulus
at most $exp(A)$, $A>=1$. Then
$
       norm(I(F)) <= exp(m^C A).                             quad (3)
$
If $F$ is a real harmonic gradient at the center and
some coefficient through order $k$ has modulus at
least $exp(-J)$, $J>=1$, then
$
       norm(I(F)) >= exp(-m^C (A+J)).                        quad (4)
$

#pagebreak()
= The certificates

Conversely suppose for a complex jet
$
                 norm(I(F)) >= exp(-T), quad T>=1 .
$
No differential identity is required here. There is a
minor for $F$ of modulus at least $exp(-m^C (A+T))$.
For $b in CC^3$ put
$
       G(h)=(b+h) dot (b+h), quad d(h)=b+h .
$
If $norm(b)<=exp(B)$, $B>=1$, and
$
           abs(b dot b) <= exp(-m^(C_1) (A+B+T)),             quad (5)
$
there is also a minor for $(G^2 F,d times F)$
of modulus at least
$
                     exp(-m^(C_2) (A+B+T)).                 quad (6)
$
Here $C_1$ is sufficiently large. The same conclusion
holds for $(G,d times F)$. The frames and columns can
differ from one test to another.

In particular the certificate at a complex point
depends only on derivatives of the active field.
For example suppose an active Coulomb field has at
most $exp(H)$ terms, strengths of modulus at most
$exp(H)$, distances in Hermitian norm at most $exp(H)$
and squared distances of modulus at least $exp(-H)$,
where $H>=1$. On a polydisk of radius $exp(-C H)$
all the square roots continue from their chosen values,
and the field is bounded by $exp(C H)$. Cauchy's estimate
allows $A=C'(Q+1) H$. At a real point the lower test
in (4) permits a bound on an ordinary derivative instead
by increasing $J$ by $log(k!)$.

We work in ordinary coordinates. The theorem does
not give a bound independent of $H$ for centers
arbitrarily far from a bounded array, or a count
of equilibria by itself.

#pagebreak()
= Auxiliary contacts

In the proof, a polynomial cost in an exponent means
at most $m^C$, with a variable absolute constant.
Use parameters $a=(n,c) in CC^3 times CC$, and set
$
  L_a (h)=n dot h+c (h dot h), quad D_a (h)=n+2c h .
$
The exact contact parameters have $n dot n=0$.
Consider the list
$
                  L_a^2 F, quad D_a times F .               quad (7)
$
The minors of (2) for (7) are homogeneous polynomials
in $a$, of degrees between $r$ and $2r$.

We first prove the following uniform assertion at the
real input of (4). Each of $F$ and, for every
$norm(a)=1$ with $n dot n=0$, the list (7) has
a minor of modulus at least
$
                        exp(-m^C (A+J)).                     quad (8)
$
The exact contact may be a vertex, a plane with
null normal, or an ordinary translated null cone.
The proof selects a scale on which the cone is
close to one of the first two models. The scale
can depend on $a$.

For this we need a fact about a real homogeneous
harmonic polynomial $P$ of degree $d$ in three
variables, $1<=d<=k+1$, normalized to have maximum
absolute value one on the real sphere. We recall
two estimates from the #plane.

+ The coefficients of $P$ are at most $exp(C d)$.
  Some real two-frame $E$ satisfies
  $norm(grad P(E y))>=exp(-C d^5)$ on the whole
  complex unit sphere $norm(y)=1$.
+ Any such frame supplied by the plane theorem
  also has $abs(P(E y))>=exp(-C d^5)$ on the unit
  null vectors in the plane.

These are (6) and (7) there.

#pagebreak()
= A plane with a prescribed null normal

For a complex unit vector $u$ with $u dot u=0$ we
can also arrange, on one real frame,
$
 norm(grad P(h)) &>= exp(-m^C) \
 abs(P(h)) &>= exp(-m^C) quad "if" u dot h=0,                quad (9)
$
where $h$ ranges over the complex unit vectors of the
plane. Moreover $u$ restricted as a linear form to
this plane has norm at least $exp(-m^C)$.

Indeed, rotate so $u=frac((1,ii,0),sqrt(2))$. There exists
$w in CC$ with $abs(w)<=1$ and
$
                   abs(P(1,ii,w)) >= exp(-C d^2) .
$
To see this use the approximate linear factor
exclusion (4) of the #plane, in the chart
$P(t,z,1)$, on $t=-ii z$. Its proof uses only the
coefficient bounds and the real harmonic normalization.
Some coefficient of $P(-ii z,z,1)$ is at least
$exp(-C d^2)$ in modulus. By homogeneity this gives
the same for $P(1,ii,w)$, and the claim follows
by Cauchy's formula.

For a pair of real columns $e,f$ write
$
 R(e,f) = P((u dot f)e-(u dot e)f).
$
The pair formed by the real and imaginary parts
of $(1,ii,w)$ has $abs(R)>=exp(-C' d^2)$.
Join the frame from the previous page to this pair
by linear interpolation with parameter $s$.
On $0<=s<=rho=exp(-C_0 d^5)$ the columns are well
conditioned, and the gradient lower bound persists
after orthonormalization, by the coefficient bounds
and a sufficiently large $C_0$.

#pagebreak()
= Three model lists

The polynomial in $s$ giving $R$ has degree at most
$2d$. Interpolation on $[0,rho]$ at $2d+1$ equally
spaced nodes bounds its value at one by the largest
nodal value times $(C d/rho)^(2d)$.
Choose a node with $abs(R)>=exp(-m^C)$.
Changing the two columns to an orthonormal basis
multiplies $R$ by a determinant to the power $d$,
preserving this estimate. The argument vector in
$R$ has norm equal to the norm of the restriction of
$u$. This proves (9) and the last assertion about $u$.

On suitable planes each of the following three lists
has maximum entry modulus at least $exp(-m^C)$
at every unit vector $h$ of the plane.
$
 & grad P(h), \
 & (h dot h)^2 grad P(h), quad h times grad P(h), \
 & (u dot h)^2 grad P(h), quad u times grad P(h).             quad (10)
$
For the first two lists this is the argument on
page ten of the #plane. For the third use (9).
At $u dot h=0$ one has
$
   norm(u times grad P(h)) >= abs(h dot grad P(h))
                               =d abs(P(h)).
$
Indeed the Hermitian component parallel to $u$
has zero pairing with $h$ and the perpendicular
component has norm equal to that of the cross product.
If $abs(u dot h)<=eta$, distance to a unit vector on
this null space in the plane is at most
$C eta$ divided by the restriction norm, for sufficiently
small $eta$. Thus the bound persists for
$eta=exp(-m^(C_1))$ with $C_1$ large.
For $abs(u dot h)>eta$ use the first block of the
third list.

#pagebreak()
= From the model to high rows

Equalize degrees within each list by multiplying each
entry of lower degree by every monomial of the
missing degree in the plane coordinates. This preserves
the lower bounds since some coordinate has modulus
at least $1/sqrt(2)$. The common degrees $D$ are
$d-1,d+3,d+1$ respectively, at most $k+4$.

For any of these lists the rows of degrees
$2k+7,...,Q$ in (2) have a right inverse of norm
at most $exp(m^C)$ in column sum norm. This is
the binary resultant argument on page eleven of
the #plane. To recall it, if $D>0$ choose an entry
large at $(1,0)$ and a linear combination of the
entries with bounded coefficients large at all
its projective roots represented by unit vectors.
This is possible by independent random coefficients
in the unit disk, using the pointwise lower bounds
at at most $D$ roots. The homogeneous resultant
is large by the product formula. Invert the
Sylvester matrix and multiply by monomials for
all degrees above $2D-1$. For $D=0$ divide by
a large constant. The degree equalizing factors
are part of the monomial multipliers in (2).

Consequently errors at most $exp(-m^(C_2))$ in the
coefficients through degree $Q$, with $C_2$ sufficiently
large, leave a right inverse bounded by $exp(m^C)$.
Indeed multiply the perturbed matrix by the old
right inverse and use a geometric series. This applies
to errors in the original lists before equalizing
degrees. Expanding the determinant of the resulting
identity by columns gives a square minor with
modulus at least $exp(-m^C)$, since the sum of
absolute coefficient products is at most the
$r$-th power of the inverse bound.

#pagebreak()
= Choosing the scale

Use the real harmonic potential of $F$ through degree
$Q+1$, dropping its constant. Write its degree-$j$
term as $a_j P_j$, with $a_j>=0$ and $P_j$ normalized
as above when present. Euler's identity and the
coefficient bounds for normalized harmonics give
$
    a_j <= exp(A+m^C), quad
        max_(1<=j<=k+1) a_j >= exp(-J-m^C).
$
Choose $B_0=m^(C_3)(A+J)$ large compared with all
the logarithmic costs in the model estimates.
For $rho=exp(-t)$ choose
$
                 B_0<=t<=C (Q+2)^2 B_0
$
so all pairs of nonzero $a_j rho^j$ differ by
factors at least $exp(B_0)$. For the list (7)
also insist that $norm(n)$ and $abs(c)rho$ differ
by such a factor if both are positive. There are
$O((Q+2)^2)$ forbidden intervals of lengths at most
$2B_0$, by taking logarithms.

Take $a_d rho^d$ largest. We have $d<=k+1$ by
the displayed bounds and the size of $t$, and
$
             abs(log(a_d rho^(d-1)))<=m^C (A+J) .
$
After substituting $rho h$ and dividing by
$a_d rho^(d-1)$, the jet of $F$ agrees with
$grad P_d$ up to coefficient errors $exp(-B_0/2)$
through degree $Q$. The cost of restricting to any
real orthonormal plane is absorbed here by taking
$C_3$ large. There is no remainder estimate involved,
as all substitutions use only jets.

#pagebreak()
= Scaling a contact

In addition to scaling $F$, if $norm(n)$ dominates,
divide $L_a (rho h)$ by $rho norm(n)$ and
$D_a (rho h)$ by $norm(n)$. They become
$
        u dot h, quad u, quad u=n/norm(n)
$
up to errors $O(exp(-B_0))$ in coefficients.
If $abs(c)rho$ dominates, divide them instead by
$c rho^2$ and $2c rho$. They then become
$h dot h$ and $h$ to the same accuracy.
Since $norm(a)=1$, the absolute logarithms of
the moduli of all nonzero scaling factors used
are bounded by $m^C (A+J)$.

Thus the scaled lists are within the tolerances
for (10). They have the required minors. In (2)
scaling the argument by $rho$ and multiplying the
$j$-th function by $b_j$ multiplies an entry by
$
                       rho^abs(alpha) b_j rho^(-abs(beta))
$
in row $alpha$ and column $(j,beta)$. Undo these row
and column factors, losing at most $exp(m^C (A+J))$
in the determinant. Passing to the frame grid gives
(8).

This proves separate lower bounds for every contact.
To turn these into a single holomorphic test we next
eliminate four variables. There is room for
exponentially many minors because the dimension
of the parameter space is fixed.

#pagebreak()
= A quantitative resultant test

Suppose $P_1,...,P_s$ are forms of degree $D>=1$
in $a in CC^4$, with $s<=exp(B)$, all coefficients
of modulus at most $exp(B)$, $B>=1$.
For a matrix $t$ with four rows and $s$ columns
in the complex unit disks set
$
          H_j=sum_(l=1)^s t_(j l) P_l, quad
          R(t)=res(H_1,H_2,H_3,H_4) .
$
Use the classical homogeneous resultant,
normalized to be one on the four coordinate powers.
It is a polynomial, of total degree $M=4D^3$,
vanishing exactly on systems with a common
projective zero. Put $V(P)$ equal to the coefficient
vector of $R$ in $t$. Its entries are polynomials
of degree $M$ in the coefficients of the forms.

The following estimates have absolute exponents.
Use $B'=(D+2)^C B$ in upper bounds, increasing
$C$ as necessary.
$
                 norm(V(P)) <= exp(B').                       quad (11)
$
For $B_1>=1$, if
$
       max_l abs(P_l (a)) >= exp(-B_1) quad (norm(a)=1)
$
then
$
          norm(V(P)) >= exp(-(D+2)^C (B+B_1)).                 quad (12)
$
Conversely, at any single unit $a$, if
$max_l abs(P_l (a))<=delta<=1$, then
$
                 norm(V(P)) <= delta exp(B').                quad (13)
$

#pagebreak()
= Proof of the resultant bounds

The polynomial of $w$
$
              res(H_j + w a_j^D : 1<=j<=4)
$
is monic of degree $M$. At any root there is a common
unit zero of the perturbed forms. Some coordinate
has modulus at least $1/2$, so every root has modulus
at most $2^D$ times the maximum size of the $H_j$ on
the sphere, at most $exp((D+2)^C B)$. This bounds
$abs(R(t))$ by $exp(B')$. The number of coefficients
in $t$ is at most $(4s+1)^M$. Cauchy's formula proves
(11).

For (13) fix the unit vector and a coordinate of
modulus at least $1/2$. For this coordinate $j$
replace $P_l (z)$ by
$P_l (z)-P_l (a) z_j^D/a_j^D$. This changes a single
coefficient of each form by at most $2^D delta$,
and gives a common zero. Interpolate linearly between
the systems. More explicitly, if the largest coefficient
change is $rho>0$, travel in its direction scaled so
the largest coefficient speed is one. Along the
segment of length $rho$, (11) with increased $B'$
also holds on all unit disks of the parameter
centered on that segment. Cauchy's derivative estimate
and integration give (13).

For (12) take all entries of $t$ independent uniform
in the complex unit disk. At a fixed point in a chart
$a_j=1$, $abs(a_i)<=1$, some form has modulus at least
$exp(-B_1)$ by homogeneity. Conditional on all other
coefficients in its row, the chance that one row
has modulus at most $2 eta$ is at most
$4 eta^2 exp(2B_1)$.

#pagebreak()
= Four rows and three parameters

The Lipschitz constants on each chart are bounded by
$L=exp((D+2)^C B)$ uniformly in $t$. A net of mesh
$eta/L$ in the four charts needs at most
$C(L/eta)^6$ points. By row independence the chance
that some chart point has all four values of modulus
at most $eta$ is at most
$
           C(L/eta)^6 (4 eta^2 exp(2B_1))^4 .
$
Take $eta=exp(-(D+2)^(C_0)(B+B_1))$ for a large
absolute $C_0$. The bound is below one, so there is
a choice of $t$ with
$
             max_j abs(H_j (a)) >= 2^(-D) eta
                                     quad (norm(a)=1).
$
Every root of the monic polynomial on the previous
page must then have modulus at least $2^(-D) eta$.
The product gives the lower bound for $abs(R(t))$.
The number of coefficients now gives (12).

= Building the invariant

Let $U(F)$ be the vector of grid minors for $F$.
Use the following forms in $(n,c)$ of common
degree $D=2r$.

+ For every grid minor for (7), multiply it by
  every monomial needed to raise its degree to $D$.
  Include every resulting form.
+ Also include $(n dot n)$ times every monomial
  of degree $D-2$.

Define
$
                 I(F)=U(F) ⊗ V(P) .
$
Use the Euclidean tensor norm, so the norm is the
product of the two norms.

#pagebreak()
= Size and detection

There are at most $exp(m^C)$ minors by the matrix
sizes. The forms have coefficients bounded by
$exp(m^C A)$ by substitution and determinant
expansion. The same bounds hold for $U$ and
its norm. The entries of $I$ have degree at
most $r+4D^3 r$ in field coefficients.
This proves the degree assertion and (3) by (11).

At the real point of (4) we have (8). On the unit
contact parameters the monomial factors can cost
at most $2^D$ by using the largest coordinate.
So the maximum modulus of the forms is at least
$exp(-m^C (A+J))$ there. The same holds with increased
$C$ in a neighborhood
$
                 abs(n dot n)<=exp(-m^(C_4)(A+J))
$
on the unit sphere, for sufficiently large $C_4$.
Indeed distance on that sphere to the exact locus
is at most $C abs(n dot n)^(1/2)$. Alter just the
first entry of $n$ to impose the equation, using
the nearer of the two square roots, then normalize.
The coefficient bounds control Lipschitz constants.
Away from the neighborhood use the second group
of forms directly. Now (12) and the off-contact
part of (8) prove (4).

Conversely a norm lower bound $exp(-T)$ gives
separate bounds $exp(-m^C (A+T))$ for both factors
by their upper bounds. This already detects an
off-contact minor. By (13) on every unit parameter
we have
$
               max_l abs(P_l (a))>=exp(-m^C (A+T)) .
$
The estimates hold on complex jets, irrespective of
the size of any one derivative below order $Q$.

#pagebreak()
= Returning to actual sites

For (5) take $(n,c)=(2b,1)$ divided by its norm.
The second group of forms is too small to supply
the last lower bound, by choosing $C_1$ in (5)
large enough. Removing a monomial factor and then
returning to $(2b,1)$ cannot decrease the detected
minor. We have proved the required estimate with
$
      L(h)=2b dot h+h dot h, quad D(h)=2(b+h).
$
Removing the factor two from $D$ costs at most
$2^r$. Replacing $L$ by $G=L+b dot b$ changes
the minor by at most
$
                exp(m^C (A+B)) abs(b dot b) ,
$
by the matrix size and determinant expansion.
This proves (6) with $C_1$ sufficiently large.

Finally the columns for $G^2 F$ are combinations
of columns for $G$, by expanding $G F$ through
degree $Q$ before multiplication. The sums of
absolute coefficients in these combinations are
at most $exp(m^C (A+B))$. Multilinearity of the
determinant gives (6) for the second choice of list
as well. This completes the proof.

In particular $I$ can be formed before deciding
which site is exceptional. One still has to choose
a frame and a nonvanishing minor when using a local
transverse equation. The #pair allows the minor
to change within a fixed frame, with logarithmic
cost polynomial in the order.
