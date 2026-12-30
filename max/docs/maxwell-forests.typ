#set document(title: "Forest moments and spinor interpolation for Coulomb lifts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.7in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.2pt)
#let mom = link("maxwell-trace-moments.typ")[the moment law]
#let ang = link("maxwell-angular.typ")[the angular test]
#let con = link("maxwell-angular-contacts.typ")[the contact calculation]
#let dg = link("maxwell-trace-obstruction.typ")[the degree theorem]
#let tensor = [⊗]
#let ii = math.upright("i")
#let av = math.op("Avg")
#let bigotimes = math.op("⨂", limits: true)
#let tr = math.op("tr")
#let rk = math.op("rank")
#let sig = math.op("sig")
#let supp = math.op("supp")
#let TT = math.cal("T")
#let dd = math.cal("D")
#let sp = math.cal("H")

= Forest moments and spinor interpolation

Fix $n>=2$ distinct sites $p_i in RR^3$ and nonzero strengths
$q_i$. Use complex lifts $z=(x,r)$ satisfying
$
 r_i^2=Q_(i)(x)=(x-p_i) dot (x-p_i)!=0, quad
 sum_i frac(q_i (x-p_i),r_i^3)=0 . quad (1)
$
The dot product is bilinear. A physical lift has real $x$ and
all $r_i>0$. Use Hermitian norms for complex vectors.

*Trace.* On a full fiber in general position, every spanning tree
gives a real-position angular test with total trace
$D_n/2^(n-1)$. The star gives a matrix identity of size $2^(n-1)$.
Its degree-$d$ spatial moments after inversion involve at most
$d$ tensor factors at a time.

*Rank.* For any sites there is an explicit interpolation on
all simple lifts using two coordinates per site in a tensor
product. In each interpolation formula at most three sites
require extra factors. Counting the independent coefficients
recovers the leading constant in
$
         D_n=2^n (n-1) (9(n-1)(n-2)+16)/8 .
$
We obtain a signature formula on real data and a polynomial-rank
matrix with prescribed angular diagonal. Even allowing adaptive
filters of linear degree, one cannot bound its spectral radius
uniformly on all principal submatrices. The obstruction on page
twenty uses genuine simple physical lifts.

For $n>=4$, #link("../proofs/Max/Hypotheses/PolyMax/ComplexDegree/Forest.lean")[Lean checks] (2)–(3) and the finite phase sum.
The spin results are on paper. The physical bound remains open.

#pagebreak()
= Vanishing for a forest

Assume now no three sites are collinear, no four coplanar and
no triangle right-angled. Allow nonzero complex strengths giving a
full fiber, with exactly $D_n$ lifts, all simple. See #dg.
Write $av$ for the uniform average on this fiber.
Put $Z=(1,x,x dot x)$.

For a finite multigraph of edges $e={i,j}$ on the labels, with
no loops, write $m_i$ for the vertex degrees and $s$ for the
number of vertices of positive degree. For arbitrary complex
linear forms $N_e$ we have
$
 av product_(e={i,j}) frac(N_(e)(Z),r_i r_j)=0
       quad "if" quad s > "number of edges". quad (2)
$
Indeed by #mom the average is a Laurent polynomial in the $q_i$.
Each exponent $beta$ that occurs satisfies
$
    sum_i beta_i=0, quad beta_i equiv m_i mod 2,
    quad beta_i>=-m_i/2.
$
For $m_i=1,2,3$ these conditions give $beta_i>=2-m_i$.
For $m_i>=4$ this follows already from the inequality.
A missing vertex has $beta_i>=0$. Thus $sum beta_i>0$ would be
necessary, proving (2). The same proof works with any
homogeneous numerator of degree equal to the number of edges.

Every nonempty subset of a forest satisfies the strict inequality.
On expanding its product we obtain for a forest $E$
$
     av product_(e={i,j} in E) frac(1+ frac(N_(e)(Z),r_i r_j),2)
             = 2^(-abs(E)) . quad (3)
$
A loopless cycle would allow all degrees two, so (2) cannot
be used indiscriminately. For example taking $N_(e)(Z)=Q_i$
at the tail of each edge in a directed cycle gives product one
in (2).

#pagebreak()
= The contact residue also vanishes

Take the quartet chart of pages three through five of #con,
with $Delta!=0$. Use the same contour hypotheses, including
all cube choices and all exterior signs. For any forest,
the sum of the residues at the excluded radial origin still
vanishes. Thus the sum over enclosed lifts is again given by
the sum of the outer contour integrals.

Indeed for a subgraph of the forest, the conditions for a
Taylor coefficient to survive, with nonnegative integral
indices $a_i,b_l$, are
$
  2 sum_(i<=4) a_i + 3 sum_(l>4)b_l = sum_(i<=4)m_i, \
  2a_i equiv m_i mod 3 quad (i<=3), quad
  b_l equiv m_l mod 2 quad (l>4).
$
Here $t=r_4$ is the radial coordinate, each internal
$r_i=t w_i^0 B_i$ with $B_i$ a holomorphic unit, and each
exterior $r_l$ is a signed holomorphic unit.
The factors apart from explicit powers and signs are
holomorphic in $t^2(w_i^0)^2,t^3 sigma_l$, which gives the
conditions by the finite phase sums. The equality also gives
the congruence for $i=4$.

For every internal vertex of positive degree,
$
                2a_i-m_i >= 3(2-m_i) .
$
Check degrees one and two by the congruence and all higher
degrees by $-m_i>=3(2-m_i)$. For an exterior vertex of positive
degree $3 b_l>=3(2-m_l)$ by parity. Missing vertices cost at
least zero. Summing contradicts the displayed equality for any
nonempty forest. For the empty term the logarithmic derivative
$t cal(R)'/cal(R)$ vanishes at zero since $cal(R)(0)=Delta!=0$.

This argument gives no uniform bound on the outer contour
integrals as the quartets change.

#pagebreak()
= A tree determinant

For an off-site real center $y$ set $d_i=norm(y-p_i)$ and
$
 u_i=frac(((y-p_i) dot (x-p_i), (y-p_i) times (x-p_i)),d_i r_i).
$
Here $times$ denotes the three-dimensional cross product.
These unit four-vectors satisfy
$
 c_(i j)=u_i dot u_j
 =frac(Q_i d_j^2+Q_j d_i^2-Q_(y)(x) norm(p_i-p_j)^2,
         2 d_i d_j r_i r_j) .
$
Expand the cross product pairing by the two by two determinant,
using $y-p_i=(x-p_i)+(y-x)$, to obtain the formula of #ang.
At real positions each tree product of $(1+c_(i j))/2$ lies
in $[0,1]$. It is one at $x=y$ for the positive signs.

Choose positive constants $b_i$, and average these products over
all spanning trees proportionally to $product_({i,j}) b_i b_j$.
The trace remains $D_n/2^(n-1)$ by (3). There is a small
determinant for evaluating the average. Put
$
   B=sum_i b_i, quad m=sum_i b_i u_i, quad
   t_i=b_(i)(B+u_i dot m), quad v_i=b_i (1,u_i).
$
Fix a label $a$. The result is
$
 frac(product_(i!=a) t_i,2^(n-1) B^(n-2) product_i b_i)
    det(I_5 -sum_(i!=a) v_i v_i^top / t_i) . quad (4)
$
Use polynomial continuation in the entries for vanishing $t_i$.
Indeed delete row and column $a$ in the Laplacian with weights
$b_i b_(j)(1+c_(i j))$. Its matrix is the diagonal of $t_i$
minus the Gram matrix of the $v_i$, giving the numerator
by the determinant identity for a rectangular product.

#pagebreak()
= Two qualifications on the determinant

To check the tree formula, orient all edges arbitrarily and
form the incidence matrix with one row deleted. The cofactor
matrix just used is this matrix times the diagonal of edge
weights times the transposed incidence matrix. Expand the
determinant by Cauchy–Binet. A cycle makes the incidence
columns dependent. A tree has minor $plus.minus 1$ by removing
a leaf other than the deleted vertex and expanding that row
repeatedly. This proves the numerator formula. With just
$b_i b_j$ as weights the same cofactor determinant is
$B^(n-2) product_i b_i$ by diagonal minus rank one, giving
the normalization.

There is also an exact force identity with the
*variable* choice
$
          b_i=frac(q_i d_i,Q_i), quad
          m=(sum_i q_i/r_i,0,0,0).
$
Both parts of the equality for $m$ follow by writing
$y-p_i=x-p_i+y-x$ in $u_i$ and applying (1).
No trace inference for (4) with these variable coefficients
follows from (3). Even $B$ could vanish.

A second caution concerns signs. For the fixed positive $b_i$
in (4), pointwise nonnegativity holds at real positions only.
For $n>=7$, #mom rules out a lower bound on the real part of a
nonconstant holomorphic function of the lift uniform over the
full real signed inputs at fixed general sites. This applies
to (4) with the removable factors canceled. Its values at the
off-site position $y$ differ on the positive and any nonconstant
signing, whether or not those particular lifts solve (1).
The density statement there transfers the obstruction to actual
lifts.

The remaining sections use matrix identities to retain some
information beyond this scalar trace.


#pagebreak()
= The star as a matrix identity

Use a site $a$ as the center of a star. For $i!=a$ put
$
 X=frac(x-p_a,Q_a), quad b_i=frac(p_i-p_a,norm(p_i-p_a)^2), quad
 t_i=frac(r_i,norm(p_i-p_a)r_a), quad u_i=frac(X-b_i,t_i).
$
These symbols are local to the star computation.
By inversion $(X-b_i) dot (X-b_i)=t_i^2$. Each entry of $u_i$
has the form of one quotient in (2).

Write $L(u)=sum_(j=1)^3 u_j sigma_j$, using the Pauli matrices
$
 sigma_1=mat(0,1;1,0), quad
 sigma_2=mat(0,-ii;ii,0), quad
 sigma_3=mat(1,0;0,-1).
$
They are Hermitian, trace zero and satisfy
$sigma_i sigma_j+sigma_j sigma_i=2 delta_(i j) I_2$.
Thus $L(u)^2=(u dot u) I_2$. On a unit vector set
$
 P(u)=(I_2+L(u))/2, quad
 rho_(a)(z)=bigotimes_(i!=a) P(u_i).
$
Each $P$ and $rho_a$ is a rank-one idempotent, orthogonal
for real positions. Expanding by tensor factors and using
(2) on the star gives
$
               sum_z rho_(a)(z)=frac(D_n,2^(n-1)) I . quad (5)
$
For arbitrary real unit vectors $w_i$, the trace against
$bigotimes_(i!=a) P(w_i)$ gives the product test with factors
$(1+w_i dot u_i)/2$. Choosing $w_i$ from the positive lift at
$y$ recovers precisely the angular star, by the inversion
formula in #ang. Equation (5) also allows testing against
projectors onto arbitrary subspaces.

#pagebreak()
= Spatial moments have small support

A matrix acts on a set of factors if it is tensored with
identity on the complement. For any polynomial $f$ of degree
$d$ in three variables,
$
              av f(X) rho_(a)(z) quad (6)
$
is a sum of matrices acting on at most $d$ factors each.
The coefficient on any given set of $t<=d$ nonidentity
Pauli factors is a polynomial in the ratios $q_i/q_a$
for $i!=a$, of total degree at most $floor((2d+t)/3)$.
Each of the $t$ labels occurs to a positive odd power,
and the exponents of all other ratios are even.

Indeed consider a coefficient from a monomial of degree $d$
and a subset $T$ of size $t$ in the tensor expansion. Up to
a scalar it is the average of
$
             X_(j_1) dots X_(j_d) product_(i in T) u_(i,k_i) ,
$
where $u_(i,k)$ denotes coordinate $k$ of $u_i$. By #mom this
average is a Laurent polynomial in the strengths. Each $i!=a$
has denominator exponent at most one, so every exponent
$beta_i$ there is nonnegative. Parity gives the stated
restrictions. The sum of the exponents is zero.

It remains to show that the pole order at $q_a=0$ is at most
$(2d+t)/3$. The naive estimate treating $u_i$ as an arbitrary
linear numerator divided by $r_i r_a$ would only give
$(2d+t)/2$. The vanishing of the vector numerator at $p_a$
improves this.

#pagebreak()
= Estimating the anchor pole

Fix generic other strengths, and put $epsilon=abs(q_a)<=1$.
Set $R=max(1,norm(x),abs(x dot x))$ and
$s_i=abs(r_i)/sqrt(R)$. Pages three and four of #mom give
$s_i>=c$ for all $i!=a$ and $s_a>=c sqrt(epsilon)$,
with constants allowed to depend on the fixed data.

Outside a fixed small ball at $p_a$ we even have
$s_a>=c epsilon^(1/3)$. Indeed along a sequence with
$s_a -> 0$ outside that ball, the off-site and infinity
cases there give $epsilon=O(s_a^3)$ after taking a subsequence.
This excludes an unbounded ratio.
Consequently, outside the ball,
$
              norm(X)<=C epsilon^(-2/3), quad
              norm(u_i)<=C epsilon^(-1/3).
$
Use $norm(x-p_a)<=C R$ in both numerator formulas.

Inside the ball, the other force terms are bounded, so
$
 norm(x-p_a)<=C min(1,abs(r_a)^3/epsilon).
$
After dividing by $abs(r_a)^2$ or $abs(r_a)$ this gives
the same two bounds on $X$ and the $u_i$, splitting at
$abs(r_a)=epsilon^(1/3)$. This permits tangential approach to
the null cone.

We obtain the desired order at zero. Since this holds on
generic lines, the forbidden Laurent coefficients vanish.
Thus $t<=(2d+t)/3$ is necessary, which gives $t<=d$.
In particular
$
  2^(n-1) av X_j rho_(a)(z)
     = mu_j I+sum_(i!=a,k) frac(q_i,q_a) T_(i,j k) sigma_k^((i)),
$
where $sigma_k^((i))$ acts on label $i$, and the coefficients
depend just on the sites. They are real since full real
fibers are closed under conjugation and such inputs are dense.

#pagebreak()
= Symmetry at the highest order

For $t=d>=1$ the tensor with entries
$
       av X_(j_1) dots X_(j_d) product_(i in T)u_(i,k_i)
$
is a constant tensor times $product_(i in T) (q_i/q_a)$. In addition, the tensor is fully symmetric and
trace free in the $2d$ coordinate slots. In particular all
the first-order matrices $T_i$ above are symmetric and
trace free.

To exchange one $X$ slot and the coordinate of $u_i$, first
subtract $b_i$ from that $X$. This costs zero by the
support statement with degree $d-1$. Now both vectors are
proportional. Such exchanges generate all permutations.

It suffices therefore to contract $X$ with one $u_i$.
Subtract $b_i$ as before, so the contraction replaces the
two slots by $t_i$. The parity condition still demands total
degree at least $d$ in the ratios. In fact $t_i$ has $r_i$ in
the numerator and no additional denominator away from the
anchor. But $abs(t_i)<=C epsilon^(-1/2)$ by the estimates
on $s_i,s_a$. The pole order is at most
$
           (d-1)(2/3+1/3)+1/2 < d .
$
This proves vanishing of the contraction.

The low support in (6) concerns sums over all lifts.
Restricting to positive real lifts before forming the matrix
would destroy the Laurent argument. We next give a second
construction in which each simple lift can be isolated
algebraically.


#pagebreak()
= An interpolation determinant

Return to the original coordinates, with all $n$ labels.
Here the sites may be arbitrary distinct real points.
The lifts considered need only be simple. For each lift use
$
       u_i=(x-p_i)/r_i, quad L_(i)(x)=L(x-p_i),
       quad rho(z)=bigotimes_i P(u_i).
$
At each site choose a column $v_(i)(z)$ and a row $ell_(i)(z)$
such that
$
      v_i ell_i=P(u_i), quad ell_i v_i=1.
$
Thus $L_(i)(x)$ has right and left eigenvectors $v_i,ell_i$
with eigenvalue $r_i$. Write $v_z,ell_z$ for the tensor
products and $sp=(CC^2)^(tensor n)$ for their spin space.
A matrix acting on factor $i$ carries a superscript $(i)$.

For two lifts $z=(x,r)$ and $w=(y,s)$ put
$
 A(w)=sum_i q_i/s_i^3, quad
 omega_(i)(z,w)=sum_(k=1)^3 r_i^(-k) s_i^(k-4).
$
For formal triples $b_i$ form the scalar polynomial
$
 D(b)=det(A(w) I_3
       -sum_i q_i omega_(i)(z,w)(x-p_i)b_i^top). quad (7)
$
It is multiaffine in the triples. Indeed in the expansion by
columns, two uses of the same $i$ give proportional columns.
The total degree is at most three. Form the spin matrix
$B(z,w)$ by replacing $b_(i,j)$ by $sigma_j^((i))$ in this
expanded polynomial. Distinct factors commute.
This order of operations avoids any noncommutative determinant.

#pagebreak()
= A diagonal identity, including zero overlaps

Let $J_z$ be the spatial derivative of the force in (1) with
the signed radicals continued locally. Then
$
         ell_z B(z,w) v_w = bold(1)_(z=w) det J_z . quad (8)
$
The diagonal is nonzero by simplicity. Indeed the other
Jacobian pivots are $2 r_i$, from the square-root equations.
One has
$
     J_z=A(z) I_3 - 3 sum_i frac(q_i,r_i^5)
                     (x-p_i)(x-p_i)^top .
$
For the diagonal in (8) use
$ell_(i)(z) sigma_j v_(i)(z)=tr(sigma_j P(u_i))=u_(i,j)$.

For a general pair put $d=x-y$ and
$
       o_i=ell_(i)(z) v_(i)(w), quad
       c_(i,j)=ell_(i)(z) sigma_j v_(i)(w) .
$
The eigenvector relations give $c_i dot d=(r_i-s_i)o_i$.
The left side of (8) is the polynomial obtained from
$
               (product_i o_i) D((c_i/o_i)_i)
$
by cancellation, valid also at zero $o_i$. Suppose $d!=0$
and all $o_i!=0$. The matrix in (7) with $b_i=c_i/o_i$
kills $d$ by subtracting the force equations, since
$
             omega_(i)(z,w) (r_i-s_i)=s_i^(-3)-r_i^(-3).
$
To include zero overlaps choose any $e$ with $e dot d=1$.
Replace each $o_i$ by $o_i+epsilon$ and $c_i$ by
$c_i+epsilon(r_i-s_i)e$. This preserves the required
identity with $d$. Take $epsilon$ to zero through values
avoiding the finite exceptional set.

#pagebreak()
= Different signs at the same position

If $x=y$ but $z!=w$, let $S$ consist of labels with $r_i!=s_i$.
At these labels $o_i=0$ by orthogonality of a left and a right
eigenvector for distinct eigenvalues. Any surviving term of
(7) would have to use every label of $S$. But
$
         sum_(i in S) q_i (r_i^(-3)-s_i^(-3))(x-p_i)=0
$
is a nontrivial linear dependence, so the corresponding
determinant vanishes. This finishes (8).

To read off an interpolation space, consider spin-valued
functions of $z$ of the form
$
       frac(x^alpha,product_(i in I) r_i^3) v,
       quad abs(I)<=3, quad abs(alpha)<=9, quad v in sp. quad (9)
$
Apply $ell_z$ on the left to obtain scalar functions.
These functions interpolate arbitrary values on any finite
family of distinct simple lifts.

Indeed for fixed $w$, the right input $B(z,w)v_w$ in (8)
expands with at most three distinct labels bearing factors
$r_i^(-k)$, $1<=k<=3$, and a polynomial in $x$ of degree
at most three. Clear to exponent three by replacing each
remaining positive power $r_i^(3-k)$ by
$L_(i)(x)^(3-k)$ on factor $i$ at the *left* of the spin
matrix. The action of $ell_z$ justifies this replacement.
This costs at most six additional spatial degrees, proving
the claim.

The number of spatial monomials through degree nine is $220$.
We next show that for each triple the needed part of (9)
is much smaller than $220 dot 2^n$ modulo the terms with at
most two labels.

#pagebreak()
= Reduction at a triple of sites

Assume no three sites are collinear. Fix a triple $I$,
renumbered $1,2,3$, and work in
$
 cal(A)=CC[x_1,x_2,x_3,r_1,r_2,r_3]/
       (r_i^2-Q_i : i in I).
$
Let $c$ be the circumcenter in the plane, $h$ the signed
normal coordinate of $x-c$ and $R>0$ the circumradius.
Subtracting the first square equation from the next two
shows
$
   x=c+U(r)+h nu, quad h^2=r_1^2-
            (c-p_1+U(r)) dot (c-p_1+U(r)) ,
$
where $nu$ is the real unit normal and $U$ in the site
plane is linear in $r_2^2-r_1^2,r_3^2-r_1^2$.
In fact these formulas give an isomorphism of $cal(A)$
with the polynomial ring in $r_1,r_2,r_3,h$ modulo just the
displayed equation for $h^2$, since each original variable
has been recovered and the three equations hold.

Give $r_i$ weight one and $h$ weight two. Then $x$ has
weight at most two, and the reduction to degree at most
one in $h$ does not increase weight. Modulo
$J=(r_1^3,r_2^3,r_3^3)$ this ring has dimension $2 dot 3^3$.
Indeed $h$ has a monic quadratic equation.
At zero radii there are two choices $h=plus.minus ii R$.
Over the truncated ring the two roots still exist with
invertible difference. Expand the square root about $-R^2$,
a nonzero constant, by the finite Taylor series in the
nilpotent ideal generated by the $r_i$. Thus $cal(A)/J$ is
a product of two local rings, each of dimension $27$.

#pagebreak()
= Three jets per radical

For this triple take the quotient of the spin numerator module
$
  (cal(A)/J) tensor sp
$
by the sum of the images of $L_(i)(x)^((i))-r_i I$,
$i=1,2,3$. Here $L_(i)(x)^((i))$ means the action of the two
by two matrix $L_(i)(x)$ on slot $i$.

On each of the two local rings, the cokernel in slot $i$
is free of rank one. In fact the two by two determinant is
zero and some entry is a unit. At zero radii the matrix
$L_(i)(x)$ is nonzero by $h=plus.minus ii R$, since $L$ is
injective. A unit entry pivot reduces the matrix over the
local ring to a diagonal with entries one and zero.
Use these basis changes separately at the three slots.
Consequently the quotient has complex dimension
$
                  54 dot 2^(n-3). quad (10)
$
It retains powers zero, one and two in each radical, at both
points, with all exterior spin coordinates still free.

We check that the relations used in this dimension count
cost only lower terms of (9). In the expansion on page twelve,
before taking the quotient, a spin numerator with all three
denominators has weight at most $18$.
If a linear combination maps to zero, subtract a sum of
$(L_(i)(x)^((i))-r_i I) C_i$ representing its image modulo $J$.
Represent each $C_i$ in degree at most one in $h$ and two
in each $r_i$, hence weight at most eight. These subtractions
vanish against $ell_z$. What remains, after reducing $h^2$,
is a sum of $r_i^3 B_i$ with $B_i$ of weight at most $15$,
by grouping individual monomials divisible by some $r_i^3$.

#pagebreak()
= The rank and the leading constant

Divide by the three cubic denominators. Each $r_i^3 B_i$
now gives at most two denominators. Move every remaining
positive radical power onto $ell_z$ as on page twelve.
Substitute the linear normal coordinate for $h$. This gives
spatial degree at most $15$. Thus in all subsequent uses of
(9) we can enlarge the degree cap for sets of size at most
two to $15$. There are $816$ monomials at that cap.

The dimension of the resulting scalar interpolation space is
at most
$
   2^n ( frac(27,4) binom(n,3)
               +816 sum_(j=0)^2 binom(n,j) ). quad (11)
$
For $n=2$ omit the triples. Indeed choose at most (10)
numerators per triple representing a basis for the image of
its original numerators, and use the lower terms just
estimated. Equations (8) and (11) give an elementary upper
bound for all simple lifts under just distinctness and
noncollinearity of triples.

The leading term is $(9/8)n^3 2^n$, as in #dg.
For a full fiber the interpolation space of functions restricted
to that fiber has dimension exactly $D_n$ by (8). Thus no
improvement in the leading constant of (11) is possible.
The lower-order estimate is deliberately loose.

This calculation uses local coordinates at the two contacts
to reduce a space of polynomials. It assumes no root of the
Coulomb system there. It also does not use cubic phases in
a nearby perturbed fiber. The factor $27$ in the count comes
from three truncated cubic denominators.


#pagebreak()
= A Hermitian signature on all the lifts

Let the strengths be real. Take any finite family of distinct
simple lifts closed under conjugation. Write $b(z)$ for the
column listing the scalar fractions of (9). The degree nine
version suffices. Choose
$
         ell_z=v_(overline(z))^*, quad rho(z)=v_z ell_z
$
consistently at all points. This is possible because
$rho(overline(z))=rho(z)^*$, and at real positions we take
unit vectors. For any scalar values $f$ obeying
$f(overline(z))=overline(f(z))$, the matrix
$
 H_f=sum_z f(z) rho(z) tensor (b(z)b(z)^top)
$
is Hermitian and
$
   rk H_f = abs({z:f(z)!=0}), quad
   sig H_f=sum_(z " real") op("sgn")(f(z)) . quad (12)
$
Here the first number counts all lifts with $f(z)!=0$,
and signature is positive index minus negative index.

Indeed the rows $ell_z tensor b(z)^top$ are independent
by interpolation. Thus the columns $v_z tensor b(z)$ are
independent as well, by conjugating and reindexing.
Complete them to an invertible matrix and use congruence.
Each real point contributes one block $f(z)$. Each conjugate
pair contributes a two by two block with diagonal zero and
off-diagonal entries $f(z),overline(f(z))$.
Its two eigenvalues are $plus.minus abs(f(z))$.

For example, with $f_(S)(z)=product_(i in S)r_i$, averaging
$sig H_(f_S)$ uniformly over all subsets gives exactly
the physical count in this family. At each real point
the averaged sign is one on the positive lift and zero
on all other signings. Formula (12) still has exponential
size.

#pagebreak()
= A low-rank angular matrix

We next force the diagonal to equal the angular star product
using a matrix of polynomial rank. We will also show why
a particular spectral argument for using this matrix fails.

Fix the anchor $a$ and an off-site real $y$.
Use the original $n$ spin factors as on page ten. For $i!=a$
put $d_i=(p_i-p_a)/norm(p_i-p_a)$ and $u=u_a=(x-p_a)/r_a$.
One of the following two bilinear orthogonal matrices is
always defined. Use the first when possible.
$
 T_i= I-frac((u+d_i)(u+d_i)^top,1+u dot d_i)
 quad "or" quad
 -I+frac((u-d_i)(u-d_i)^top,1-u dot d_i) .
$
Both send $u$ to $-d_i$ and $d_i$ to $-u$. Hence
$
  T_i u_i=frac(norm(p_i-p_a) u-r_a d_i,r_i)
$
is the signed unit direction from the inverted $p_i$ to
the inverted $x$ about $p_a$. Let $w_i$ be this direction
at $y$ with positive distances. Define
$
        C(z)=I_2^((a)) tensor bigotimes_(i!=a) P(T_i w_i),
        quad K(z)=ell_z C(z) v_z .
$
Here the first factor denotes identity at the anchor only.
Then $K(z)$ is the product in (3) for the angular star since
$tr(P(u_i) P(T_i w_i))=(1+w_i dot T_i u_i)/2$.
In particular the choice across the two formulas has no
effect on $K$. For real lifts $0<=K(z)<=1$.

Although $C$ varies with the lift, the span of *all* its
images has polynomial dimension. The next page verifies
this before we use it.

#pagebreak()
= The image bound and a finite filter

For a fixed choice of formulas for the $T_i$, a common
denominator turns $C$ into a matrix polynomial of degree at
most $2n$ in the three entries of $u$. There are $O(n^3)$
monomials. Select a basis from the actual evaluated matrices
by row reduction on these monomial lists. Each evaluated
matrix has rank two. Thus the span of the images has
dimension $O(n^3)$ for this choice.

When $u$ is real, at most one distinct real unit direction
can have $u dot d_i=-1$. Otherwise this equality puts $d_i$
on two independent real planes since the nonzero imaginary
part of $u$ is perpendicular to its real part, by
$u dot u=1$. There are at most two such directions.
Repeated directions use a common choice. Hence the total
dimension bound over all choices used is $O(n^5)$.

Set $U_i=L(u_i)^((i))$. Each $U_i^2=I$.
For a matrix $A$ on $sp$ use the linear operator
$
          dd_z A=frac(1,2) sum_i (A-U_i A U_i).
$
The simultaneous eigenspaces of the $U_i$ are lines indexed
by strings of signs. On each block of matrices from one line
to another, $dd_z$ acts by the number of differing signs.
In particular $dd_z$ is diagonalizable even at complex points.

For a polynomial $p$ of degree at most $k$, put
$
             C_(p)(z)=p(dd_z) C(z).
$
On applying this to $v_z$ one retains the value $p(d)$ on
the part of $C(z)v_z$ with exactly $d$ negative eigenvalues
in the string. This follows directly from $U_i v_z=v_z$.

#pagebreak()
= Exact recovery of the diagonal

On any finite family of simple lifts form
$
       M_(p)(z,w)=frac(ell_z B(z,w) C_(p)(w) v_w,det J_w).
                                                            quad (13)
$
If $p(0)=1$, $p(1)=p(2)=p(3)=0$, then
$
       M_(p)(z,z)=K(z).
$
Indeed $ell_z B(z,z)$ annihilates all simultaneous
eigenspaces with more than three negative entries. Every
summand acts on at most three spin factors. In the all-positive
eigenspace the retained part is $K(z)v_z$. Now use (8).

The rank of (13), for any $p$ of degree at most $k$, is at most
$
         O(n^8) sum_(j=0)^k 3^j binom(n,j) . quad (14)
$
The matrices $C_(p)(w)$ have images in the span obtained by
applying products of at most $k$ Pauli matrices to the
$O(n^5)$-dimensional space on page eighteen.
Repeated hits on a factor reduce to one Pauli matrix or
identity up to scalars. This proves the sum in (14).
In (7) there are $O(n^3)$ choices of up to three labels.
For each, $B(z,w)$ is a bounded number of terms of the form
$g(z) h(w) B_0$ with a fixed matrix $B_0$, by expanding
the $omega_i$. This proves (14).

Thus if $K>=1/2$ on $M$ physical lifts, the restriction of
(13) to these rows and columns satisfies
$
             M/2 <= rk(M_p) op("spr")(M_p) ,
$
where $op("spr")$ is the maximum modulus of an eigenvalue.
This uses the sum of eigenvalues with algebraic multiplicity.
The rank is polynomial for fixed $k$, but the spectral
factor can be arbitrarily large.

#pagebreak()
= An obstruction even to adaptive filters

*Theorem.* Fix $k>=0$, $n>=5k+8$, $0<epsilon<1$ and $L>0$.
There are general sites and nonzero real signed strengths
giving a full simple fiber, one angular star with center zero,
and $k+1$ disjoint pairs of physical lifts, such that
- $K>1-epsilon$ at all these lifts,
- for every complex polynomial $p$ of degree at most $k$
  with $p(0)=1$, the matrix (13) has spectral radius greater
  than $L$ on at least one of the indicated two by two
  principal submatrices.

In particular this applies to the filters on page nineteen
when $k>=3$, including a filter chosen after the fiber is known.
The same $p$ must be used for all $k+1$ tests. The pair
can depend on $p$. The theorem leaves open separate filters
for each pair, and it gives no lower bound on the spectral
radius of the entire matrix.

The order range includes all $k<=0.18 n$ for large $n$.
Throughout that range the rank bound is exponentially smaller
than $2^n$. Indeed for $0<t<1$ the sum in (14) is at most
$t^(-k)(1+3t)^n$, by inserting $t^j$. Taking $t=1/14$
gives $(14^(0.18) dot 17/14)^n$ with base less than two.

We prove the obstruction by first computing the *numerators*
in (13) on singular data with some zero strengths.
Only the final arrays have to be general and full.
The estimates use finite-dimensional continuity with $n$
fixed, and impose no quantitative lower bound on the
geometric margins or the strengths.


#pagebreak()
= A symmetric reference family

Put $b=k+1$. Fix distinct positive numbers
$t_1,...,t_b<H$ and denote the standard real coordinate vectors
by $e_1,e_2,e_3$. Place two sites of strength one at $plus.minus H e_1$,
with anchor $H e_1$. Put $2b+1$ pairs of sites at
$plus.minus Z_j e_3$, with total strength $a_j$ per pair split equally.
Add $k$ sites at $z_j e_3$, temporarily of strength zero.
This uses $5k+8$ sites. Place any extras, with zero strength, at distinct horizontal
coordinates strictly between the largest $t_l$ and $H$.
All temporary zero strengths become nonzero at the end.

Take the test pairs to be the positive lifts at $plus.minus t_l e_1$.
We prescribe zero force and zero horizontal derivative at each.
For $t=t_l$ put $R_j=sqrt(Z_j^2+t^2)$ and
$
 V=sum_j a_j/R_j^3, quad
 A=V+(H-t)^(-3)+(H+t)^(-3).
$
Reflection symmetry gives a purely horizontal field and a
diagonal derivative. The two requirements are
$
 V=frac(4H,(H^2-t^2)^2), quad
 J_(11)=A-3 t^2 sum_j a_j/R_j^5
             -3 ((H-t)^(-3)+(H+t)^(-3))=0. quad (15)
$
Indeed the horizontal field at $t e_1$ is
$t V-(H-t)^(-2)+(H+t)^(-2)$. At either member of the
pair $J_(22)=A>0$, and $J_(33)=-A$ by vanishing trace.

#pagebreak()
= Solving the interpolation conditions

Write
$
               W=sum_j frac(a_j,R_j^3) (1-Z_j/R_j).
$
We can solve (15) simultaneously with every $a_j!=0$ and
$
               W (A-3V+3W)!=0 quad "at each pair". quad (16)
$
All the $Z_j$ can be taken positive, distinct and above any
given constant.

Indeed on any positive interval consider the $2b$ functions
$
        (Z^2+t_l^2)^(-3/2), quad (Z^2+t_l^2)^(-5/2)
                                quad (1<=l<=b).
$
They are independent, and remain so after adjoining any
*one* extra function $Z/(Z^2+t_l^2)^2$.
To see this, continue around $ii t_l$ in the complex plane.
The two radicals of index $l$ change sign and all other
terms stay fixed. Subtraction leaves just that pair,
which is independent. Repeat and then use the nonzero
rational term.

For each enlarged list one can therefore find an invertible
evaluation matrix by choosing columns successively. The same
holds for the $2b$ original functions at any $2b$ chosen slots.
All these finitely many determinants are simultaneously
nonzero on a dense open set of the $Z_j$, by real analyticity.
Then the solutions of (15) form a real affine line. No
coordinate is constant on that line, by the original minors.
Each $W$ also varies, by the enlarged minors and the fixed
values of $V$. Avoid finitely many points to get (16).

The other positive heights $z_j$ can be chosen arbitrarily
large too. All heights will be large enough for the capture
estimate on the next page.

#pagebreak()
= The center and the transition polynomial

Let $z,w$ now denote the lifts at $t e_1,-t e_1$ respectively.
At both lifts $u_a=-e_1$, as at the center zero. All the
first choices on page seventeen have nonzero denominators
for the sites in use. Consequently $C(z)=C(w)=C_0$, with
the ordinary projectors $P(-p_i/norm(p_i))$ on all factors
except the anchor, which carries identity. Horizontal factors
cause no loss. At a vertical site of signed height $Z$
the overlap weight is
$
           (1+c)/2, quad c=frac(abs(Z),sqrt(Z^2+t^2)).
$
Thus with all heights sufficiently large $K>1-epsilon/2$
at every test point. This applies to the zero-strength sites
as well.

Use real unit spinors at all these points, possible since
all directions lie in the first and third coordinate plane.
The numerator of (13) from row $z$ to column $w$ is the
linear functional of $p$ given by
$
           sum_d p(d) [u^d] G_(l)(u), \
 G_(l)(u)=ell_z B(z,w)
   (bigotimes_i (P(u_(i)(w))+u (I-P(u_(i)(w))))) C_0 v_w .
                                                        quad (17)
$
Here $u$ is just a scalar variable and $t=t_l$.
This follows from the spectral description on page eighteen.

We first omit all zero-strength factors when evaluating
(17), and write $G_l^0$ for that polynomial.
The omitted matrices contribute ordinary scalar overlaps
since no such label occurs in (7). The key fact needed for
all the active labels together is
$
                        G_l^0(1)!=0 . quad (18)
$

#pagebreak()
= Checking the nonzero transition

At $u=1$ in (17), put $v'=C_0 v_w$ on the active factors.
The overlap $ell_z v'$ is nonzero since the ordinary
directions at the two roots and at zero make acute angles
at every site. The quotient $G_l^0(1)/(ell_z v')$ is the
determinant in (7) with
$
       b_(i,d)=frac(ell_(i)(z) sigma_d v'_i,ell_(i)(z) v'_i).
$
At horizontal sites $b_i$ is the ordinary common unit
direction. At a vertical site of signed height $Z$ and
distance $R=sqrt(Z^2+t^2)$ we have
$
               b_(i,1)=frac(t,R+abs(Z)), quad
               b_(i,3)=-op("sgn")(Z).
$
Indeed $v'_i$ is a multiple of the coordinate vector of sign
$-op("sgn")(Z)$ for $sigma_3$. Apply the eigenvector relation
for $ell_(i)(z)$ and $L((t,0,-Z))$.

Row two of (7) has only its diagonal $A$.
The mixed entries in coordinates one and three vanish
by pairing opposite heights. In entry one the horizontal
terms together with the initial $A$ give zero. In fact
(1) at the two test points gives a zero difference, with
all vertical radii unchanged. Divide the horizontal
difference by $2t$, using the formula on page eleven.
The remaining vertical terms give $-3W$ since
$omega_i=3/R^4$ and $t^2/(R+abs(Z))=R-abs(Z)$.
Entry three is $A-3(V-W)$. Thus the determinant is
$
                     -3 A W (A-3V+3W),
$
proving (18). This calculation used the force equation and
(16), and did not divide by the singular Jacobian.

#pagebreak()
= The independent factors

Use the horizontal convention for all $n-(5k+8)$ padding
sites. Their spinors can be chosen the same at both points
and at the center, and their scalar factors in (17) are one.
They have no effect on the polynomials or on the two by two
numerator matrices.

At the $k$ vertical sites of strength zero let
$
                  c_(l j)=frac(z_j,sqrt(z_j^2+t_l^2)).
$
Their scalar factors in (17), divided by their nonzero values
at one, are
$
                       c_(l j)+(1-c_(l j))u .
$
Indeed the real spinors toward the endpoints are symmetric
about the center spinor, with signs chosen consistently.
Their inner product is $c_(l j)$.
For example they have components $cos(theta/2),plus.minus sin(theta/2)$
in a real orthonormal basis starting with the center spinor,
where $cos theta=c_(l j)$, by the Pauli projectors.
Thus the factor at zero divided by its value at one is
$c_(l j)$, which proves the formula by linearity.

After dividing out those nonzero values the functionals
from the $b$ rows of (17) are therefore
$
 cal(L)_(l)(p)=sum_d p(d) [u^d]
        G_l^0(u) product_(j=1)^k (u+c_(l j)(1-u)).
                                                        quad (19)
$
Here the row index $l$ labels the *pair*, and we are taking
the forward off-diagonal entry of each two by two matrix.

We claim these $k+1$ functionals are independent on the
polynomials through degree $k$ for generic positive
$z_1,...,z_k$, even if every $z_j$ is required to be large.


#pagebreak()
= A triangular coefficient

Take the determinant of (19) on the ordered monomials
$1,d,...,d^k$ in the argument $d$ of $p$. As a polynomial
in the $c_(l j)$ it has degree at most one in each entry.
The row index is crucial. Each entry is used in only one row.

In row $l$ select the first $h=l-1$ of these variables and
no others. The coefficient of the resulting monomial in the
determinant has row functionals
$
         sum_d p(d) [u^d] G_l^0(u) u^(k-h)(1-u)^h .
$
On a monomial $p(d)=d^j$ this is the value at one of
$(u partial_u)^j$ applied to the displayed polynomial in $u$.
It vanishes for $j<h$ and for $j=h$ equals
$(-1)^h h! G_l^0(1)$. Thus the coefficient is nonzero by (18).

These squarefree monomials remain independent as functions
of the heights. In the variable $z_j$, continuation about
$ii t_l$ changes exactly the sign of $c_(l j)$, keeping every
other entry fixed. The branch points are distinct within this
variable since the $t_l$ are distinct and positive.
An analytic identity on a real open box would therefore hold
with every independent sign choice at a fixed point of the
box. Orthogonality of sign characters and nonzero values of
the entries would make every coefficient zero.
This proves the claim, including $k=0$ directly from (18).

Fix distinct positive heights giving independence and the
promised capture. The original forward numerators therefore
have maximum modulus over the pairs at least $c norm(p)$
for a fixed $c>0$, using Euclidean coefficient norm.
This constant may depend on all the fixed data.

#pagebreak()
= From the numerators to eigenvalues

Ignoring horizontal padding as on page twenty-five, rotate
through $pi$ about the third coordinate axis. This exchanges
the two test points and permutes the two active horizontal
sites. It preserves the vertical labels and the strengths.
The real spinor action can be taken to be $sigma_3$ at
every slot followed by the permutation. Indeed conjugating
the Pauli matrices by $sigma_3$ changes the signs of the
first two and fixes the third. In particular the spinor
action is an orthogonal involution.

This action respects (7), since the spatial matrix is
conjugated by the rotation when its columns of variables
are rotated along with the displacements. It respects the
spectral formula for $dd_z$. The two active horizontal
slots in $C_0$ are treated differently at the anchor and
the other label, but on the input spinors both act as
identity. Thus $C_0 v_w$ transforms into $C_0 v_z$ if the
spinors at opposite points are chosen by the involution.
Restoring the inert padding, the numerator matrix at a pair
has the form
$
                      mat(a,b;b,a)
$
for every $p$. Its eigenvalues are $a plus.minus b$, so the
spectral radius is at least $abs(b)$ even for complex filters.
The choices of spinor signs do not matter since they only
give diagonal similarity.

We have proved that some pair has numerator spectral radius
at least $c norm(p)$. This is a uniform statement on the
compact sphere $norm(p)=1$. All the calculations so far
used the *singular* reference, where only the numerator was
defined.

#pagebreak()
= Perturbing to full fibers

Keep the first part of (15) and change all horizontal
derivatives to the same positive $delta$.
This is possible with strength changes $O(delta)$ by the
same linear independence on page twenty-two.
For every $t_l$ the derivative is now diagonal with entries
$
                delta, quad A, quad -A-delta
$
at both test points. In particular these are simple lifts.
The two columns at a pair in (13) are divided by the same
nonzero determinant of order $delta$, with $A$ depending on
the pair and fixed as $delta$ decreases.

By continuity of the numerator matrices and spectral radius,
the maximum numerator radius over the pairs is still at
least $(c/2) norm(p)$ for small $delta$. Compactness of the
coefficient sphere is used here. Choose $delta$ sufficiently
small that the full matrices on the pairs now give maximum
spectral radius greater than $2 L norm(p)$ for every nonzero
$p$. No uniform separation of eigenvalues is needed.

Finally perturb the sites and strengths slightly to general
sites and nonzero real strengths giving a full fiber.
The simple physical points persist by the implicit function
theorem. Such sites are dense by the finite general-position
conditions and such strengths for these sites are dense
by #dg. The first choices on page seventeen remain valid
at the continued points. Local spinor choices can be made
continuously by projecting the initial vectors and normalizing.
Hence both the capture and the spectral estimate with
$L norm(p)$ persist, again using compactness of the coefficient
sphere. Now $p(0)=1$ implies $norm(p)>=1$.

This proves the stated obstruction at (13). It involves
only a linear number of real roots. It rules out controlling
all restrictions by rank and a uniform spectral bound, even
when the diagonal is recovered exactly.
It gives no superpolynomial example for the physical count.

#pagebreak()
= Addendum · A full orientation class

There is a stronger conclusion for the Hermitian part of
the matrix. At each real lift use a unit $v_z$.
Let $N_(p)(z,w)$ denote the numerator in (13). Write
$
  D=op("diag")(abs(det J_z)), quad
  S=op("diag")(op("sgn")(det J_z)), \
  A_p=D^(-1/2) N_p D^(-1/2), quad M_p=N_p D^(-1) S .
$
Here the matrices are restricted to physical lifts, or to
a subset indicated in the statement. In particular $D^(-1/2) M_p D^(1/2)=A_p S$.
Use the Hermitian part
$
             H_p=(A_p+A_p^*)/2 .
$
It has at most twice the rank in (14). For a filter satisfying
the four interpolation conditions on page nineteen its diagonal
is $S K$, using $K$ as a column of real weights.

*Consequence of the two by two obstruction.* With the parameters
of page twenty and all real filters allowed there, the same
arrays can be chosen so that $H_p$ has spectral radius greater
than $L$ on the *whole* class of physical lifts with negative
Jacobian determinant, and on all physical lifts.

Indeed at the symmetric reference the numerator at a pair
is real symmetric for real $p$. Thus the argument on pages
twenty-seven and twenty-eight already applies to $H_p$.
All designated roots have negative determinant and keep this
sign under small perturbation. For a Hermitian matrix the
largest absolute Rayleigh quotient cannot decrease when the
index set is enlarged. This also gives the obstruction for the
Hermitian part of $A_p S$, which has diagonal $K$ under the
four interpolation conditions.

#pagebreak()
= Why this does not settle the original matrix

The product $H_p S$ is self-adjoint for the form with matrix $S$,
since $(H_p S)^* S=S (H_p S)$. In the ordinary positive
inner product it is normal precisely when $H_p^2$ commutes
with $S$, by comparing the two products with its adjoint.
Self-adjointness for an indefinite form alone gives no such
conclusion. For example take $H$ the two by two matrix of
all ones and $S$ the diagonal $(1,-1)$. Then $H S$ is
nonzero with square zero.

Even a very large principal submatrix can coexist with small
spectrum in a larger matrix of this kind. This issue also
arises in (13) itself, where the two columns from opposite
sides of a fold have opposite Jacobian factors. In a sum
over the whole real packet their leading terms may cancel.

We next force singularities with only one nearby physical
root on the chosen side of the perturbation. The idea is
to pass through a cubic zero on the horizontal axis.
Its leading real contribution has no second local branch
converging to the same position. We ensure that all the roots with this behavior
have the same orientation, including mirror partners.

A second issue is adaptation. Large off-diagonal entries
do not always imply large eigenvalues for a complex
polynomial filter. We use more inactive labels than in the
first obstruction and vary the different entries of the
leading matrix. This allows a test excluding nilpotency
simultaneously on the full coefficient sphere.

#pagebreak()
= Whole physical sets without symmetrization

*Theorem.* Fix $k>=3$ and put
$
        d=k-2, quad b>=d, quad m=2b, \
                n>=8b+10+m(m-1)k .
$
For any $L>0$ and $0<epsilon<1$ there are general sites
and nonzero signed real strengths giving a full simple fiber,
and a star as on page seventeen with center zero, with the
following property. There are $m$ distinguished physical lifts
of negative orientation on which $K>1-epsilon$.

For *every* complex polynomial $p$ satisfying
$
     deg p<=k, quad p(0)=1, quad p(1)=p(2)=p(3)=0, quad (20)
$
and *every* subset of the physical lifts containing the
distinguished ones, the following matrices on that subset
have spectral radius greater than $L$,
$
                        M_p, quad M_p S . quad (21)
$
Thus both the whole physical set and the whole negative
orientation class work. The filter can depend on all the data.

*Further conclusion for $b>=d+1$.* The Hermitian parts of
both matrices in (21), and of their versions $A_p S,A_p$
in the similarity on page twenty-nine, have spectral radius
greater than $L$. Here one may even use a *different*
polynomial as in (20) on each column. This preserves
the rank estimate (14), by its proof using a common span.

This is an obstruction to bounding these particular spectra,
including the effect of multiplying by the index sign.
It does not exclude other ways of treating a trace, and gives
no large lower bound for the number of physical roots.
For (21) itself the same filter acts on all columns.

#pagebreak()
= A reference with cubic zeros

Retain the horizontal pair at $plus.minus H e_1$, of unit
strength, anchor $H e_1$, and fix $b$ distinct numbers
$0<t_l<H$. Use $s=4b+4$ active vertical pairs at
$plus.minus Z_j e_3$ with $Z_j>0$ large and distinct. Write
$a_j$ for total strength as before. The remaining labels
will have zero strength at the reference.

On the positive horizontal axis near each $t_l$ write
$
  V(t)=sum_j frac(a_j,(Z_j^2+t^2)^(3/2)), \
  f(t)=t V(t)-(H-t)^(-2)+(H+t)^(-2).
$
At the $b$ points prescribe
$
                 f=f'=f''=0, quad f'''=1 . quad (22)
$
Reflection gives the same data at their negatives.
Then $A$ in (15) is strictly positive and fixed, and the
transverse block of the force derivative has diagonal
entries $A,-A$ at both points with mixed entry zero.

These are $4b$ independent linear conditions on the $a_j$
for generic heights. The row space as functions of $Z$ is
generated by
$
            (Z^2+t_l^2)^(-h-3/2), quad
                  0<=h<=3, quad 1<=l<=b. quad (23)
$
Successive derivatives give an invertible triangular change,
since $t_l!=0$. Independence follows by continuation around
$ii t_l$ as on page twenty-two. All maximal evaluation minors
can again be taken nonzero. Adjoining the constant or one
of $Z/(Z^2+t_l^2)^2$ gives independent lists too.
Thus we can require (16) at every pair, all $a_j!=0$
and nonzero total strength, on a dense open subset of
the affine parameter space for (22).


#pagebreak()
= Independent rows for every other point

We verify that, generically under (22), all other physical
equilibria of the active sites are regular. The verification
keeps the heights fixed after a generic choice.

Use Cartesian coordinates $(x,y,z)$ and
$rho=sqrt(x^2+y^2)$. For a vertical pair define
$
  f_+(Z)=(rho^2+(z-Z)^2)^(-3/2), \
  f_-(Z)=(rho^2+(z+Z)^2)^(-3/2), \
  U=(f_++f_-)/2, quad V_0=Z(f_+-f_-)/2 .
$
The contributions per unit total strength to the three rows
of the field are $(x U,y U,z U-V_0)$.

The following pairs of extra rows in $Z$ are independent
together with (23), on every interval of positive heights
avoiding the indicated real poles.
+ For $rho>0$, $z!=0$, use $U,V_0$. Continue around
  $z+ii rho$, which singles out $f_+$. Its coefficient in
  a linear combination is affine in $Z$ and must vanish
  identically.
+ For $rho>0$, $z=0$, $rho$ distinct from every $t_l$,
  use the powers $-3/2,-5/2$ of $rho^2+Z^2$.
+ For $rho=0$, $z!=0$, use $U,z U-V_0$.
  On a fixed real interval avoiding $abs(z)$ these are
  rational, with poles of orders three and two at $Z=z$
  in their rational continuations.
+ At the origin use just $Z^(-3)$, independent by its
  pole at zero.

In each case independence of the original list and the
pole or continuation test give the assertion.

#pagebreak()
= One choice of heights suffices

We need those extra ranks simultaneously over the real
arguments where each list was specified. Here is the
dimension check for that step.

The list has length at most $4b+2$, and the argument
$(rho,z)$ has at most two parameters. Normalize the vector
of coefficients of a putative linear dependence to have
norm one. There are now at most $4b+3$ real parameters
including the coefficients. At a dependence of evaluation
rows the corresponding function of $Z$ vanishes at each
$Z_j$. At that point the zero has some finite positive
order $h_j$, by the preceding independence and analyticity.

Replace each equation at $Z_j$ by the vanishing of its
derivative of order $h_j-1$ in that variable. The resulting
system has invertible diagonal derivative in the $s$ heights,
by the definition of $h_j$. The implicit function theorem
therefore covers the exceptional heights by smooth images
of dimension at most $4b+3<s$. There are countably many
order lists and a countable cover of the solution charts
for each list, using second countability. These images are
null by the lower-dimensional case of Sard's theorem.
This argument is local on the listed domains, including
the separate cases at zero coordinates.

Choose heights satisfying all these ranks and page
thirty-two. Then after imposing (22), the extra rows vary
freely as $a$ varies in the remaining affine space.
We use the usual parameter argument. For a square system
of smooth equations with surjective derivative in the free
parameters, the joint zero set is smooth. At a regular value
of its projection to the parameters the derivative in
the point variables is invertible, by the tangent equations.
With more equations than point variables, the projection
has lower dimension. Sard's theorem covers both conclusions.

#pagebreak()
= Checking the strata

Let $A$ now be the total inverse-cube sum including strengths.
Write $d_+,d_-$ for the distances to the horizontal sites
at positive and negative $H$. The first two field components are
$
      x A-H (d_+^(-3)-d_-^(-3)), quad y A.
$
Off the sites they can vanish together only if $x=0$ or
$y=0$. Indeed $A=0$ at such a zero forces $d_+=d_-$.

For $rho>0,z!=0$ we therefore have two cases.
If $x!=0$, work on $y=0$. The two field rows there vary
freely by $U,V_0$ on page thirty-three. Also $A!=0$ at
a zero, giving the normal derivative. If $y!=0$, work on
$x=0$, using the other two rows. Now $A=0$, and the normal
derivative is $-6H^2/d_+^5!=0$. In both cases reflection
makes the cross derivatives zero. Genericity follows from
page thirty-four.

When $rho>0,z=0$, one of the two horizontal coordinates
again vanishes. On the first axis, excluding the test
points, the field along the axis and its derivative can
be varied independently by the second list on page
thirty-three. At a zero the normal entry $A$ for the
second coordinate is fixed by the first field row, and
nonzero. The third derivative entry is minus the sum of
the first two, by vanishing trace. Thus imposing a zero
and the vanishing of either remaining eigenvalue gives
two independent conditions on a line.

On the second axis the field condition is $A=0$.
At $rho=t_l$ this is impossible since (15) gives $V>0$.
Elsewhere use the same two independent rows. Now the first
diagonal entry is fixed nonzero at a zero, and the same
argument applies. All axis derivatives here are diagonal
by reflection.

#pagebreak()
= A finite reference and the extra labels

On the third axis off the origin and sites, the field
has just its third component. At a zero the derivative
is diagonal with entries
$
      A-C, quad A, quad C-2A, quad
      C=6H^2/(H^2+z^2)^(5/2).
$
The third list on page thirty-three allows independent
variation of the field and $A$, so a singular zero again
imposes two independent conditions. At the origin the
same diagonal formula holds. The point is always a zero,
and varying $A$ keeps the three entries nonzero generically.

Thus we can impose regularity everywhere else together
with (22) and all the earlier open conditions.
The prescribed zeros are isolated by transverse
invertibility and the one-variable cubic. All zeros
stay in a compact set away from active sites. Near each
site its own term dominates, and at infinity the nonzero
total strength times the radial inverse-square field
dominates, uniformly for sufficiently small changes.
Hence the reference has only finitely many physical zeros.

For the next step add $m(m-1)k/2$ pairs of labels at
$
                     (X,0,Z), quad (-X,0,Z)
$
with $Z>0$ large and $X>0$ bounded, of zero reference
strength. The coordinates may be different for each pair.
Keep the labels distinct from all others and off every
reference zero. Pad to the required $n$ by inert horizontal
sites as on page twenty-five, also avoiding the finite
reference zeros.
The estimates $K>1-epsilon/2$ at the test points can be
ensured throughout by taking large enough heights,
before choosing the active strengths. The angular
definitions on the test points are still in the first charts
of page seventeen.


#pagebreak()
= The transition between two test points

Index the $m$ test points by their signed coordinates
$t_i in {plus.minus t_1,...,plus.minus t_b}$, writing $-i$ for
the index with coordinate $-t_i$. In this section $i,j$
index test points, and $i!=j$. Ignore horizontal padding
with the same choice of spinors as on page twenty-five.

In (17) take row $i$ and column $j$.
Keep the active-label polynomial $G_(i j)^0(u)$, choosing
real spinors. By page twenty-four
$
                         G_(i,-i)^0(1)!=0 .
$
They can be chosen with
$G_(-i,-j)^0=G_(i j)^0$ by the involution on page
twenty-seven. At all test points $C$ on the extra
labels is again the projector at zero.

For an extra site $(X,0,Z)$ with $Z>0$, put
$
        D_i=sqrt((X-t_i)^2+Z^2), quad D_0=sqrt(X^2+Z^2).
$
Its factor in the transition polynomial, divided by its
value at one, is $1+b_(i j)(u-1)$, with
$
 b_(i j)=frac(1,2)(1-(1-t_j/t_i)frac(D_0,D_j)
                       -frac(t_j,t_i) frac(D_i,D_j)) . quad (24)
$
Indeed with slot directions $u_i,u_j,u_0$ and slot spinors
$v_i,v_j,v_0$ toward the two points and the center, the
factor at zero divided by that at one is
$
    frac(v_i^top P(u_j) v_0,v_i^top v_0).
$
The vector $D_j u_j$ equals
$(1-t_j/t_i)D_0 u_0+(t_j/t_i)D_i u_i$.
Use the eigenvalue one of $L(u_0)$ on the right and of
$L(u_i)$ on the left to obtain (24).

#pagebreak()
= Which transitions can be varied?

Write $a_i>0$ in this and the following pages for the product
of the overlaps with the center spinor at the extra sites
for test point $i$. Use positive overlaps in those factors.
Thus $a_i=a_(-i)$ by the mirror choices.
The full numerator for $i!=j$ is
$
     a_i a_j T_(i j)(p), quad T_(i j)(p)=sum_l p(l) [u^l]
       G_(i j)^0(u) product_P (1+b_(i j)(P)(u-1)). quad (25)
$
In this formula $P$ runs over the extra sites, excluding
horizontal padding. The reference numerator on the
diagonal is zero for all $p$ with $p(1)=p(2)=p(3)=0$,
by the argument for (13) and singularity of the reference.
Set $T_(i i)=0$.

For $1<=h<=k$ put
$
                 B_(i j h)=sum_P b_(i j)(P)^h.
$
The $T_(i j)$ depend polynomially on these numbers, and
equal $T_(-i,-j)$. Indeed for any polynomial $G$,
$
  sum_l p(l) [u^l] G(u)=
     sum_(h=0)^k Delta^h p(0) [v^h] G(1+v),
$
where $Delta p(l)=p(l+1)-p(l)$.
Apply the Newton expansion of $p(l)$ in $binom(l,h)$.
The logarithm of the extra product at $1+v$, through
order $k$, is $sum_(h=1)^k (-1)^(h-1) B_(i j h) v^h/h$.

*Claim.* The attainable lists of $B$ contain a real open
set of dimension $m(m-1)k/2$, retaining one representative
from each pair $(i,j),(-i,-j)$.

#pagebreak()
= Branch separation for the extra sites

On every real open box of the admissible variables $X,Z$,
the functions $b_(i j)^h$ for *all* ordered pairs $i!=j$
and $1<=h<=k$ are linearly independent modulo constants.

Suppose a dependence has largest exponent $h$ with a
nonzero coefficient. Choose a column $j$ at that exponent.
Complexify and approach the line $X+ii Z=t_j$, keeping
$X-ii Z$ generic. Multiply by $D_j^h$.
All other columns are bounded before this multiplication,
even those involving $D_j$ in the numerator.
Thus (24) gives a relation among the powers
$
          ((1-t_j/t_i)D_0+(t_j/t_i)D_i)^h,
               quad i!=j,                                quad (26)
$
on that line. Each listed coefficient multiplying a
radical in a parenthesis is nonzero.
On the line $D_i^2=(t_j-t_i)(X-ii Z-t_i)$ and
$D_0^2=t_j (X-ii Z)$.

Continue around $X-ii Z=t_i$ for one of these rows.
Only that $D_i$ changes sign. The difference in the
corresponding power in (26) is nonzero as a function.
Indeed the ratio $D_i/D_0$ is nonconstant there, and
the odd part of the polynomial in that ratio has nonzero
linear term. Thus every coefficient from the chosen
column vanishes, a contradiction.

These continuations can be made from the given real
open box. A real analytic identity extends to a complex
neighborhood. The complement of the finitely many complex
lines of the radicals is path connected, by varying
$X+ii Z$ and $X-ii Z$ independently away from their
finite exceptional sets. The limit after multiplication
is taken at a smooth point of just the chosen line.

#pagebreak()
= Varying the entries independently

One mirror pair contributes
$b_(i j)^h+b_(-i,-j)^h$, evaluated at the same $(X,Z)$.
Taking one representative per orbit, these functions
are still independent modulo constants.
Their derivative vectors in the two coordinate directions,
as the site ranges over a fixed open box, therefore span
the full space. Otherwise some nonzero linear combination
would have vanishing gradient on a box.
Select as many pairs as the dimension on page thirty-eight,
choosing one independent derivative per pair. Arbitrarily
small position changes preserve this rank and can enforce
the separation and exclusions on page thirty-six.
The inverse function theorem proves the open-set claim.

Now let
$
    E={p in CC[u]: deg p<=k, p(1)=p(2)=p(3)=0}.
$
This is a $d$-dimensional space with a real basis.
In a polynomial calculation treat the $B$ variables as
free. For each opposite pair $i,-i$ the entry
$T_(i,-i)$ can be any desired real linear functional
on the real part of $E$.

Indeed in (25) the constant coefficient at $u=1$ is
$G_(i,-i)^0(1)!=0$, and the next $k$ coefficients can
be prescribed successively. The new $B_(i,-i,h)$ has
multiplier $G_(i,-i)^0(1)(-1)^(h-1)/h$ in order $h$.
Thus all coefficients on $Delta^h p(0)$ for $1<=h<=k$
can be set freely, keeping the fixed term in $p(0)$.
On $E$ the first difference is $-p(0)$, so this suffices
by the Newton expansion. The other entries remain fixed
when the opposite pairs vary, except for the equalities
imposed by the mirror symmetry.

#pagebreak()
= Excluding nilpotent matrices

For generic attainable data the matrix $T(p)$ is never
nilpotent for $0!=p in E$. Here is a polynomial rank test
that proves the assertion.

In linear coordinates $y_1,...,y_d$ for $E$, let $C_h$
be the coefficient of $lambda^(m-h)$ in
$det(lambda I-T(p))$. Each is homogeneous of degree $h$.
Set $L_0=d(m-1)+1$. Test whether the products
$
             C_h y^alpha, quad 1<=h<=m,
                   quad abs(alpha)=L_0-h
$
span all homogeneous polynomials of degree $L_0$.
This is an open condition given by nonvanishing minors.
It implies the assertion, since a nonzero $p$ cannot be a
common zero of all monomials of degree $L_0$.

To show the test is nonvacuous, use the freedom on page
forty to take the opposite entries to be $R y_l$,
one coordinate for each of the first $d$ opposite pairs,
and the remaining opposite entries zero. Divide $T$ by $R$ and
let $R$ tend to infinity. The limit consists of blocks
$
                 mat(0,y_l;y_l,0).
$
Together with the zero blocks its characteristic polynomial is
$lambda^(m-2d) product_(l=1)^d (lambda^2-y_l^2)$.
Substituting $lambda=y_j$
shows that $y_j^m$ lies in the homogeneous ideal of
the nonleading coefficients for each $j$. Every monomial
of degree $L_0$ is a multiple of such a power. This gives
the required span in the limit, hence for large finite $R$,
since scaling the matrix does not affect the span.

The test thus holds off a proper polynomial exception in
the free real variables. By page forty it holds for some
admissible extra positions. On the coefficient
unit sphere in $E$ the spectral radius of $T(p)$ now has
a strictly positive minimum.

#pagebreak()
= Nonzero transitions beyond the opposite pairs

We make one extra generic choice among the active parameters,
before selecting the inactive positions. This proves the
further conclusion on page thirty-one. Require
$G_(i j)^0(1)!=0$ for *every* $i!=j$.
Only $t_i^2!=t_j^2$ needs checking.

Use the calculation on page twenty-four with row $i$ and
column $j$. Denote the positive height of a vertical pair
by $Z$, and set
$
 R=sqrt(t_i^2+Z^2), quad D=sqrt(t_j^2+Z^2), \
 omega=R^(-1)D^(-3)+R^(-2)D^(-2)+R^(-3)D^(-1).
$
Again row two only has its nonzero diagonal entry
$A(t_j)$ and the other mixed terms in the first and third
coordinates cancel between the two vertical sites.
Besides the initial $A(t_j)$ and the horizontal terms,
the contributions per unit total strength to the two
remaining diagonal entries are respectively
$
               -(R-Z) omega, quad -Z omega.
$
Indeed the row spinor is at $t_i$, and the column after
projection gives the spinor toward the center.

Each of these functions is independent of (23).
All functions are real analytic through $Z=0$, and
the two displayed ones have nonzero odd parts whereas
(23) is even. Thus we can add the two individual nonzero
conditions by the same evaluation-minor argument as on
page thirty-two. The overlaps are nonzero as before.
The $G_(i j)^0$ have real coefficients. In (7) the vectors
$x-p_l$ have second component zero, so after expanding
along the second row only the real Pauli matrices occur.
All spinors in the calculation can be taken real.

#pagebreak()
= Filters chosen separately on each column

Assume $b>=d+1$. The preceding page permits us to apply
the argument of page forty to *every* entry outside the
diagonal. Thus in the formal $B$ variables we may choose
arbitrary linear forms with real coefficients, preserving
the mirror equalities.

For a list $p_j in E$ consider the test matrix
$
          R_(i j)=T_(i j)(p_j) .
$
We require the real-linear map from this list to the
Hermitian part of $R$ to be injective. Also require the
same with $R$ replaced by $D_a R D_a^(-1)$, where
$D_a=op("diag")(a_i)$, the overlaps on page thirty-eight.
This second condition follows from the first by congruence
with $D_a^(-1)$, since the resulting matrix $R D_a^(-2)$
just rescales each polynomial by $a_j^(-2)$ before
taking the Hermitian part.

For every two distinct opposite pairs use one matching of their
two-element sets for arrows in one direction and the other
matching for arrows in the reverse direction. Thus
each directed edge has its mirror, there is no reverse
edge, and each column has $b-1$ outgoing edges, at least $d$,
with an arrow from $j$ to $i$ corresponding to entry
$(i,j)$.

Set all unused forms to zero. Prescribe coordinate forms
in the $d$ variables of $p_j$ on any $d$ outgoing edges
of each column, using the same choices for the opposite
columns under reflection. Every chosen entry can be read
off from the Hermitian part, since its reverse is zero.
This proves injectivity for one formal choice, hence
generically by nonvanishing of a real minor. Both this
test and that of page forty-one therefore hold at once for
some admissible extra positions, by the open-set claim.
Fix such positions. For $b=d$ use just page forty-one.

#pagebreak()
= Splitting each cubic with just one real root

Choose a small positive $delta$. Alter the active vertical
strengths by $O(delta)$ using the linear system on page
thirty-two. In (22) retain $f=f''=0,f'''=1$ and replace
the first derivative requirement by
$
           f'(t_i)=delta a_i^2/A(t_i)^2=:h_i .
$
Here $a_i$ is still the extra-site overlap, and $A(t_i)$
stays fixed by the value of the field. The choices are
consistent between opposite test points.
The derivative at a test point is now diagonal with entries
$
               h_i, quad A(t_i), quad -A(t_i)-h_i .
$
In particular
$
             det J_i=-delta a_i^2 (1+O(delta)). quad (27)
$

Exactly one physical equilibrium occurs in a fixed small
neighborhood of each test point. Indeed the implicit
function theorem on the transverse field rows forces
any such equilibrium onto the horizontal axis, since
that axis already solves both rows by symmetry.
The remaining equation there is
$
          0=f(t_i+v)=v (h_i+v^2/6+O(v^3)).
$
The constants are uniform for small $delta$, so the
parenthesis is positive on a fixed neighborhood.

All other physical roots of the active configuration
persist uniquely and regularly. There are no others
by the compactness argument on page thirty-six. Their
Jacobians stay uniformly invertible as $delta$ decreases.
This is the reason for arranging global regularity
away from the test points at the reference.

#pagebreak()
= Restoring every missing charge

Now give strength $gamma^2$ to each inactive site,
including the horizontal padding. For fixed $delta>0$
and small enough $gamma>0$, every old physical root
persists uniquely and regularly. We can take $gamma$
so small that the changes in those positions and their
force derivatives are at most $delta^2$.

There is exactly one new root near each previously
inactive site $P$. Denote the active field by $F_delta$.
There is a fixed small ball there on which it is bounded
above and bounded away from zero, uniformly in small
$delta$, by the exclusions on page thirty-six.
Take the balls disjoint and away from active sites.
At any zero in the ball write $x=P+gamma v$.
Balancing the term of $P$ with all the other terms bounds
$norm(v)$ above and away from zero. The rescaled equation is
$
           v/norm(v)^3+F_(delta)(P)+O(gamma)=0,
$
smooth in $delta,gamma,v$ down to zero parameters on this
annulus. At zero parameters the limiting equation has
a unique solution with invertible derivative. Indeed
$v arrow.r v/norm(v)^3$ has radial eigenvalue
$-2/norm(v)^3$ and both transverse eigenvalues
$1/norm(v)^3$. Compactness and the implicit function
theorem give the assertion, and
$
                   abs(det J) asymp gamma^(-3)
$
there by the change of scale. Away from these balls
the same compactness and regularity as before exclude
all other roots, taking $gamma$ small after $delta$.
In particular all physical roots are now regular.

Here and below parameters may go to zero in sequences,
with $gamma$ chosen after $delta$ at each step.

#pagebreak()
= No loss from the new columns

Use unit spinors for all physical roots. In a column at
one of the new roots the numerator of (13) is
$O(gamma^(-3) norm(p))$ in *every* row. At any old root
the column has bound $O(norm(p))$ in every row, including
the rows of new roots. The constants may depend on the
fixed array, $k$ and $n$.

Indeed $C(w)$ has norm one and $dd_w$ acts with bounded
norm, uniformly for real unit directions. For (7) consider
the size of the factors
$
         q_l/s_l^3, quad q_l (x-p_l) omega_(l)(z,w) .
$
If the column is at a new root near $p_l$ then
$s_l asymp gamma$ and $q_l=gamma^2$. The first factor
is $O(gamma^(-1))$. For the second, if $r_l$ is bounded
away from zero use $omega_l=O(gamma^(-3))$.
If $r_l asymp gamma$, use $O(gamma^(-4))$ and also
$norm(x-p_l)=r_l$. Either way the bound is $O(gamma^(-1))$.
If $s_l$ is bounded below, even $r_l asymp gamma$
costs only $O(1)$ since in that case $q_l=gamma^2$
and $omega_l=O(gamma^(-3))$. The other factors are bounded.
Expand the determinant to obtain both assertions.

Consequently, for $norm(p)<=1$, the columns of $delta M_p$
outside the $m$ tests tend uniformly to zero. Every entry
of the test columns stays bounded by (27). No limit of
the center charts at the other physical roots is required
for these conclusions.

#pagebreak()
= The limiting block and the full spectrum

At each stage we can further perturb both positions and
strengths by arbitrarily little to impose general position
and a full simple fiber, as on page twenty-eight. The real
configuration at that stage has distinct sites, nonzero
charges, nonzero total charge and only regular physical
roots. The compactness and local uniqueness arguments
therefore give precisely the same list of physical roots by
continuation for sufficiently small perturbation. We can
keep all scales on pages forty-four to forty-six, including
(27), by choosing the last perturbation sufficiently small
compared with both previous parameters. For example keep
every charge, position, root position and force derivative
within $min(delta^2,gamma^3)$ of its previous value.

The test spinors can be chosen continuously near the reference,
using the fixed first charts. Thus $K>1-epsilon$ there
and, on their block, uniformly on the unit sphere of $E$,
$
       delta M_p arrow.r -D_a T(p) D_a^(-1), \
       delta M_p S arrow.r D_a T(p) D_a^(-1) .
$
Indeed use (25) and (27) in each column, including the
zero limiting diagonal. On either whole matrix, or any
subset as in the theorem, take any convergent subsequence
of the filters and scaled matrices. Every such limit is
block lower triangular with this test block first, and
zero elsewhere on the diagonal. Its spectral radius is
strictly positive by page forty-one.

By boundedness, finite choice of subsets, compactness of
the filter sphere and continuity of spectral radius, this
gives a uniform positive lower bound on both scaled radii
for small parameters. Restore the factor $1/delta$ and
use $norm(p)>=1$ for (20). This gives (21).

#pagebreak()
= The Hermitian obstruction with adaptive columns

For the further conclusion on page thirty-one it suffices
to consider the test block. The Hermitian part restricts
to the Hermitian part of the restriction, and Rayleigh
quotients on those coordinates persist.

Allow a different $p_j in E$ on each test column.
Uniformly on the unit sphere of these lists, the scaled
test block for $M_p$ now converges to
$
                     -D_a R D_a^(-1)
$
using the matrix of page forty-three. The scaled test block
for $A_p S$ converges to $-R$, by (27). Right multiplication
by $S$ negates each limit, since all test orientations
are negative. The Hermitian parts of the four limits are
nonzero by the real-linear rank tests on page forty-three.
Thus compactness again gives a uniform positive lower
bound for their norms. This remains true on the perturbed
arrays for the scaled matrices. Restoring the size of the
list and dividing by $delta$ proves the stated conclusion
for (20), regardless of the other columns.

*Scope.* The obstruction uses signed strengths and specific
angular and interpolation matrices. It gives no example
where *every* choice of anchors or angular kernels fails.
For independent filters on different columns the general
spectral question for (21) remains open here.
Also, large eigenvalues of either sign, or large complex
eigenvalues, are compatible with small trace. To count
via a polynomial rank it could suffice to control an
aggregate cancellation among them. The estimates here
do not transfer to the full complex sum, which includes
all branches tending to the cubic zeros.
