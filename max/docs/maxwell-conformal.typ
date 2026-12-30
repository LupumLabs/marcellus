#set document(title: "Contact relations along Coulomb curves and a subexponential count")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.7in), numbering: "1")
#set text(size: 14.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let eps = link("https://arxiv.org/pdf/2609.03965")[Enciso and Peralta-Salas]
#let masks = link("maxwell-contact-masks.typ")[integer masks]
#let ann = link("maxwell-annulus.typ")[annulus note]
#let lg = link("maxwell-logarithmic-contacts.typ")[logarithmic contacts]
#let av = math.op("Avg")
#let ii = math.upright("i")
#let PP = math.bb("P")

= A linear restriction on whole equilibrium curves

Take distinct sites $p_1,...,p_n in RR^3$ and nonzero real charges
$q_i$. At an off-site equilibrium $x$, put
$
 r_i=norm(x-p_i), quad ell_i=q_i/r_i^3,
 quad sum_i ell_i (x-p_i)=0. quad (1)
$
Each real circle or line through sites contributes a space of
relations. Take all vectors $c$ supported on its labels with
$
                   sum c_i=0, quad sum c_i p_i=0 .
$
Let $K subset CC^n$ be the sum of these spaces over all circles
and lines. Only finitely many subsets of labels occur.

*Span theorem.* With only finitely many exceptions the whole
vector $ell$ belongs to $K$. More precisely, every complex
equilibrium curve satisfies this condition pointwise. On a given
curve one need use only the circles and lines encountered at its
distance zeros in a projective compactification. If each circle
has at most four labels and each line at most three, those
encounters give the exact linear span of the weight vectors
along the curve.

*Counting application.* We obtain a subexponential upper bound
for a class of configurations allowing many genuine four-site
contacts, including stacks of equilateral triangles with the
parameters spread over a square. At the triangles every sign
choice is allowed, with a common absolute strength per triangle.
The resulting bound is
$
         exp(O(n (log log n)^2 / (log n))).
$
In these stacks the incidence equations for equal loads in
#masks have full rank. The argument here uses different linear
equations. The precise hypotheses and examples follow below.

#pagebreak()
= The scalar antecedent and the extra information

The inverse-cube sum $S=sum ell_i$ vanishes on curves by the
method of #eps, §§2–4. Their Proposition 4.2 controls its pole
orders on a compact complex curve. Section 5 applies this method
also to complex isolation at physical solutions with $S!=0$.
Their Theorem 1.1 gives the quantitative bound
$
          2^(n-4)(n-1)(9n^2+9n+10)
$
in this region, including all equilibria for charges of one sign.
We use the same quadric, the same distinction of finite and
infinite points, and the same principle of removing poles. Here
we work simultaneously with *all* linear functionals that kill
the local relations, including on curves where $S$ is identically
zero from the outset.

One consequence, when no three sites are collinear, is that the
potential also vanishes on the curves, giving a conformally
invariant condition. For real equilibria, finiteness on the
nonzero levels under this hypothesis is already proved by
inversion in
#link("../proofs/Max/Hypotheses/PolyMax/MarkedSite/Level.lean")[MarkedSite.Level].
The point of the span theorem is the extra equations even on
the zero level. For example in the triangle stacks they include a
*separate* inverse-cube sum on each triangle.

The second part uses a quantitative version of the local estimates
to count isolated zeros. On one fixed array we retain the exact
circle incidences throughout complex variation of the strengths.
Linear combinations of inverse cubes replace the denominators
in the sign test of the #ann. No nonresonance assumption on the
strengths at a circle is needed.

All new arguments here are on paper. We do not claim a bound of
this size with arbitrary site clustering or for arbitrary errors
in exact incidences.

#pagebreak()
= The projective distance functions

In the complex system use all choices of $r_i$ with
$
  r_i^2=D_(i)(x)=(x-p_i) dot (x-p_i) != 0
$
and keep (1), using the bilinear dot product. A curve will mean an
irreducible algebraic curve in this system. On its smooth compact
model the $x,r_i$ are meromorphic. The projected position is
nonconstant because a fixed $x$ has finitely many lifts.

Use the map to the smooth quadric threefold
$
 Q={ [h:y:w] in PP^4 : h w=y dot y },
 quad x mapsto [1:x:x dot x] .
$
The map extends across the finitely many missing points of the
compact model. Write $Z=(h,y,w)$ in a local nonvanishing
holomorphic frame and set
$
 g_(i)(Z)=w-2p_i dot y + h norm(p_i)^2 .
$
Thus $g_i=h r_i^2$ as a meromorphic identity. At a point of the
model put $I={i:g_(i)(Z)=0}$, called its contact labels if nonempty.
The exact pole estimate we need is
$
       op("dist")((q_i/R_i^3)_i,K_I)=O(1),
       quad R_i=sqrt(h) r_i , quad (2)
$
where $K_I$ denotes the space of affine relations supported on
$I$. Use the same square root throughout, locally away from zeros
of $h$. Changing its sign has no effect on the estimate. The
terms outside $I$ are bounded since $R_i^2=g_i$.

Write $W_i=(1,p_i)$ and $V=(h,y)$. The field equation implies
$
         sum_i (q_i/R_i^3) W_i in CC V . quad (3)
$
We will use (3) only where $h!=0$, with estimates uniform on
approach to a missing point.

#pagebreak()
= All the boundary cases

At a finite real point only a site can have $g_i=0$. Such a
limit is impossible. In the Hermitian norm the one term in the
field has size at least $abs(q_i)/norm(x-p_i)^2$ while all the
other terms are bounded.

At a finite nonreal point write $x_0=b+ii u$ with $b,u$ real
and $u!=0$. Then $I$ consists precisely of the sites on
$
       norm(p_i-b)=norm(u), quad (p_i-b) dot u=0 .
$
The vector $(1,x_0)$ lies outside the complex span of the
corresponding $W_i$, by the second equation. Thus (3) implies
that the sum over $I$ is bounded. In detail, the distance of the
unit vector along $V$ from that fixed span stays bounded below,
so the multiple of $V$ in (3) has bounded norm. Subtract the
outside sum. Inverting the map with columns $W_i$, $i in I$,
on the orthogonal complement of its kernel now proves (2).

At infinity, if $y=0$, all $g_i=w!=0$. Otherwise $y dot y=0$
with $y!=0$. Its real and imaginary parts are independent.
A common zero requires $2p_i dot y=w$, so the labels of $I$
are on one real line. Here $(0,y)$ is outside the span of their
$W_i$ because $y$ cannot be parallel to a real nonzero vector.
The same argument proves (2). It also covers the case in which
every label belongs to $I$.

In both nonempty cases the norm of the vector on the left of
(2) before passage to the quotient diverges. Consequently $K_I$
is nonzero. A finite contact contains at least four sites and
an infinite contact at least three.

#pagebreak()
= Recovering all linear equations

Let $K_C$ be the sum of the $K_I$ at the contacts of this curve.
For any linear row $v$ annihilating $K_C$, form the meromorphic
expression
$
          A=h^(-3) (sum_i v_i q_i/r_i^3)^2 .
$
In each local frame this is bounded by (2), hence regular.
Under replacement of $Z$ by $c Z$, it acquires the factor
$c^(-3)$. Thus it is a holomorphic section of the pullback of
$cal(O)_(Q)(-3)$. That bundle has negative degree, since the map
to $Q$ is nonconstant. Equivalently, multiply $A$ by the cube
of a linear form vanishing at one image point but not on the
whole image. The result is a holomorphic function on a compact
connected curve and has a zero, so vanishes identically.
This proves $ell in K_C$ everywhere on the affine curve.

Conversely every one-dimensional $K_I$ encountered is in the
linear span of these $ell$. Indeed, normalize the vector in (2)
to unit length and take a subsequential limit. This gives a
nonzero member of $K_I$ and each approximating vector is a
scalar multiple of $ell$. This proves the asserted equality
under the size restrictions in the span theorem.

Any point on a positive-dimensional complex component belongs to
an algebraic curve in it, by taking sections through the point.
The system on the open set $product r_i != 0$ has only finitely
many zero-dimensional components. Thus every lift with a
nonzero test $v ell$ for $v$ annihilating $K$ is complex
isolated, and there are only finitely many such lifts. This
argument imposes no regularity at the point.

The circle and line restrictions here concern subsets of the
given sites. They require no affine spanning assumption. See
also #link("maxwell-contact-curves.typ")[the contact-curve analysis]
for restrictions on the tangents and degrees of projected curves.

#pagebreak()
= Conformal balance

Suppose no three sites are collinear. All the encountered
relations then come from circles. On each circle $norm(p_i)^2$
is an affine function of $p_i$. Thus with
$P_i=(1,p_i,norm(p_i)^2)$ every complex curve has
$
            sum_i q_i P_i / r_i^3=0 . quad (4)
$
Pairing with the squared-distance row gives $sum_i q_i/r_i=0$.
Even without the line hypothesis, (4) holds on curves of zero
potential since the other four coordinates vanish by the span
theorem. The line hypothesis cannot just be erased. Put unit
charges at $(0,0,plus.minus 1)$ and charge $-1/sqrt(2)$ at zero.
The unit circle in the horizontal plane consists of equilibria,
with potential $1/sqrt(2)$.

To see the covariance, put
$
 B(Z,Z')=h w'+w h'-2 y dot y'.
$
A real isometry $T$ of $B$ preserving the positive null sheet
acts on points of the conformal compactification. For sites
and a real position staying finite write $T P_i=t_i P_i'$ and
$T Z=s Z'$, using first coordinate one before and after, with
$t_i,s>0$. Then $r_i'=r_i/sqrt(s t_i)$. Giving the new sites
charges $q_i'=q_i/sqrt(t_i)$ transforms the left side of (4)
into $s^(3/2)$ times its image under $T$. In particular it
remains zero.

There is also a local consequence at an exact four-site contact
$I$. If the whole analytic radial equation of #lg vanishes
identically, it produces a nonconstant curve of lifts. Therefore
$
      sum_(i in.not I) v_i frac(q_i,R_(i)(x_0)^3) =0
$
for every row killing $K$ and zero on $I$, with the specified
outside square roots at the contact. This follows by taking the
limit on the analytic branch. Nonconstant follows already
from $D_4=t^2$ in the local numbering of that equation.

#pagebreak()
= A quantitative test from many rows

Here is a counting theorem for arrays affinely spanning $RR^3$.
Fix $A,C,k>=1$, $0<c<=1$, $0<alpha<=1$. Assume the following.

+ Site norms are at most $C$, and $n^(-A)<=abs(q_i)<=1$.
  Pairwise distances and triangle areas are at least $n^(-A)$.
  At either complex contact $x_0$ of any site triangle,
  *each* $D_(i)(x_0)$ is either zero or has modulus at least
  $n^(-A)$. Any number may be zero.
+ Uniformly for unit representatives $Z$ on $Q$ and $0<u<=1$,
  $
    op("card") {i:abs(g_(i)(Z))<u}
           <= C(n u^alpha + n^(1-alpha)). quad (5)
  $
  The unit norm is Hermitian.
+ Use rows $v_l$ annihilating $K$, each supported on at most
  $k$ labels, with each label in at most $k$ supports, and
  $abs(v_(l i) q_i)<=1$. Write
  $
          chi_l =sum_i v_(l i) a_i/R_i^3 ,
          quad R_i^2=g_(i)(Z)
  $
  at strengths $a$. At a real equilibrium use $a=q$, the positive
  unit representative and positive square roots. Count the roots
  with at least $c n$ rows satisfying $abs(chi_l)>=c$.

*Theorem.* The number of these roots is at most
$
       exp(O_(A,C,k,c,alpha)(n (log log n)^2/(log n))) quad (6)
$
for all sufficiently large $n$. In particular no independence of
the rows or parity condition on their coefficients is needed.
Every counted point has a complex isolated lift by the span
theorem. The condition (5) concerns only the sites.

#pagebreak()
= Bounds uniform on complex solutions

Let $P$ denote a polynomial bound in $n$, with exponents depending
only on the fixed constants and allowed to increase between uses.
Take the full complex system at
$
  1/(2 log n)<=abs(a_i/q_i)<=2 log n,
$
using unit representatives $Z$ and one consistent normalization
$R_i=sqrt(h) r_i$. We claim
$
                abs(chi_l)<=P quad "for every row". quad (7)
$
Here is the quantitative counterpart of (2). Use a sufficiently
small threshold $tau=n^(-D)$ and put
$I={i:abs(g_i)<tau}$. If $I$ is empty the claim is immediate.
Otherwise $norm(V)$ is bounded below by a positive constant.

First suppose $abs(h)$ is below a sufficiently small inverse
power of $n$. Then $norm(y)$ has a constant lower bound and
there are at most two small labels. Indeed three would give
$
  abs(y dot (p_i-p_j)) <= P(tau+abs(h))
$
on the triangle, placing $y$ within $P(tau+abs(h))$ of a
complex multiple of a real unit normal by the area hypothesis.
This contradicts $abs(y dot y)<=abs(h)$ for sufficiently small
thresholds. For a pair the same inner product bound keeps $y$
uniformly away from the complex span of the real difference.
Thus the columns in $I$ together with $V$ have least singular
value at least $1/P$. One can subtract $h W_i$ from $V$ and
$W_i$ from the other column to see this directly.

In the remaining case $abs(h)>=1/P$, work at $x=y/h$ with
$norm(x)<=P$. If $I$ consists of one label, then $x$ cannot
be arbitrarily close to its site. In a ball about that site of
radius one third the minimum separation, the other terms are
bounded by $P$ since the Hermitian distance bound gives
$abs(D_j)>=norm(p_i-p_j)^2 (1-2/3-1/9)$ there.
The lower bound on the single term thus gives
$norm(x-p_i)>=1/P$.

#pagebreak()
= The finite contact estimate

For a pair or triple of small labels use the bilinear Gram
matrix of the columns $x-p_i$. Its entries are
$
             (D_i+D_j-norm(p_i-p_j)^2)/2 .
$
At zero distances the determinant has modulus bounded below by
$1/P$ by separation. The same holds at sufficiently small
distances. All entries have polynomial bounds. This proves
polynomial conditioning for the columns $W_i$ in such a pair
or triple together with $V$, by subtracting $V/h$. The
one-label case follows by the preceding page.

For $abs(I)>=3$, use any triple to locate $x$ within $P tau$
of one of its two contacts. In fact subtracting the distance
equations fixes the projection onto the real triangle plane,
complexified, within $P tau$ of the circumcenter. The square
of the normal coordinate is within $P tau$ of minus the squared
circumradius. The two roots are separated by at least $1/P$.
All remaining labels in $I$ therefore lie exactly on that
circle by the nonzero defect bound. In particular their $W_i$
are in the span of the first three. All thresholds can be
chosen in order, first the one on $abs(h)$ and then $tau$.

Equation (3) holds with $a$ in place of $q$. Subtract the
outside terms, bounded by $P$ after fixing $tau$. By the
conditioning just proved, the sum on $I$ can be written in
the independent columns there with coefficients bounded by $P$.
The change in coefficients is a relation killed by every $v_l$.
Since $abs(v_(l i))<=n^A$, this gives (7).

For physical inputs we also have $g_i>=1/P$ for every label.
Indeed $g_i=norm(x-p_i)^2/norm((1,x,norm(x)^2))$ and the
same single-site estimate applies. For large real $x$ the
ratio is bounded below by an absolute constant.

#pagebreak()
= The detector

Discard empty rows. Write $b=ceil(c n)$ and assume there are
at least $b$ rows. Order the sites by grouping them into cubes
of side $n^(-1/4)$, and form a directed cycle in this order.
Only $O_(C)(n^(3/4))$ edges can cross between cubes.

Put
$
  p=32 frac(log log n,log n),
  quad
  U= product_(i arrow.r j) abs(frac(R_i+R_j,2))^p
     max_(abs(T)=b) product_(l in T) abs(chi_l)^((n p)/(3b)) . quad (8)
$
Here $T$ ranges over subsets of rows. The total degrees cancel
under common rescaling of the radicals, so on a holomorphic
branch we may simply use the affine $r_i$. This makes $U$
continuous and plurisubharmonic. Indeed it is a finite maximum
of products of positive powers of moduli of holomorphic functions.

At a counted real root the second factor is at least $c^(n p/3)$.
The first factor is at least $(product_i R_i)^p$ by the
arithmetic-geometric mean inequality. For any fixed $D'>0$,
(5) gives
$
 sum_i log^+ frac(1,max(abs(g_i),n^(-D')))
   <= integral_0^(D' log n) C (n exp(-alpha s)+n^(1-alpha)) dif s
   = O(n). quad (9)
$
Here $log^+ u=max(log u,0)$ for $u>0$.
Using the physical lower bound just proved gives
$
                   U >= exp(-O(n p)) . quad (10)
$
The inverse-cube rows allow the numerators in (8) to stand on
their own. In particular they create no negative powers of a
radical that tends to zero at a complex contact.

#pagebreak()
= The cost under sign flips

For any complex lift as above, choose $D'$ sufficiently large
depending on (7). Then
$
 abs(chi_l) <= 2 k log n
    max_(i in "supp"(v_l))
       max(abs(g_i),n^(-D'))^(-3/2) .
$
Indeed (7) takes care of any row meeting the truncation and the
triangle inequality suffices otherwise. By bounded overlap and
(9), the second factor in (8) is at most
$exp(O(n p log log n))$, uniformly in the chosen subset.
It is unchanged by simultaneous sign flips
$
                 (a_i,r_i) mapsto (sigma_i a_i,sigma_i r_i)
$
for independent $sigma_i in {1,-1}$.

For an edge in one cube we have
$
     abs((R_i-R_j)(R_i+R_j))=abs(g_i-g_j)<=C' n^(-1/4) .
$
Thus one relative sign gives a factor before the power $p$
at most $C'' n^(-1/8)$, while both signs give at most $C''$
on any edge. Relative signs on the cycle are independent
uniform signs conditioned on product one, costing at most two
in an upper bound on a nonnegative average. Writing
$r=O_(C)(n^(3/4))$ for the number of inter-cube edges, the
average of the first factor is at most
$
   2 (C'')^(n p)
      ((1+n^(-p/8))/2)^(n-r) .
$
As $n^(-p/8)=(log n)^(-4)$, the whole average satisfies
$
        av_sigma U(sigma a,x,sigma r_"rad")
          <= 2^(-n) exp(O(n (log log n)^2/(log n))). quad (11)
$
Here $r_"rad"$ denotes the array of radii. Neither this estimate
nor (7) requires any lower bound on a nonzero *strength
resonance* at a contact.

#pagebreak()
= Generic fibers at the fixed sites

Regard $a$ as complex parameters. The distance cover off the
divisors is smooth of dimension three, since all roots there
are nonzero. At every position the columns $(x-p_i)/r_i^3$
span $CC^3$ because the sites affinely span real space.
Hence the total incidence, cut out on the cover by (1) with
$a$ in place of $q$, is smooth of dimension $n$. There is a
nonempty Zariski open set of strengths on which all lifts
form a finite covering by simple solutions, possibly empty.
Indeed on each dominant irreducible component the projection
is generically finite and separable. After shrinking the target
it is finite étale, by clearing denominators in the integral
equations for affine generators and removing the critical values.
Discard the closures of the nondominant images. Intersect with
all sign translates of the resulting open set.

The number of lifts on this open set is at most
$
           2^n (1+9n+27 binom(n,2)+27 binom(n,3)).
$
To see this, use $u_i=1/r_i$. The $n$ equations $u_i^2 D_i=1$
have bidegree at most $(2,2)$, and the three field equations
have bidegree at most $(1,3)$ in the two blocks $x,u$.
The displayed bound is the coefficient of $X^3 Y^n$ in
$(2X+2Y)^n (X+3Y)^3$ by multihomogeneous Bézout. Equivalently
see #link("../proofs/Max/Hypotheses/PolyMax/Annulus/Degree.lean")[the complex count in Lean].

Let $T(a)$ sum (8) over the simple lifts. This is continuous
and separately subharmonic on the open set. Sign flips
identify whole fibers. Thus (11) bounds the independent sign
average of $T$ by the right side of (6), throughout the
indicated strength range.

#pagebreak()
= Passing to the initial input

For clarity we recall the comparison from the #ann. On
$1/R<=abs(z)<=R$ suppose a continuous nonnegative subharmonic
test $f$ satisfies $(f(z)+f(-z))/2<=M$, allowing finitely many
punctures off $1,-1$. Then
$
                    f(1)<=(1+4/(R+1))M .
$
On the right half-annulus majorize the mean of $f(z)$ and
$f(overline(z))$ by
$
         M op("Re") (1+frac(2z,R+z)+frac(2,1+R z)).
$
On the circular edges this is at least $2M$ and on the
imaginary edges it is at least $M$. To handle punctures include
their conjugates and negatives. Add arbitrarily small positive
multiples of $log(abs(z-z_0)/(3R))$ on the subharmonic side
and use $f<=2M$ off the punctures. The maximum principle and
passage to zero prove the claim.

Take any good input within relative error $1/2$ of the real
array $q$. Apply this comparison with $R=log n$ to the sign
average of the trace, removing the signs one coordinate at a
time and fixing each such coordinate at the good input.
Every line in use through a good point has only finitely many
punctures, since the good set is Zariski open. The total cost
is at most $exp(4n/(log n))$.

Finally each counted physical lift at $q$ is complex isolated.
A small perturbation of the strengths has at least one lift
near it, by positivity and conservation of the local
multiplicity of an isolated holomorphic zero. One may use
the three spatial equations after local analytic choice of
the radicals. Choose disjoint neighborhoods of the finitely
many counted lifts and take good inputs tending to $q$.
Continuity and (10) now give (6). This step does not require
the perturbed lifts to be real.

#pagebreak()
= Three overlapping families of circles

Here is an application to the example at the end of #masks.
Take $n=3m$. For $u_1,u_2,u_3$ the three vertices of an
equilateral triangle on the horizontal unit circle centered at
zero, take sites
$
           p_(l a)=(s_l u_a,z_l), quad
           1<=l<=m, quad a in {1,2,3}.
$
The radii $s_l>0$ and heights $z_l$ are real, with heights
distinct. We suppose no three sites collinear and that the
*only* four-site circles are the intended ones
$
                (l a,l b,j a,j b), quad l!=j, quad a!=b . quad (12)
$
These are always circles, since the two parallel sides have
a common perpendicular bisector in their plane. No circle
contains five sites under this assumption.

Every affine relation on (12) is a multiple of the one with
entries
$
              s_j, -s_j, -s_l, s_l
$
in the indicated order. Thus each of the $m$ rows adding the
three weights of one level annihilates $K$. On a complex
equilibrium curve we would have
$
               sum_(a=1)^3 q_(l a)/r_(l a)^3=0
               quad "on every level". quad (13)
$
Assume from now on that $abs(q_(l a))=Q_l>0$ depends only on
the level. Equation (13) is independent of the choices of
signs in the following useful sense. At a contact of a
*different* two levels the two equal square distances on this
level leave just three possible ratios for the third one.

#pagebreak()
= No complex curve for fifteen or more levels

A nonconstant complex curve of lifts encounters a contact,
since each $g_i$ restricts to a nonzero section of positive
degree and therefore has a zero. There is no contact at
infinity since no three sites are collinear. Let the finite
contact involve levels $l,j$ and vertices $a,b$. Let $d$ denote
the third vertex.

At the contact $x_0=(y,w)$, with $y$ horizontal, we have
$y dot u_a=y dot u_b=:T$ and $y dot u_d=-2T$. On every other
level $k$ the squared distances are nonzero, with values
$
        D_(k a)=D_(k b)=A_k-2 s_k T,
        quad D_(k d)=A_k+4 s_k T ,
$
where $A_k=x_0 dot x_0 + s_k^2+z_k^2-2 w z_k$.
The first two terms of (13) have equal squares. They cannot
cancel each other since the third is nonzero. Squaring the
equality with the third gives
$
             D_(k d) / D_(k a) in {rho:rho^3=1/4} .
$
Fix one such $rho$. Then all the corresponding levels satisfy
$
     s_k^2+z_k^2 -2 w z_k + x_0 dot x_0
               + frac(4+2rho, 1-rho) T s_k=0 .
$
Taking real parts gives a circle equation in the real
$(s,z)$ plane. Five such levels would give five concyclic
sites on the same vertical plane by choosing vertex $a$ in
each. Thus $m-2<=12$.

For $m>=15$ this proves finiteness of the entire complex
system, without a quantitative margin. In particular none of
the radial equations at these exact contacts can vanish
identically. This conclusion alone supplies no uniform
estimate on its first substantial Taylor coefficient.

#pagebreak()
= Quantitative count on a spread of levels

Suppose the parameters lie in $[1,2]^2$ with pairwise
separation at least $c_0 / sqrt(m)$ for some fixed $c_0>0$.
Assume also the first condition of the counting theorem,
including polynomial bounds on the $Q_l$ after normalization,
and retain the exact incidences of (12). We claim (6) for the
whole real equilibrium set, with constants depending only on
$c_0$ and the margins. All signs may be chosen independently.

We record a simple estimate on this square. Suppose polynomials
$P(s,z)$ of degree at most $d>=1$ have coefficients uniformly
bounded above and at least one coefficient bounded away from
zero in modulus. For $0<u<=1$, the number of parameters with
$abs(P(s_l,z_l))<u$ is at most
$
                  O(m u^(1/(2d))+m^(1-1/(4d))). quad (14)
$
Indeed in one variable on a fixed bounded interval, a sublevel
set of length $b>0$ contains $d+1$ points mutually separated by
at least $b/(3(d+1))$, by successive selection. Lagrange
interpolation there bounds all coefficients by $O_(d)(u b^(-d))$.
Apply this first to a coefficient polynomial in $s$ at threshold
$sqrt(u)$ and then in $z$ at threshold $u$ when that coefficient
has size at least $sqrt(u)$. This bounds the area by
$O(u^(1/(2d)))$ on $[0,3]^2$. Use disjoint disks of radius
$c'/sqrt(m)$ about the parameters, for $c'>0$ small. The
gradient bound allows the threshold to increase by
$O(1/sqrt(m))$ on each disk. Division by the disk area proves
(14), with the trivial bound if the increased threshold exceeds
one.

#pagebreak()
= Real lower bounds independently of all signs

For a unit representative $Z=(h,y,w)$ put
$
   G_(a)(s,z)=w-2s u_a dot y_"hor"-2z y_3 + h(s^2+z^2).
$
None is identically zero. Otherwise $h=w=0$ and $y$ is a
complex multiple of one real normal. It is null and so zero,
impossible. Compactness supplies the coefficient bounds for
(14), which proves (5).

Now take $Z$ real on the positive null sheet. Introduce
formal radicals $t_a^2=G_a$ and the polynomial
$
 E(s,z)=product_(sigma in {1,-1}^3)
      ( sum_(a=1)^3 sigma_a product_(b!=a) t_b^3 ).
$
Flipping a radical permutes the factors by changing the two
corresponding signs. The product is therefore a polynomial in
the $G_a$, of bounded degree. At $s=0$ all three $G_a$ agree.
Their common value is a nonzero polynomial in $z$, since a
real null vector with $h=w=0$ must be zero. No sum of three
unit signs vanishes. Consequently $E$ is not the zero
polynomial for any such $Z$. Again compactness gives uniform
coefficient bounds.

By (14), at least half the levels have $abs(E(s_l,z_l))>=c'$
for a fixed sufficiently small $c'>0$ and all large $n$.
Since every factor is bounded above, each is then bounded
below in modulus. At a physical input take the row adding
the level with common coefficient $1/Q_l$. Its $chi_l$ is one
of those factors divided by $product_a t_a^3$ for positive
$t_a$, so has a constant lower bound in modulus. These rows
have disjoint supports and $abs(v_(l i)q_i)=1$ there.
The sites affinely span space by two levels. This proves all
requirements for (6).

#pagebreak()
= Explicit scope of the example

Such stacks exist at every sufficiently large size $3m$.
Choose $m$ well-separated little squares inside $[1,2]^2$,
with side and mutual separation comparable to $1/sqrt(m)$,
using a $ceil(sqrt(m))$ by $ceil(sqrt(m))$ grid.
Take distinct rational radii in the corresponding first
intervals and choose rational heights in the second intervals,
all on a common mesh of step $m^(-8)$.

At insertion of a level exclude old heights and the finitely
many heights where a new vertex lies on a line through two
old sites or a circle through three old sites. There are
$O(m^3)$ such conditions, each excluding at most two values
since the vertical line has a new horizontal projection.
A pair of new sites cannot be collinear with an old one.
Three new sites lie on a horizontal circle disjoint from all
older levels. Two pairs at different levels require parallel
directions to be coplanar, and hence have the same pair of
vertex labels. One must also avoid a circle with two new
sites and two older sites from *different* levels. Their
joining line is not horizontal. Coplanarity with the new
pair requires intersection with the new horizontal line.
As its height varies this excludes at most one value unless
the entire old line lies in the vertical plane swept out by
the new line. That last case cannot occur because the
horizontal projection of an old vertex onto the normal
$u_d$ of the new edge has value $s_k$ or $-s_k/2$,
never $-s_l/2$ at the new radius. There is ample room on
the mesh for these additional exclusions.

Squared site distances are rational of polynomial height since
$u_a dot u_b=-1/2$ for $a!=b$. So too are squared areas and
$abs(D_(i)(x_0))^2$ for each triangle contact. Indeed the
circumcenter is computed by a two-by-two Gram system and
the last expression uses only squared distances to the center,
the squared circumradius and squared height over the plane.
All required nonzero margins follow.

#pagebreak()
= Comparison with equal loads

Every quartet (12) passes the necessary quadratic cancellation
for an equilibrium curve. In the notation of #lg the four
entries in the affine dependence, multiplied by the squared
charges, cancel in pairs after real cube roots. This is one
of the choices in that test.

In contrast to (13), consider using only integer rows with
the same total on each of (12), as in #masks.
Any difference $v$ of two such rows satisfies
$
         (v_(l a)+v_(l b))+(v_(j a)+v_(j b))=0
$
for each pair of distinct levels and each pair of vertices.
With three or more levels every pair sum on every level must
then vanish. All three entries are therefore zero. There are
no two different rows satisfying those equalities, even over
the reals. This is a limitation of that particular test on the
full list of quadratic resonances.

By using the actual affine dependences, the inverse-cube rows
here retain a linear number of separate tests and give (6).
The argument requires the stated spread and quantitative
control of the nonzero defects. Very small perturbations of
exact circles can destroy the common linear equations used
in (7). Neither the qualitative span theorem nor the example
gives uniform control for those perturbed inputs.
