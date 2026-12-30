#set document(title: "Tilted cuts and exceptional potentials for signed Coulomb equilibria")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let pot = link("maxwell-potential-cuts.typ")[potential cut]
#let lc = link("maxwell-logarithmic-contacts.typ")[logarithmic correction]
#let orth = link("maxwell-orthant.typ")[orthant estimate]
#let split = link("maxwell-splitting.typ")[one-site splitting argument]
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let kps = link("https://arxiv.org/pdf/math/9911094#page=12")[affine Bézout]
#let fin = link("https://stacks.math.columbia.edu/tag/02NV")[generic finiteness]
#let av = math.op("Avg")
#let grad = math.nabla
#let card = math.op("card")
#let re = math.op("Re")
#let im = math.op("Im")
#let ii = math.upright("i")
#let bad = math.cal("B")
#let ee = math.cal("E")

= Tilted cuts at four-site contacts

Let $p_i$ be $n$ distinct sites in the unit ball of $RR^3$,
and $q_i$ nonzero real strengths of either sign. We study
isolated zeros of the field away from the sites,
$
 V(x)=sum_i frac(q_i,norm(x-p_i)), quad
 F(x)=sum_i frac(q_(i)(x-p_i),norm(x-p_i)^3) .
$
For a quartet on a circle, the complex squared distances
to all four sites vanish together at two points. At either
point the *other* charges still have a potential, with
choices of complex signs. We also use these exterior
potentials for very nearly concyclic quartets.

*Result in brief.* Assume inverse polynomial lower bounds on
absolute strengths, separations, triangle areas and the
departure of five sites from a circle, as specified below.
There is no four-site margin or restriction on quadruple
resonances. Outside disks of radius $exp(-n^A)$ about a list
of exterior potentials the count is bounded by
$
                    exp(O(n^(2/3) log n)) .
$
Here $A>0$ can be any fixed constant. The list obeys the
same bound. On sites carried by a bounded number of
rational curves of bounded degree, both bounds become
polynomial.

This gives a polynomial bound for each signing, for example, on
planar parabolic arrays with linearly many exact concyclic
quartets and just one other site inside each of their circles.
We give the margins and examples below. The argument is on
paper. For general arrays even under the five-site hypothesis
it leaves open the number inside the exceptional disks.
The current #orth for unrestricted inputs gives
$O(2^n n^(5/2)(1+log n))$.

#pagebreak()
= Precise theorem

Take $n>=5$, $H>=log(n+2)$. Assume
+ $exp(-H)<=abs(q_i)<=1$,
+ pair distances and double triangle areas at least $exp(-H)$,
+ in every five columns $(1,p_i,norm(p_i)^2)$ some four by
  four minor of modulus at least $exp(-H)$.

Use the bilinear dot product on $CC^3$, with Hermitian norms,
and put $Q_(i)(x)=(x-p_i) dot (x-p_i)$. Let $kappa>=1$ be
a crossing bound for a cyclic ordering. At most $kappa$
edges have just one endpoint in
$
               {i:abs(Q_(i)(x))<=s}
              quad (x in CC^3, s>=0).
$
An ordering with $kappa=O(n^(2/3))$ exists by the low-crossing
result of the #ann, also in
#link(pm+"Annulus/Ordering.lean")[Lean]. These are degree-four
ranges on real sites. For boundedly many rational curves of
bounded degree, concatenate the lists in parameter order.
After squaring and clearing denominators each test has
bounded degree, so $kappa$ is bounded.

*Theorem.* There is a list $bad$ of exterior potentials
with $card bad<=exp(C kappa H)$ such that for every $L>=1$
the number of isolated equilibria with
$
          abs(V(x)-w)>=exp(-L) quad (w in bad)
$
is at most
$
                      exp(C kappa H) (1+L)^C .                 quad (1)
$
All constants are absolute. The count and list are for
one signing at a time. The geometric selection of exterior
radicals for the list will be independent of the signing.
Their potential values use the signed strengths.


#pagebreak()
= What is on the list?

Order each quartet by label, writing it locally as
$1,2,3,4$. At either common zero $x_0$ of the first
three squared distances put
$
  x_0=b plus.minus ii R u, quad Delta=Q_(4)(x_0).
$
Here $b,R$ and $u$ are the circumcenter, radius and a
real unit normal of the triangle. These formulas follow by
subtraction of the squared distances. We use only quartets
with $abs(Delta)<=exp(-C_0 H)$, for an absolute sufficiently
large $C_0$. In particular all exterior distances are
nonzero there, as proved below. The entries on the list
are drawn from
$
         V_* = sum_(l " exterior") frac(q_l,r_l^0),
           quad (r_l^0)^2=Q_(l)(x_0) .                       quad (2)
$
The exterior choices in (2) range over selected sign tuples.
The ordering permits a short list even when the unrestricted
number of such choices is exponential. We specify the
selection later.

Only exterior values near the real line can matter.
For example suppose every tested quartet is planar with
the whole array, and exactly one exterior label is strictly
inside the circle through its first three. Then exactly one
exterior squared distance is negative at each center, the
others positive. The imaginary part of (2) has absolute
value at least $exp(-C H)$ since the radius is at most
$exp(C H)$. In this case (1) with $L=C' H$ bounds *all*
the equilibria being counted. We can even allow sufficiently
small motions out of the plane by continuity, permitting
a larger $H$ and retaining a margin for the list.

#pagebreak()
= Simultaneously resonant examples

Take $n=5m$ sites on $(t,t^2,0)$, $abs(t)<=1/2$. Make
$m$ groups. In each choose
$
                 u<v<0<w<z, quad u+v+w+z=0 ,
$
with one more parameter in $(u,v)$. Arrange all the
intervals $(u,v)$ and $(w,z)$ disjoint with inverse
polynomial gaps, including gaps to endpoints for the
inserted parameters. This is possible by starting with
short intervals in $(-2/5,-1/5)$, their reflections and
their negative-side midpoints. Use lengths and gaps of
order $1/m$.

We can make every other four-term sum of distinct parameters
nonzero, with a common
denominator of polynomial size.
Indeed take rational initial centers and lengths on a grid
of denominator $O(m)$, and jitter $u,v,w$ and the fifth
parameter independently on a finer rational grid of
polynomial denominator in intervals of length $c/m$.
Set $z=-u-v-w$. Take $c>0$ sufficiently small. Any
other four-term sum is a nontrivial affine form in the
free variables, since the only defining homogeneous
relations are the disjoint four-term sums. More than
$n^4$ choices in each interval suffice by the union bound.

For the parabola, $Q_(t)(x_0)$ as a polynomial of the
parameter is monic quartic with zero cubic term.
At a contact of a prescribed quartet it is exactly
$
                  (t-u)(t-v)(t-w)(t-z).
$
This proves the one-interior-label property and also
excludes all unintended quartets at an inverse polynomial
scale, by the formula for the fourth root after any three.
Triangle areas are bounded below by the Vandermonde
formula. For any five parameters, the evaluations of
$1,t,t^2,t^4$ have rank four. Rational denominators give
the required minor bound. Hence $H=C log n$ suffices,
with $C$ allowed to account for strength margins too.

#pagebreak()
= Comparison with earlier arguments

At any of the prescribed contacts write $u_i=x_0-p_i$ and
take the real affine relation $sum_(i=1)^4 C_i u_i=0$
normalized by $C_4=1$. This is the affine dependence
of the four planar sites. The entries and their reciprocals
have polynomial size, by triangle areas. Set
$abs(q_i)$ proportional to $abs(C_i)$ in each quartet,
normalizing the largest magnitude there to one. We then have
$
   1+sum_(i=1)^3 C_i omega_i^2=0
    quad "for the real roots" quad
   omega_i^3=frac(q_i,q_4 C_i).
$
Indeed $omega_i^2=1$ and $sum_i C_i=0$. Thus the
leading nonresonance test of the #lc fails on all
$m$ quartets for every signing. We claim no failure
of its higher coefficient tests. Here every choice of
magnitudes within the stated margins works.

We use the idea of the #pot, counting the physical roots
on a complex curve cut at prescribed potential $V$.
Instead of requiring a lower bound on $abs(V)$ we use
a potential $U$ with independently tilted coefficients
and a linear term. On the curve, $d V=lambda d U$.
The tilt has three uses.

+ Its linear part eliminates contact poles at spatial
  infinity on bounded potential bands.
+ Its independent coefficients force a fixed number of
  scalar tests near each four-site contact. This permits
  the #lc on ordinary cuts.
+ At the given strengths a missing annulus in the contact
  coordinate separates all the lifts that pay for the
  logarithm. Away from the list (2) the annulus has a
  controlled scale even through quadruple resonance.


#pagebreak()
= Polynomial costs and the curve

Use the conventions
$
             P=exp(O(H)), quad ee=exp(O(kappa H)).
$
These indicate upper bounds, with absolute exponents
allowed to increase. The reciprocal convention denotes a
lower bound or a suitably small scale. Fixed powers and
polynomial factors in $n$ are absorbed. We may take $n$
large since bounded $n$ is covered by the unrestricted
bound. We allow sufficiently small perturbations of the
data throughout, retaining the margins up to a factor two
and allowing $norm(p_i),abs(q_i)<=2$. We detail the
passage to the original data later.

Use variable strengths $a_i$ with
$frac(abs(q_i),2n)<=abs(a_i)<=2n abs(q_i)$.
With all $r_i^2=Q_(i)(x)!=0$, write
$
 V=sum_i frac(a_i,r_i), quad
 F=sum_i frac(a_(i)(x-p_i),r_i^3), \
 U=sum_i frac(c_i a_i,r_i)-e dot x, quad
 D=sum_i frac(c_i a_(i)(x-p_i),r_i^3)+e.
$
We use bounded complex scalars $c_i$ separated by at
least $1/P$, and a bounded complex vector $e$. Their
choices will be specified independently of $a$, with
the $c_i$ allowed to depend on the given $q$.

Use the equations and differential identity
$
         F=lambda D, quad d V=lambda d U                       quad (3)
$
with strengths fixed for the differential. They follow
from $d V=-F dot d x$ and $d U=-D dot d x$.
At a regular physical root for $q$, with derivative
$J=D_x F$, the local curve is smooth with parameter
$lambda$ and
$
                  frac(d U,d lambda)(0)=-D^top J^(-1) D .
$
For every finite selection of these roots this is nonzero
for generic $e$, since $J$ is symmetric and invertible.
Thus $V$ is nonconstant on each such branch.

#pagebreak()
= Algebraic qualifications

Take generic sites spanning affine three-space with no
four coplanar, in particular $Delta!=0$. To justify the
use of ordinary cuts $V=v$, consider $(e,a,v)$ as outputs.
The radical graph over $x$ has dimension three, with
the local coordinates $x$. At $lambda!=0$ solve (3) for
$e$, then solve for $v$. This gives dimension $n+4$,
the number of output coordinates. At $lambda=0$ the
condition $F=0$ has rank three in $a$ since the vectors
$x-p_i$ span. That part has dimension $n+3$.

Thus off a proper algebraic exceptional set the fibers
are finite and vary as complete lists of distinct simple
holomorphic branches. Indeed discard lower-dimensional
images and closures of images of nondominant components.
On the remaining smooth incidence use #fin, separability
and a primitive element, discarding discriminants and
denominators. We enlarge the exception by all sign
changes of $a$. Good points on a given coordinate line
then have only finitely many exceptions on that line.
Simultaneous sign changes of $a_i,r_i$ preserve all the
equations.

Take generic real $q$, then generic complex $e$, so there
are only finitely many excluded $v$ at $(e,q)$.
For this step $c$ may first be fixed and the given
strengths moved arbitrarily little within all strict
reserves of the later quantitative tests. The choices
and their order are summarized at the end.

At these fixed $q,e$ work on the compact normalizations
of the components of (3) on which $V$ is nonconstant.
They are curves by the general cut. All coordinates are
meromorphic. At ordinary $v$ each preimage there corresponds
to one of the simple affine lifts, after discarding the
finitely many additional values of ends if necessary.
Only this almost-everywhere assertion about the curves
is needed for integrating in $v$.

#pagebreak()
= Degree costs and real scales

The number of solutions at each ordinary cut is at
most $2^n n^C$ by #kps. The radical equations give
$n$ quadratics. Clearing denominators in (3) and
$V=v$ gives four equations of degree $O(n)$. The same
degree bound works for the sum of degrees of the curve
components in coordinates including $U,V$, adding their
defining equations but keeping $V$ variable. We take
closures of affine components meeting the open set.
It follows that the plane images in $(V,U)$ have a
squarefree equation of degree at most $2^n n^C$ in
total. Indeed intersect each distinct image with a
generic line and pull back. Counting on the graph
suffices also for multiple covers.

The same reasoning will apply to the image of the
three-dimensional radical graph in four coordinates
$
                  (V,D-e)
$
at fixed $q,c$. Its dimension is at most three. There
is a nonzero polynomial of degree at most $2^n n^C$
vanishing on it. To see this for components of smaller
dimension use a generic linear projection to one more
than their dimension and pull back the image equation.
The degree bound for projection follows by pulling back
generic linear slices and cutting any remaining fiber
dimension by additional generic hyperplanes.

At real roots with positive distances, every distance
is at least $1/P$. Indeed if $x$ is closer than half
the separation to $p_i$, the field there from all
other sites has size at most $P$, giving
$frac(abs(q_i),norm(x-p_i)^2)<=P$. The potential is therefore
bounded by $P$. Fix $R=P$ so that each selected physical
root has $abs(V)<R/2$, and work on $abs(v)<=2R$.


#pagebreak()
= Excluding poles at spatial infinity

Normalize the spatial coordinates by
$
  (h,y,w)=frac((1,x,x dot x),norm((1,x,x dot x))), \
  g_i=h Q_(i)(x)=w-2p_i dot y+h norm(p_i)^2, quad
  d=min_i abs(g_i) .
$
Here $h>0$, $y dot y=h w$. We prove that for
sufficiently small $h<=1/P$ every solution in (3)
has $d>=1/P$.

Choose a real unit $e_0$ making sine of angle at least
$1/P$ with every chord. This follows by excluding small
spherical caps around the two directions of each chord.
Allow $e$ to vary in a complex ball of radius $1/P$
about $e_0$, sufficiently small in the estimates below.
Normalize $(1,lambda)$ by a common multiplier so
that $(u,l)$ has maximum modulus one. Then
$
     sqrt(h) sum_i L_i Y_i=l e, quad
     Y_i=y-h p_i, quad L_i=frac((u-l c_i)a_i,(sqrt(h)r_i)^3).
                                                               quad (4)
$
Suppose at least one $abs(g_i)$ is below a small
threshold $1/P$. Then $norm(y)$ is bounded below,
and since $abs(y dot y)<=h$, its real and imaginary
parts are uniformly independent. For two labels below
threshold, their chord has scalar product with $y$ of
modulus at most $O(h+abs(g_i)+abs(g_j))$, by subtraction.
Three such labels are impossible. Indeed their two unit
chords from one vertex would be close to the normal
line of the real and imaginary parts with error smaller
than permitted by the triangle area bound. Here both the
threshold and the bound on $h$ are taken sufficiently
small using the prior separation and area bounds.

#pagebreak()
= Projecting the force

For two labels $i,j$ below threshold we have
$
  abs(det(Y_i,Y_j,e))
     = h abs(det(Y_i,p_j-p_i,e))>=h/P .
$
Indeed the unit chord is very close to the real normal
line just found, while $e_0$ has a transverse component
of length at least $1/P$. Its cross product with the
unit chord has scalar product with $y$ of modulus at
least $1/P$, by the independence of the real and imaginary
parts. This persists for the chosen $e$ and $Y_i$.
Every determinant of this kind is at most $O(h)$.
Take determinants in (4) with $Y_j,e$ and with $Y_i,e$.
All other $L_k$ are bounded by $P$, hence so are
$L_i,L_j$. In the one-label case just project off the
complex line of $e$. The norm of the projection of $Y_i$
is bounded below since $e$ is close to real.

Equation (4) now gives $abs(l)<=P sqrt(h)$, so all
$abs(u-l c_i)$ are bounded below by a constant. The
bound on the $L_i$ gives $d>=1/P$. This proves the
claim. In this region we also have
$
                   abs(V)<=P sqrt(h), quad norm(F)<=P .
                                                               quad (5)
$
The first estimate is immediate from $g_i$ and the
second uses $x-p_i=Y_i/h$.

Thus whenever $d$ is sufficiently small we may use the
finite chart with $h>=1/P$, $norm(x)<=P$. We next impose
the potential cut $V=v$. This additional equation will
keep a *single* very small distance from exploiting
the vanishing of an effective coefficient $u-l c_i$.

#pagebreak()
= Four comparable distances

In the finite chart write $s_i=abs(Q_(i)(x))$ and
order the moduli temporarily as $s_1<=s_2<=dots$.
We claim that for small enough $d$,
$
                       s_4 <= P s_1 .                          quad (6)
$
Indeed $s_2<=P s_1$ by $V=v$, the strength bounds
and $abs(v)<=2R$. For two or three sufficiently small
entries the vectors $x-p_i$ of these labels have least
singular value at least $1/P$. Their bilinear Gram
entries are
$
                 frac(Q_i+Q_j-norm(p_i-p_j)^2,2).
$
Setting the $Q$'s to zero gives a determinant bounded
away from zero by $1/P$ for both sizes, by separation.
The entries and the vectors themselves have size at
most $P$, giving the singular value assertion also after
the small errors.

At most one of the factors $u-l c_i$ can be smaller
than $1/P$ since the $c_i$ are bounded and separated.
Among the first two terms in the finite field equation
$
         sum_i frac((u-l c_i)a_i,r_i^3)(x-p_i)=l e
$
there is therefore a coefficient of modulus at least
$s_1^(-3/2)/P$. If only two squared distances are below
threshold, this contradicts the two-column bound. With
at least three use the first three columns, bounding the
residual by $P s_4^(-3/2)$. This proves (6).

The triangle formulas for $x_0$ now give, returning to
label order on this quartet,
$
           norm(x-x_0)<=P d, quad abs(Delta)<=P d.             quad (7)
$
Indeed subtraction fixes the two tangential coordinates
up to $P d$ by the area bound, and the normal coordinate
has square $-R_0^2+O(P d)$, where $R_0$ is the triangle
radius with $1/P<=R_0<=P$.

#pagebreak()
= No fifth entry

For every quartet with $abs(Delta)<=exp(-C_0 H)$
the columns $u_i=x_0-p_i$ have every three-column
determinant at least $1/P$ in modulus, by the same Gram
calculation. All exterior squared distances at $x_0$
have modulus at least $1/P$. In fact a small $Q_i$
there puts the real site within $P abs(Q_i)$ of the
circle through the first three by taking the real and
imaginary parts. If five sites were sufficiently near,
the five lifted columns would be close to a space of
dimension at most three. On a circle both $p$ and
$norm(p)^2$ are affine functions of two planar
coordinates. This contradicts the minor bound by
multilinearity. The constants determining $C_0$ use
only the input bounds.

It follows that the quartet and choice of center in (7)
are unique and locally constant for sufficiently small $d$.
Physical lifts lie outside this region because
$norm(im x_0)>=1/P$. All four $abs(u-l c_i)$ of this
quartet are at least $1/P$. Otherwise solve the field
equation using the *other* three columns, their inverse
bound and (6). Their coefficients, multiplied by
$s_1^(3/2)$, would all be small, contrary to separation
of the tilts. Exterior terms are bounded by $P$.

Write $C_4=1$ and solve $sum_(i=1)^4 C_i u_i=0$, so
$C_i$ and their inverses have size at most $P$. For
this quartet put
$
             z=frac(l,u-l c_4), quad d_i=c_4-c_i.
$
Here $d_i$ denotes a difference of tilts.
On the four small entries
$
       frac(u-l c_i,u-l c_4)=1+d_i z, quad
       abs(z)<=P, quad abs(1+d_i z)>=1/P.                     quad (8)
$


#pagebreak()
= Equations over the tilt coordinate

Fix such a center, a choice of the exterior square roots
$r_l^0$ there and any allowed strengths $a$. Take the
inverse chart $M$ of $x mapsto (Q_1,Q_2,Q_3)$ at $x_0$.
It and the exterior square roots $r_(l)(x)$ are holomorphic
on balls of radius $1/P$ with derivatives bounded by $P$.
For the inverse chart this follows from the determinant
bound by contracting with the inverse initial derivative.
Use
$
    r_4=t, quad r_i=t w_i " for " i<=3, quad w_4=1, \
    x=M(t^2 w_1^2,t^2 w_2^2,t^2 w_3^2).
$
After multiplying by $t^3$ and dividing by $u-l c_4$,
the vector equation is
$
  sum_(i=1)^4 frac(a_(i)(1+d_i z),w_i^3) (x-p_i)
      +t^3 (sum_(l " exterior") frac(a_(l)(1+d_l z),r_l^3)
                         (x-p_l)-z e)=0.                     quad (9)
$
At $t=0$ take all choices, with $omega_4=1$, of
$
               omega_i^3=frac(a_(i)(1+d_i z),a_4 C_i)
                     quad (i<=3).
$
These form an unramified cover of degree 27 on the
finite $z$-plane away from the three factors' zeros.
On regions as in (8), enlarged as needed by fixed powers
of $P$, every list has a unique nearby continuation
$
                  w_i=omega_i+O(P abs(t)^2).
$
Indeed the derivative columns in (9) at zero are
$-3 a_(i)(1+d_i z) frac(u_i,omega_i^4)$, with inverse bounded
by $P$. Second derivatives have the same kind of bound
on balls of radius $1/P$. The contraction argument gives
holomorphic solutions on the cover for $abs(t)<=1/P$.

#pagebreak()
= A fixed number of factors

Put
$
   A=1+sum_(i=1)^3 C_i omega_i^2, quad
   B=a_4+sum_(i=1)^3 frac(a_i,omega_i), quad
   C=sum_(i=1)^3 frac(d_i a_i,omega_i).
$
On the cover these satisfy
$
           a_4 A=B+z C, quad a_4 A'=frac(2 C,3).            quad (10)
$
Here the prime is in $z$. The remaining scalar equations
at the cut $v$ are $R=S=0$, where
$
   R &= Q_(4)(x)-t^2=Delta-t^2 A+O(P abs(t)^4), \
   S &= sum_(i=1)^4 frac(a_i,w_i)
                 +t (sum_(l " exterior") frac(a_l,r_l)-v) \
     &= B+t(V_*-v)+O(P abs(t)^2).                             quad (11)
$
We use (2) with $a$ at this stage. The first expansion
uses $D(Q_4 compose M)(0)=-(C_1,C_2,C_3)$.
The notation $R$ in (11) denotes a radial equation,
separate from the earlier band radius.

Every lift with sufficiently small $d$ occurs in this
description. Indeed (6) bounds $w_i$ and their inverses
by $P$, and (9) then gives
$
           frac(a_(i)(1+d_i z),w_i^3)=a_4 C_i+O(P abs(t)^2)
$
by solving with the center columns. This puts the lift
in exactly one uniqueness ball. Conversely for $t!=0$
the two scalar equations and (9) determine a lift in
projective multiplier coordinates $[u:l]$. We explain
below how to exclude the extra value $u=0$ on
ordinary cuts.

#pagebreak()
= The norm of the potential equation

Write $N_(B)(z)$ for the product of the 27 values of $B$
over the lists at $z$, multiplied by
$
                     J(z)=product_(i=1)^3 (1+d_i z)^9 .
$
It is a polynomial of degree 27. Indeed each zero of
a factor $1+d_i z$ produces at most order nine in the
denominator of the product. Clearing yields a polynomial
by invariance under cube roots of unity. Its leading
coefficient is $a_4^27 product_i d_i^9$. At $-1/d_i$
the sole surviving term comes from taking $a_i/omega_i$
in all factors. Thus its modulus there and the leading
modulus are at least $1/P$. All coefficients have size
at most $P$.

Consequently all 27 roots, with multiplicity, lie in a
disk of radius $P$ outside three disks of radii $1/P$
about the excluded points. This follows from the root
bound and the values just computed. Enlarge this region
to a domain $Omega$ with one circular outer and three
disjoint inner boundaries, leaving margins $1/P$
to all roots and including the entire region needed in
(8). Its closure still satisfies bounds of type (8).
There are no branch points on the closure. On its
boundary every value of $B$ has modulus at least $1/P$
by the product formula and the upper bounds for the
other factors. These radii may be fixed uniformly for
all the strength annuli.

Thus $S(t,dot)$ has exactly 27 zeros on the cover over
$Omega$, counted with multiplicities, for $abs(t)<=r_0$
with $r_0=1/P$ small enough. Use (11) and Rouché on
the bordered cover. At zero this count follows from
$N_B$, since a zero of order $j$ on a sheet contributes
$j$ to the norm polynomial.

#pagebreak()
= The scalar product on a contact disk

With repetitions for orders of zeros form
$
      cal(R)(t)=product_(S(t,z)=0) R(t,z), quad
                cal(R)(0)=Delta^27 .                          quad (12)
$
The product includes all sheets just specified. It is
holomorphic in $t$ and bounded by $P$ on the disk. For
example locally group the zeros near each distinct one
and use contour integration of
$R^k frac(partial_z S,S)$ to obtain the power sums, then
Newton identities. No ordering of the 27 roots is needed.

For fixed tilts at ordinary parameters we can exclude
$u=0$. Indeed this value requires $D=0$, which determines
$e$ on the three-dimensional radical graph, and $v$ is
an additional output. Thus the corresponding incidence
has dimension at most $n+3$ over the $n+4$ output
coordinates of page seven. Add the closure of its
image to the exception used there and take sign
translates. The argument requires no lower bound
on $abs(u)$, since we only exclude the value zero.

At every ordinary cut each zero of (12) represents as
many solutions as its order, counting separate points
over the same $t$. Indeed $t!=0$, and each common zero
of $R,S$ is transverse by the invertible substitutions,
implicit eliminations and simplicity of the ordinary
cut. At such a zero the order of the corresponding
local product is one. If $partial_z S!=0$ this is the
implicit function theorem. Otherwise $partial_z R!=0$.
Factor $R$ locally as a unit times $z-z_(0)(t)$.
By Weierstrass preparation of $S$ in $z$, the local
product then equals $S(t,z_(0)(t))$ times a unit.
This has order one by transversality. Here and below
we use only zeros in the interior of the contact disk.


#pagebreak()
= Choosing the tilts

We now require at the *given* strengths $a=q$, for every
tested quartet and both centers, on the cover in use,
$
                   max(abs(B),abs(C))>=1/P .                  quad (13)
$
This is compatible even with exact resonance at zero.
We prove it with strict reserve. Form $N_C$ in the same
way as $N_B$, using $J$ again. Its degree is at most
26 since $C$ tends to zero at infinity. We require the
resultant of $N_B,N_C$ of degrees $27,26$ to have
modulus at least $1/P$. This suffices by the adjugate
identity for the Sylvester matrix and the polynomial
bounds on $Omega$. In fact if $B,C$ are both small,
so are both norms there.

For fixed nonzero input coefficients $q_i,C_i$, the
resultant is nonzero as a polynomial in the three
differences $d_i$. Take generic distinct nonzero
differences. At the three excluded points $N_B$ is
nonzero. At $z=0$ each $C$ is generically nonzero since
the lists there are independent of the differences.
For $z!=0$ a common root, even from different lists,
would give $m_i=1/omega_i$ satisfying
$
     q_4+sum_(i=1)^3 q_i m_i &=0, \
      sum_(i=1)^3 xi_i (frac(q_4 C_i,m_i^2)-q_i m_i)&=0
$
for cube roots of unity $xi_i$. The second expression
is not identically zero on the first plane. Let $m_1$
approach zero while both other coordinates stay nonzero.
The locus with all three coordinates nonzero has dimension
at most one. Together with $z$ this gives dimension at
most two, and $d_i=frac(frac(q_4 C_i,q_i m_i^3)-1,z)$ are
determined. This proves the generic assertion.

#pagebreak()
= Quantitative simultaneous choice

All degrees in the preceding resultant are bounded by
absolute constants. Its coefficients are Laurent polynomials
in the seven nonzero inputs $q_1,...,q_4,C_1,C_2,C_3$.
At least one coefficient has modulus at least $1/P$.
Indeed these fixed Laurent polynomials have no common
zero on the complex torus by the preceding argument,
which used only nonvanishing of the seven inputs.
By the weak Nullstellensatz they generate the unit
ideal in the Laurent ring. Evaluate one fixed identity
for one, using the size and inverse size bounds.
The same coefficient conclusion holds after writing
$d_i=c_4-c_i$, as is seen by setting $c_4=0$.

Choose the $c_i$ independently and uniformly on the
unit complex disk. Each test fails with probability at
most $n^(-8)$ for a sufficiently small threshold $1/P$.
Here is an elementary justification. For a nonzero
polynomial in one variable of bounded degree with some
coefficient at least $b$ in modulus, there is a point
on the unit circle where its modulus is at least $b$.
Outside disks of radius $delta$ about its roots the
modulus in the unit disk is at least
$b (delta/4)^D$ for degree at most $D$ and $0<delta<1$.
Compare factors at the circle point, treating roots
of modulus larger than three separately. Iterate this
argument on a coefficient polynomial in the preceding
variables and then on the last variable. With a fixed
number of variables this keeps the losses at fixed
powers of $delta$ and costs probability $O(delta^2)$.
Use $delta=n^(-6)$ and include all pair separations
among the $c_i$.

There are only $O(n^4)$ tests. Fix successful coefficients,
allowing the constants in $P$ to increase in earlier
arguments that use their separation. The resultant
bounds persist under sufficiently small changes to $q$.
In particular (13) holds at the actual strengths used for
the return on the curves, with no requirement along their
annuli.

#pagebreak()
= An annulus missing all roots

Work now at $a=q$ and fix an exterior tuple. Suppose
$
                    abs(v-V_*)>=frac(exp(-L),16) .                  quad (14)
$
We show there is a radius $rho=exp(-P(1+L))$ in
$(0,r_0/4)$ with
$
   abs(R(t,z))>=rho^4 quad "whenever" quad
   S(t,z)=0, quad rho/2<=abs(t)<=2 rho .                     quad (15)
$
We can take the same radius for all $v$ in the band
satisfying (14), and all $e$ under consideration.
In the notation for $rho$ we can make the lower bound
on $log(1/rho)$ any prescribed $P(1+L)$ before choosing
the upper bound of the same form.

Start sufficiently small and choose $rho$ so each of
the 28 numbers
$
                    abs(Delta), quad abs(A(0))
$
for all initial lists is either at least $rho^(1/4)$
or at most $rho^10$. This is possible by testing 29
radii with successive logarithms of reciprocals
increasing by a factor 50. The forbidden intervals for
the numbers are disjoint. These numbers are independent
of the exterior signs, $e$ and $v$.

If (15) fails then $abs(Delta)<=P rho^2$ by (11), so
$abs(Delta)<=rho^10$ and $abs(A)<=P rho^2$.
Also $abs(B)<=P rho$, hence $abs(C)>=1/P$ by (13).
Thus $abs(z)<=P rho$ by (10). Continue the list to
zero. In a disk about zero of inverse size all its
derivatives of fixed order are bounded by $P$.
We get $abs(A(0))<=P rho$, hence $abs(A(0))<=rho^10$.
Since $abs(A'(0))>=1/P$ by (10), it follows first
that $abs(z)<=P rho^2$, then that $abs(B)<=P rho^2$.
Now (11) contradicts (14). This proves (15).


#pagebreak()
= Simultaneous exceptions only

The proof gives a strengthening of (1). Define the defect
at a tested center, using the original data, by
$
    delta_* = max(abs(Delta),
     min_(omega) abs(1+sum_(i=1)^3 C_i omega_i^2)),
       quad omega_i^3=frac(q_i,q_4 C_i).                       quad (16)
$
It depends on the magnitudes alone since a change of
sign can be absorbed by a change of sign of the cube
root. We can retain the labels of centers on the list,
with repetitions allowed. In (1) we need only require
$
            max(delta_*,abs(V(x)-V_*))>=exp(-L)               quad (17)
$
at each listed entry. Indeed the proof of (15) reaches
a contradiction before using (14) if the corresponding
defect for the perturbed array is at least $exp(-L)/16$.
This also explains why very close but nonexact circles
are covered without paying the logarithm of the inverse
geometric defect.

We next construct the list and carry out the comparison
on a cut. We need both an upper bound at variable
strengths and recovery of the entire logarithmic
subtraction at the initial strengths. To make this work
at multiple $B$-roots we will take the bias in the cyclic
test to avoid a few more ratios than in the #lc.
We give the details since the contact equations in
(11) are coupled.

In the proof we always use the first four sites of a
local labeling for the tested quartet, with the three
sites used in $x_0$ ordered as in (2). No reordering
of the global cycle is needed when the quartet changes.

#pagebreak()
= The cycle and its variation

Choose a crossing order on the original sites and direct
the cycle forward. We may assume $1<=kappa<=n$. For
$1-2/n<=beta<=1-1/n$ use
$
       Y=product_(i arrow.r j) frac(1+beta frac(r_i,r_j),2).
$
Use $Y_E$ for the partial product on any subset of edges.
Suppose all incident $abs(g_i)$ lie in $[a,b]$ with
$a>=1/P$ and $b<=P$, for the spatial frame on page nine.
For independent vertex signs changing the radicals,
$
                   av_sigma abs(Y_E)^2<=2^(-card E) ee.        quad (18)
$
Indeed the edge signs are independent on a proper subset,
with cost at most two on the full cycle by conditioning
on their product. The separate averages satisfy
$
  frac(1+beta^2 abs(g_i/g_j),4)<=frac(1,2) max(1,abs(g_i/g_j)).
$
Sum the positive logarithms of the ratios by integrating
the number of descending crossings against $dif s/s$
on $[a,b]$. For the original sites this gives at most
$kappa log(b/a)$ by common rescaling and the definition
of the order.

This estimate with a changed absolute constant holds
after sufficiently small site perturbations. In fact at
the *same* frame all original normalized squared distances
on the edges used are at least $a/2$ and at most $2 b$.
Each logarithm of a modulus changes by at most $1/n$
if the perturbations are sufficiently small, uniformly
in the frame. We will use only fixed choices of exponents
in these bounds, determined by $H$ before the final
precision of perturbation is chosen. Thus we do not
need stability of the literal crossing number.

#pagebreak()
= Choosing one bias

At all tested centers require
$
                     abs(1+beta z')>=n^(-12)
$
for every exterior-edge ratio $z'=r_i^0/r_j^0$, including
both signs. Also require this for every internal-edge
ratio $omega_i/omega_j$ over *all roots of* $N_B$ at
$a=q$, using all lists over each projected root.
Here $omega_4=1$. There are $O(n^5)$ tests with an
absolute constant. Each excludes length at most
$4 n^(-12)$ since violation requires $abs(z')>1/2$.
Fix an allowed bias.

The latter condition applies to very small $t$ at
the given strengths even at multiple norm roots.
Indeed $S=0$ implies $abs(B)<=P abs(t)$, hence
$abs(N_(B)(z))<=P abs(t)$. The leading coefficient
bound gives distance at most $P abs(t)^(1/27)$ to
some root of $N_B$. Continue the current list there
over a short segment, missing the excluded points by
the uniform margin. All $w_i$ differ from those
initial entries by at most $P abs(t)^(1/27)$ using
(9). Thus for $abs(t)<=1/P$ small enough the actual
internal factors are bounded below by $1/P$.

Choose $tau=1/P$ sufficiently small that every lift
with $d<=2 tau$ belongs to the contact description
above, including $abs(t)<r_0/2$, and physical points
are excluded. At such a lift the product $Y_("out")$
on exterior edges satisfies
$
       abs(log abs(Y_("out"))-log abs(Y_("out")^0))<=1 ,
$
where the superscript means evaluation at the center
on the corresponding signs. Indeed use (7), the bias
bound there and the derivative bounds on the exterior
germs. This last estimate works for all allowed strengths.
On $tau/2<=d<=2 tau$ the remaining at most eight
factors each have modulus at most $P$.

#pagebreak()
= Selecting the exterior values

Take $K=C_1 kappa H$ for a sufficiently large absolute
constant after the collar bounds. At each tested center
enable just the exterior tuples with
$
                   abs(Y_("out")^0)>=exp(-K).                 quad (19)
$
This is independent of the variable strengths. At
most $2^(-n) ee$ of the exterior choices are enabled
at a given center, by (18) and Markov's inequality.
There are at least $n-8$ exterior edges and their
normalized squared distances at the center satisfy
the required bounds. The total number of enabled
tuples over all centers is at most $ee$.

For the list in the theorem, use the *original*
sites. Allow the larger set of centers tested on
page three, taking the threshold in the proof on
perturbed sites smaller by a factor two so they can
only arise from original tested centers. Include
the value (2) whenever
$
       max_(1-2/n<=beta<=1-1/n) abs(Y_("out")^0)
                                      >=frac(exp(-K),2).
$
This includes every enabled choice on sufficiently
small perturbations by uniform continuity, identifying
the exterior roots by their local germs. The maximum still has the estimate of (18)
up to a polynomial factor. The product is a polynomial
in $beta$ of degree at most $n$. Map the interval
affinely from $[-1,1]$ and use the cosine of an angle.
For the resulting trigonometric polynomial, the squared
supremum is at most $2 n+1$ times its mean square by
Cauchy and Fourier orthogonality. Apply (18) under the
mean and use Markov again.

This proves the size bound claimed for the list, even
with center labels retained. The exterior choices
use only the sites and ordering, while each $V_*$ uses
the given signing. We turn to a subharmonic comparison using
only the enabled tuples of (19).


#pagebreak()
= Trace on an ordinary cut

Put $h_0=6+log abs(Y)$, using zero tests at $Y=0$.
Consider the functions
$
             W=(1+h_0)_+, quad X=phi(h_0),
$
where $phi$ is smooth, convex, nondecreasing, supported
on $[0,infinity)$ and satisfies
$(t-1)_+<=phi(t)<=t_+$. Average $(t-s)_+$ with a
smooth probability density supported in $(0,1)$.
On positive physical lifts $Y>=beta^(n/2)$ by the
arithmetic-geometric mean inequality and cancellation
of the ratios, so $X>=1$.

On $d<tau$ set both tests to zero for disabled tuples.
This is consistent on the whole collar since there
$W=0$ for disabled tuples by choice of $K$. The
classification is locally constant where it is used.
The tests are therefore continuous and subharmonic on
the ordinary branches in the strengths. On the curves
at fixed strengths $X$ is smooth and subharmonic on
the band in the affine open set.

At fixed ordinary $(e,a,v)$ put $T(a)=sum W$ over the
lifts. Let $T_("out")$ denote its contribution from
$d>=tau$, $N_("in")$ the number of enabled lifts with
$d<tau$, and $N_*$ the number of enabled tuples over all
tested centers. We have
$
    av_sigma (T_("out")(sigma a)+N_("in")(sigma a))<=ee.       quad (20)
$
Indeed on the outer lifts $W<=exp(14) abs(Y)^2$ and
(18) applies. On the inner lifts the enabling condition
costs probability at most $2^(-n) ee$ per lift.
Use the simultaneous sign bijection and the
$2^n n^C$ total lift bound. We still need to pay for
the unbounded value of $W$ on those enabled inner lifts.

#pagebreak()
= Subtracting at variable strengths

For a tested quartet let $b$ be the number of edges
entering it from the exterior, $1<=b<=4$. At inner
enabled lifts the entering factors have modulus at
most $P/abs(t)$. All others have polynomial-scale
upper bounds because of (6) and the exterior margin.
Consequently
$
                 W<=b log frac(r_0,abs(t))+P.
$
Jensen's formula on (12) gives, on the entire disk
of each enabled tuple,
$
   sum_(cal(R)(t)=0, abs(t)<r_0) log frac(r_0,abs(t))
                <=27 log frac(1,abs(Delta))+O(H).
$
Use increasing radii if necessary. We may restrict the
sum to any subset, since its terms are nonnegative.
The correspondence with the actual solutions on the cut
respects multiplicities by page sixteen.

Put
$
         J_* = sum_("enabled tuples") 27 b log frac(1,abs(Delta)),
         quad T_(1)(a)=(T(a)-J_*)_+ .
$
The sum includes each center separately. It is constant
as the strengths vary. Hence $T_1$ is continuous and
separately subharmonic at ordinary inputs. We have
$
   T_1<= T_("out")+ P (N_("in")+N_*), quad
                         av_sigma T_(1)(sigma a)<=ee            quad (21)
$
by (20) and $N_*<=ee$. Nothing here bounds $J_*$
itself. Its coefficient 27 comes from the moving
solutions of the potential equation over the tilt
coordinate and is the same throughout the annuli.

#pagebreak()
= At the given strengths

The #ann gives
$
                       T_(1)(q)<=ee                               quad (22)
$
for every ordinary $(e,q,v)$ in the band. For clarity,
on $1/n<=abs(z)<=n$ a continuous nonnegative subharmonic
test $g$ away from finitely many exceptions with
$(g(z)+g(-z))/2<=M$ satisfies
$
                    g(1)<=(1+frac(4,n+1)) M
$
if both signs of one are good. Reflect in the real axis
and use on the right half-annulus the harmonic majorant
$
             M re (1+frac(2 z,n+z)+frac(2,1+n z))
$
for the mean of $g(z),g(overline(z))$. On the imaginary
axis the mean is at most $M$, on either arc at most
$2 M$. Boundedness above by $2 M$ allows the finitely
many punctures to be removed by logarithmic barriers.
Apply this on $z=a_j/q_j$ to the average over the first
$j-1$ signs, starting at $j=n$ and decreasing. Leave
the earlier coordinates arbitrary in their annuli and
hold the later ones fixed at their original values.
Each line through an ordinary point has finitely many
exceptions, common to all signs. The paired bound starts
with (21) and the total multiplier is at most $exp(4)$.

We now restrict $v$ to levels for which the hypothesis of
(15) holds at every enabled tuple, using its refinement
on page twenty. On each enabled inner packet temporarily
discard all lifts with $abs(t)<rho$ from the trace.
Radii $rho$ may vary with centers. Take them sufficiently
small that all roots on the indicated disks with
$abs(t)<=2 rho$ are inner lifts in the correct packet.
This follows from (9), (11) and the exterior choices.
Their $x$ are within $P abs(t)^2$ of the indicated centers.
In particular they are distinct across packets.

#pagebreak()
= The deleted part pays the subtraction

At every discarded lift we have
$
                     W>=b log frac(rho,abs(t)).
$
Indeed entering factors have modulus at least
$1/(P abs(t))$, outgoing factors at least $1/4$, and
the internal factors at least $1/P$ by the bias choice
at $q$. By (19) and the exterior comparison the
exterior product has modulus at least $exp(-K-1)$.
Take $log(1/rho)$ sufficiently large compared with
$K$ and the other losses in the construction of (15).

For each enabled tuple, (15) gives on $abs(t)=rho$
$
                         abs(cal(R)(t))>=rho^108 .
$
Thus Jensen's formula now yields
$
     sum_(cal(R)(t)=0, abs(t)<rho) log frac(rho,abs(t))
                >=27 log frac(1,abs(Delta))-108 log frac(1,rho).
$
Multiplying by $b$ and adding, the discarded part
is at least $J_*-ee(1+L)$. This is the reason we needed
the exact number 27 even at multiple tilt roots.

Write $W', X'$ for the two tests with the discarded part
also set to zero. From (22), at each such ordinary cut
$
              sum W' <= ee (1+L), quad
             card{ "lifts with" X'>0 } <= ee(1+L) .           quad (23)
$
Indeed $X'>0$ implies $W'>=1$. On the curves with
fixed strengths $q$, the deletion preserves smoothness
and subharmonicity of $X'$ over the permitted open band,
by the empty annulus in (15). In particular we have not
taken a minimum of subharmonic functions to make the
tests bounded. Within this band we still retain every
physical lift.


#pagebreak()
= The test and field on the compact curves

We give the details for Green's formula. Work over the
open part of the band $abs(v)<2R$ permitted on page
twenty for every enabled tuple, with strict reserves
in the tests. Set
$
                        Z=log norm(F).
$
This is subharmonic where $F$ is holomorphic. A common
zero of order $m$ contributes $2 pi m$ to its Laplacian,
since one can factor out the local coordinate to that
power and take the log norm of a holomorphic vector
without common zeros. The latter Laplacian is nonnegative
by Cauchy-Schwarz. The field cannot vanish identically
on a component in use, by $d V=-F dot d x$.

On $X'>0$ in the indicated band we have
$
       X'<=P (1+L), quad Z<=P(1+L).                           quad (24)
$
Indeed either $d>=tau$ or $d>=rho^2/P$ by (6) and
$abs(t)>=rho$. Thus all distance ratios cost at most
$P(1+L)$ in logarithms. The same upper bound for $Z$
follows from the finite-chart formula or (5).

On each compact normalization the test is zero near
every finite-position end with some $r_i=0$, by the
uniform positive lower bound on $d$ on its support.
We can ignore poles of $F$ there. At an infinite-position
end, $h$ tends to zero. By (5) the field extends
holomorphically and by the lower bound for $d$ all the
ratios in the test are bounded meromorphic functions,
so they extend too. Thus $X'$ remains smooth and
subharmonic there. At any pole of the multiplier with
ordinary spatial coordinates, the same assertion holds
by continuity, with the contact estimates also valid
in projective multiplier coordinates. Here we use the
contact estimates on the curves, without a simplicity
requirement on the individual cuts.

#pagebreak()
= Controlling small fields

At ordinary $v$ where $v$ is a local coordinate, (3)
gives
$
          Z^-=log^+ frac(1,norm(F))
             <= log^+ abs(frac(d U,d V))+log^+ frac(1,norm(D)).
                                                                    quad (25)
$
The two terms will be controlled in different ways.
For the first, on $X'>0$ we have
$
                  log^+ abs(U)<=P(1+L)+2 log^- abs(v)
$
by the finite-chart bounds or (5) and $norm(x)<=1/h$.

Use the plane equation for $(V,U)$ of degree
$D_0<=2^n n^C$ on page eight. No component has $V$
constant or $U$ constant, by (3). Include in a set $A_e$
the zeros of the leading and constant coefficients
in $U$, those of the discriminant, and zero itself.
There are at most $exp(O(n))$ such levels by the
resultant determinant. On a disk missing $A_e$,
all branches of $U$ are holomorphic and nonvanishing
and take each value at most $D_0$ times, by the polynomial
equation. Use the disk estimate on page sixteen of the
#pot. On a disk of radius $s$ about a point, the modulus
of the logarithmic derivative there is at most $frac(C D_0,s)$.
One can see this by taking a holomorphic logarithm,
whose image must contain a disk of radius at least
a constant times $s$ times its central derivative
modulus. A radius exceeding $2 pi D_0$ contradicts the
valence after exponentiation.

Apply this with $s=frac(op("dist")(v,A_e),2)$. Thus the first
term of (25) is at most
$
               P (1+L) + C log^+ frac(1,op("dist")(v,A_e)).
                                                                    quad (26)
$
The bound holds simultaneously on all branches with
positive test.

#pagebreak()
= An elementary tube bound

For the second term in (25) we use a random $e$ in the
complex three-ball already specified. Here is a tube
estimate for any nonzero polynomial of degree at most
$D_0>=1$ in three complex variables. In a ball of radius
$r$, the fraction of points within distance $delta$
of its zero set is at most
$
                  C D_0^C (delta/r)^2 .                       quad (27)
$
A constant nonzero polynomial is harmless. We include
a proof to keep the degree dependence explicit.

For all homogeneous polynomials of degrees $1$ through
$D_0$ a common list of $O(D_0^6)$ unit directions
controls the supremum on the complex unit sphere by
twice the maximum on the list. Indeed take a sufficiently
fine $c/D_0$ net. In the ball of radius $1+1/D_0$,
homogeneity bounds the modulus by $exp(1)$ times the
unit supremum. Cauchy's estimate on complex lines
then bounds directional derivatives on the unit ball
by $exp(1) D_0$ times the same supremum.

At a point $b$ with nonzero value $P_0$ of the polynomial,
expand about $b$ in homogeneous terms. If there is a
zero within $delta$, some term of degree $j>=1$ has
modulus at least $frac(abs(P_0),2 D_0 delta^j)$ in a listed
direction. On the corresponding line through $b$ this
is a coefficient of the univariate polynomial. If every
root on that line has distance greater than $s$ from $b$,
the coefficient is at most
$frac(abs(P_0) binom(D_0,j),s^j)$ by the product formula.
Consequently one listed line has a root within
$4 D_0^2 delta$. For each direction integrate along
its complex parallel lines over the ball. Each such line
costs area at most $D_0 pi (4 D_0^2 delta)^2$ except
for lines of identical vanishing, which are negligible.
Summing proves (27).

#pagebreak()
= Averaging the second logarithm

At almost every fixed $v$ the vectors
$
     -(D-e)(x,r), quad V(x,r)=v
$
lie in an algebraic hypersurface $M_v$ of degree at most
$2^n n^C$, independent of $e$. Indeed take the polynomial
on page eight with the last three coordinates negated.
It remains nonzero except at finitely many levels.
Thus the second term in (25) is at most
$
                    log^+ frac(1,op("dist")(e,M_v)).
$
Allow the empty set with distance infinity. Use (27)
on the prescribed ball of radius $1/P$. The expectation
of the square of this logarithm is at most $P$, uniformly
in $v$. In fact the upper tail at height $t$ is at most
$min(1,exp(C(n+H)-2t))$. Integrate the tail with weight
$2t$. These distance tests are measurable by real
semialgebraic projection.

We will use this estimate in small disks too.
Let $B$ be any disk in the $v$-plane of radius $s$
with $exp(-L)/100<=s<=2R$. For each generic $e$, the
last logarithm in (26) has mean square at most
$C(n+L+1)^2$ on $B$. The area fraction of its upper
tail at $t$ is at most
$
               min(1,card(A_e) frac(exp(-2t),s^2)).
$
This uses the number of exceptional levels, without a
lower bound on their separation. The corresponding
mean square for the hypersurface logarithm is at most
$P$ in expectation over $e$, by Fubini.

Only the hypersurface logarithm needs averaging over
$e$. The other estimates are uniform on the generic
set. In particular all the deletions and the potential
disks to be used below can be fixed first, independently
of the final choice of $e$.


#pagebreak()
= Cutting off in the potential plane

For each enabled tuple whose defect at the strengths
in use is at most $exp(-L)/8$, cut out the disk about
its value $V_*$. Write $s=exp(-L)$. Use a smooth
function between zero and one, zero through radius
$s/4$ and one from radius $s/2$ onwards. Multiply all
these functions and a smooth radial cutoff equal to one
through $R$ and zero beyond $frac(3R,2)$ to obtain $chi$.
Use $psi$ with the same centers and radii $s/8,s/4$,
and the exterior cutoff radii $frac(3R,2),frac(7R,4)$. All profiles
are fixed before rescaling. Thus $psi=1$ on the support
of $chi$ and both are supported in an open permitted band.
In particular (23) holds on their supports at ordinary
levels.

Let $cal(D)$ consist of the disks used above, of
radius $s$ about the active centers, together with the
disk of radius $2R$ about zero. Put
$
             w(v)=sum_(B in cal(D)) frac(bold(1)_(B)(v),s_B^2),
$
where $s_B$ denotes the radius. The number of disks is
at most $ee$. In the plane we have
$
     abs(Delta chi)+abs(Delta psi)+norm(grad chi)^2<=ee w .
$
Here $Delta$ is the plane Laplacian, distinct from the
contact defect. These bounds follow from the product
rule and Cauchy-Schwarz, regardless of all overlaps.

Choose a generic $e$ so that the sum over these disks
of the mean squares of the hypersurface logarithm is
at most $ee$. Such a choice exists by page thirty-one.
We can impose at the same time every generic condition
used earlier, including the nonzero derivative at a
finite list of physical roots.

#pagebreak()
= Integral estimates on the curves

Use any smooth conformal metric on the disjoint union
of the compact normalizations in use. Write $dif A$ for
its area and $dif mu$ for plane area pulled back by $V$
in the band. We use the same names for the pullbacks
of the test functions. Conformality gives
$
  (abs(Delta chi)+abs(Delta psi)+norm(grad chi)^2) dif A
                                    <=ee w dif mu .
$
Put $D_1=ee(1+L)^C$, again allowing increased constants.
On the part of the band over the supports of the cutoffs,
$
         integral_(X'>0) (1+(X')^2+abs(Z)^2) w dif mu<=D_1 .  quad (28)
$
Indeed first sum on every ordinary fiber by changing
variables in the local holomorphic graphs. Use (23)
for the number of summands and (24) for the upper
bounds. The negative part of $Z$ uses (25) and the
disk estimates of page thirty-one, *after* accounting
for the multiplicity of preimages by (23). The finitely
many excluded levels and the branch points cost zero
in this integral.

All expressions multiplied by cutoffs are extended by
zero where needed. Since $X'$ is smooth and subharmonic
on the open band containing their supports, integration
by parts gives
$
  integral psi Delta X' dif A
        &= integral X' Delta psi dif A <= D_1, \
  integral psi norm(grad X')^2 dif A
        &<= frac(1,2) integral (X')^2 Delta psi dif A <=D_1 .
$
For the second inequality use $X' Delta X'>=0$
in the Laplacian of the square. These are estimates
on the actual curves, without a lower bound on the
derivative of $V$ or a requirement that the projected
graphs be one to one on the whole band.

#pagebreak()
= The return to physical points

Use $chi X'$ against the distributional Laplacian
of $Z=log norm(F)$, with sign $partial_1^2+partial_2^2$
in a plane coordinate. The test vanishes near all
poles of the field. With common zero orders counted
and nonnegative curvature elsewhere,
$
  2 pi sum_(F=0) "ord" dot chi X'
    &<= integral Z Delta(chi X') dif A \
    &= integral Z chi Delta X' dif A
       + integral Z X' Delta chi dif A \
    &quad + 2 integral Z grad chi dot grad X' dif A .        quad (29)
$
In the first term we need only the upper bound in (24),
by subharmonicity of $X'$ and the first energy bound.
This upper bound holds on the closure of the positive
support, allowing minus infinity at field zeros.
The second term has absolute value at most $D_1$ by
(28) and the cutoff bounds. The last term is bounded
in modulus by
$
    2 (integral psi norm(grad X')^2 dif A)^(1/2)
       (integral_(X'>0) abs(Z)^2 norm(grad chi)^2 dif A)^(1/2)
           <=D_1 .
$
Here $grad X'=0$ wherever the nonnegative smooth
function $X'$ vanishes. Thus (29) costs at most $D_1$
with an adjusted exponent.

Every selected regular physical equilibrium in the
region $chi=1$ occurs on one of these curves by
page six and contributes at least one to the sum.
The physical sheet has $X'=X>=1$. This bounds the
number of selected regular roots. The use of the
vector log norm has avoided negative masses from
poles of the multiplier at ordinary finite positions.

#pagebreak()
= Order of perturbations

Start with any finite selection of isolated real
equilibria satisfying (17) on the original array.
Use disjoint small balls about them missing the sites.
At every original listed entry for which
$delta_*<exp(-L)$ keep the strict bound
$abs(V-V_*)>frac(3 exp(-L),4)$ throughout the balls, also
for sufficiently close data. This is possible by
continuity with the finitely many fixed exterior
root germs. At entries with $delta_*>=exp(-L)$ keep
the perturbed defect above $exp(-L)/2$ by the same
continuity, using all cube choices.

The #split retains at least the desired number of
regular roots in the union of these balls after an
arbitrarily small motion of one site. In fact the
two opposite motions give at least twice the original
count in total at a common generic direction and magnitude.
Use the larger count. This localized form follows
from the #link(pm+"Splitting/Selection.lean")[selection
argument]. Small further motions preserve the selected
regular roots by the implicit function theorem.

Take generic sites with the geometric reserves used
above. Fix the tilt coefficients by pages seventeen
and eighteen with the current strengths. Move the
strengths arbitrarily little to generic real ones,
retaining the resultant margins. Real boxes are
Zariski dense. Choose the bias and the enabled tuples.
All numerical exponents in the geometric thresholds,
collars, perturbation estimates for (18) and selection
constant $C_1$ can be fixed before any motions.
The maximum over biases in the original list on page
twenty-three guarantees that every enabled tuple after
the motions comes from that list. Thus all selected
roots have $chi=1$. Finally choose $e$ as on page
thirty-two.

The bound on the selection is independent of all
perturbation sizes. Applying it to every finite
selection proves (1), also with the refinement (17).

#pagebreak()
= Where the proof stops

A useful form of the conclusion is that an excess over
(1) must have a concentration at the levels in (2).
For example with $H=O(log n)$ and $L=exp(o(n))$, both
the permitted count and the number of centers are
subexponential in $n$. If there are $exp(c n)$ isolated
equilibria for fixed $c>0$ on such arrays, then at
least $exp(c n-o(n))$ of them must lie within $exp(-L)$
of one exterior potential at a center with geometric
and leading strength defects each at most $exp(-L)$.
One can use any such prescribed sequence of $L$.

It is essential here to distinguish cutting at
an ordinary value from returning to the zeros.
Averaging just the logarithm of $abs(v-V_*)$ over the
cut variable would be inexpensive. But if a retained
test grows like $log(1/abs(t))$ at an arbitrarily deep
contact, the energy and the product on the right of
(29) need not be controlled by a first moment on
ordinary cuts.

Even in a scalar model take the potential
$
               V(t)=V_*+Delta/t^3+epsilon t
$
on a punctured disk. For $abs(Delta)$ much smaller
than $abs(epsilon)$ the four critical points have
$abs(t)=(3 abs(Delta/epsilon))^(1/4)$.
The sum of their $log(1/abs(t))$ is
$
               log frac(1,abs(Delta))-log frac(3,abs(epsilon)).
$
It need not recover a subtraction $log(1/abs(Delta))$
with bounded loss. This model is a warning about a
logarithmic estimate, with no assertion of physical
realizability. The empty annulus on page nineteen
handles this problem for the retained levels. We have
no conclusion here for the number of roots at the
simultaneous exceptions themselves.
