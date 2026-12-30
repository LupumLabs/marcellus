#set document(title: "Connected transfers through a physical Coulomb equilibrium")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let ct = link("maxwell-contact-transfers.typ")[contact transfer test]
#let tg = link("maxwell-transfer-graphs.typ")[transfer graph examples]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let diag = math.op("diag")
#let Cc = math.cal("C")

= Transfers through a physical start

The #tg realize a large graph of possible
transfers. There the local paths for different
edges need not join up. Here we keep one weak
label, called the marker, at a small squared
distance throughout. We let a linear number of
other weak labels visit that same region, one
at a time. This gives a star in a single small
field component of the polar curve.

*Result.* With signed real strengths and polynomial
site margins we obtain such a component through
a simple physical equilibrium. We can prescribe
the field bound
$
        norm(H)<e^(-P), quad P=A n log n
$
for any fixed $A>0$, with the geometric exponent
depending on $A$. The component contains
exponentially many simple full-field zeros on
different radical choices, with two physical
zeros among the ones we construct. All these
points have real positions. The leaves can have
arbitrarily small positive strengths.

We use the #pa and the terminology of the #ct.
The examples concern connectivity. They supply
neither a large number of physical equilibria nor
a lower bound for the probability of traversing
the paths. Deletion of the central label can
remove the displayed star.

The dependence on precision is important. For
the straight null lines used below we give an
independent interpolation lower bound on the
possible field size. The example leaves open much
smaller field levels, in particular ones with
negative logarithm a large power of $n$.

#pagebreak()
= Statement and coordinates

Take $n=8m+1$ for all sufficiently large $m$.
For $P$ as on page one take any $D>=100P$,
without an upper bound. Set $q=e^(-D)$ and
prescribe any $4m$ real numbers $0<q_j<=q$.
We construct real sites in the
unit ball satisfying the four-column condition
including infinity with $L=C_A log n$. Thus
every four distinct columns among
$(1,p_j,norm(p_j)^2),(0,0,1)$ have least singular
value at least $e^(-L)$. The largest absolute
charge is one at an anchor labeled one.
There are

+ $4m$ stronger sites of absolute charge between
  fixed positive constants, including the anchor,
+ one marker of charge $q$,
+ $4m$ leaves of the prescribed charges $q_j$.

The last two items are before the common
normalization, which changes all strengths by
a factor comparable to one.

For real physical positions $x$ take positive
distances $R_j$. In complex coordinates take all
nonzero roots
$
        R_j^2=(x-p_j) dot (x-p_j)
$
using the bilinear dot product. Set
$
   F=sum_j q_j frac(x-p_j,R_j^3), quad
   H=R_1 (F,-(x-p_1) times F), \
   v_j=R_j/R_1, quad G_j=v_j^2, quad s_j=-log abs(G_j) .
$
The norm of a complex vector is Hermitian. We
work locally with a fixed root at the anchor,
using the inversion $z=(x-p_1)/R_1^2$. Thus these
are the normalized coordinates and field from
the #pa. All our paths have $abs(R_1)$ comparable
to one.

Choose independent uniform complex unit rows
$a,b$ on $CC^6$ and use the curve $a H=b H=0$.
The conclusions on the next page hold simultaneously
with probability tending to one, including the
packet area bounds in the #pa.

#pagebreak()
= One connected set on the curve

There is a path connected subset of the smooth
locus of the polar curve on which
$
                    norm(H)<e^(-P), quad s_*>=3P .           quad (1)
$
The subscript $*$ denotes the marker. This set
contains the following points.

+ For *every* assignment of signs to the leaves
  there are two simple full zeros at real positions
  with those leaf signs and with positive roots
  at the stronger sites and the marker. In
  particular there are two simple physical zeros
  on the all-positive assignment.
+ For each leaf $j$, and each
  $C_* log n<=T<=P$, there is a point with
  $s_j=T$ and $s_l<=C_A log n$ at all labels
  $l$ other than $j,*$. The point can be reached
  from either physical zero along a path satisfying
  (1). Visits to different leaves can be taken
  successively. Within the set, continuation can
  also change the sign choice of each leaf
  independently in the sense of page eighteen.

Here $C_*$ is sufficiently large depending on
$A$. Thus a single path can visit all $4m$ leaves
at any such threshold, including $T=o(n)$ above
the stated lower bound. They may all have the same strength as
the marker.

== Construction

Interpolate the field of the stronger charges
along a translated null line. Its linear part
in the two transverse directions is invertible
after two typical polar projections away from
the center. At the center we will use a different
scale. Two intersecting conics there explain
how a physical zero joins the region along the
line. The sign choices on the outer region will
be read from simple zeros of the squared distances.

#pagebreak()
= A field along a null line

Use auxiliary coordinates before a final scaling
of all positions by $1/3$. Put
$
          nu=(1,ii,0), quad u=(0,0,1), quad
            h=e^(-2P), quad c=h u .
$
For a while take $X=x-c$ in the auxiliary
coordinates. The stronger sites will be $c+p$
with $p$ on the real unit sphere. Denote by $F^0$
their initial field, using the analytic roots
equal to one at $X=0$. We arrange
$
  F^0 (t nu) &=O(n(4 abs(t))^(d+1)), quad d=floor(m/3), \
  F^0 (X) &= gamma C(X)+E_2 (X)+O(n norm(X)^3),               quad (2) \
  C(X) &=(X_1 X_3,X_2 X_3,(X_1^2+X_2^2)/2-X_3^2).
$
Here $gamma$ is positive and comparable to $n^(-2)$,
and $E_2$ is a quadratic form with coefficient
norm below $n^(-10)$. The first bound holds for
$abs(t)<=1/8$, and the expansion at zero holds in
a fixed small ball with the differentiated bound
$O(n norm(X)^2)$ for the remainder.

Start with four rings, each of $m$ points equally
spaced in angle, at heights
$
                   z=plus.minus 1/m, quad plus.minus 2/m
$
on the unit sphere about zero. Use weights $-1/2$
at $1/m$ and $1/4$ at $2/m$, with the opposite
weights at the negative heights. We will move
the points slightly on this sphere and correct
the weights. The common translation by $c$ is
understood when returning to positions $x$.

#pagebreak()
= Rows of the interpolation

For $p=(p_x,p_y,z)$ put $w=p_x+ii p_y$. In the
basis $nu,overline(nu),u$ the unit-strength
contribution on $X=t nu$ has components
$
              (t-overline(w)/2,-w/2,-z)
                           (1-2 w t)^(-3/2).
$
Use $a_k$ for the coefficient of $t^k$ in
$(1-2 t)^(-3/2)$. Divide the field coefficient
of order $k$ by $a_k$. Then at $k>=1$ the three
entries of this column are
$
     frac(1,2) w^(k-1) (z^2-frac(1,2k+1)), quad
                  -frac(w^(k+1),2), quad -z w^k .              quad (3)
$
Indeed $a_(k-1)/a_k=k/(2k+1)$ and
$w overline(w)=1-z^2$. At $k=0$ take the
constant vector from the preceding formula.

The ring weights annul all rows through degree
$d$. For positive angular frequencies this
follows by summing over the equally spaced
points, and the first constant entry at $k=0$
is conjugate to the second. At frequency zero
the rows use $z$ and $z^2-1/3$. The weights
are odd and their first vertical moment vanishes.

With real weights this row vanishing forces the
constant and linear field at the center to vanish.
Indeed the linear map kills $nu$ and $overline(nu)$,
and is real symmetric of trace zero. These
properties follow by differentiating the
Coulomb terms at a point off the sites.

#pagebreak()
= A real right inverse

Omit the redundant conjugate entry and take real
and imaginary parts at positive frequencies. The
row map through degree $d$ has a real right
inverse of polynomial norm. To check the size,
prescribe separately at each frequency $j$
the Fourier sums of the weights on the four
rings, with convention $exp(ii j theta)$ for
angle $theta$.

At $1<=j<=d+1$ the rows present are a subset of
the following three tests on these sums, after
multiplying each ring sum by $(1-z^2)^(j/2)$,
$
                     1, quad z, quad z^2-frac(1,2j+3)
$
up to fixed nonzero factors. This is (3) with
orders $j-1,j,j+1$. Use zero targets for any
missing tests. A three by three Vandermonde on
any three heights gives the sums with loss
$O(m^2)$ in maximum norm, for example by the
coefficients of the degree two Lagrange basis.
The radial factors have bounded reciprocals
since $abs(z)<=2/m$. At frequency zero complete
the two real rows by the constant test and use
the same argument.

All frequencies used are below $m/2$ for large
$m$. Assign conjugate sums at negative frequencies
and use discrete Fourier inversion, setting
unused sums to zero. This gives real weights,
with overall maximum norm loss at most $C n^2$.

Move the sites by at most $n^(-50)$ on the
sphere. By (3) the row matrix changes in maximum
row sum by at most $C n^(-48)$. Its composition
with the right inverse is still invertible by
a geometric series. Thus we can restore all
zero rows with weight changes $O(n^(-46))$.

#pagebreak()
= Quadratic field and site margins

For the original rings let $S$ be the weighted
sum of $z^3$. It is $3/m^2$. The only nonzero
third moments up to permutation are the vertical
one $S$ and the two moments of $z p_x^2,z p_y^2$,
each $-S/2$. The quadratic field is
$
               -frac(15,2) sum_p q_p p (p dot X)^2
                              =frac(15 S,2) C(X).
$
To see the first equality expand
$(X-p)(1-2p dot X+X dot X)^(-3/2)$ and use the
vanishing first moment. Thus $gamma=15 S/2$ works
and the changes on page six give the asserted
bound on $E_2$. The higher Taylor bounds in
(2) follow from the fixed-size ball of analyticity
and, on the line, Cauchy at radius $1/4$.

To specify the other sites set
$
           K=ceil(10000(A+1)), quad sigma=n^(-K).
$
Take the marker at zero and the $4m$ leaves at
$
             p(s)=(s,s^2,s^3), quad
                  s=sigma (1+j/(4m)), quad 1<=j<=4m .
$
Here $j$ just enumerates the leaves. These sites
have polynomial lower bounds on
distances, triangle areas and tetrahedral volumes
for distinct labels. Indeed include parameter
zero and use the Vandermonde determinants through
degree one, two or three.

Choose each moved stronger site on its translated
spherical cap avoiding all planes through previous
triples by at least $n^(-120)$, including the
marker and leaves among previous points. The cap
area is at least $c' n^(-100)$, and any such strip
on the sphere has area at most $C' n^(-120)$ by
projection to the normal coordinate.

#pagebreak()
= The final strengths

There are $O(n^3)$ excluded strips per choice.
This also gives the required distances to earlier
points and lines, since they lie in such planes.
Thus the tetrahedral volumes and triangle areas
keep polynomial margins. After scaling by $1/3$
all sites are in the unit ball and these margins
give the four-column condition, by using affine
coordinates and, for triples with infinity, the
last coordinate of that column.

Keep the auxiliary spatial scale for now. Give
the marker strength $q=e^(-D)$ and the leaves
their prescribed strengths. Put
$
                beta=q/h^3, quad rho=beta/gamma .
$
Adjust three stronger charges so that the physical
field at $X=0$ is zero. Their vectors $p$ can be
chosen with determinant at least $c'/m$ by
taking three near equally spaced directions at
height $1/m$. Thus the changes have size at most
$
           C' n (q/h^2+n q/sigma^2)<=C'' n beta h .
$
On a fixed small ball their field change and
each fixed order derivative are bounded by a
constant times this last bound.

Finally perturb the stronger charges generically
by at most $q^4$ each, keeping them real with a
unique largest absolute strength. This
will allow smooth passage through a local
intersection. We justify the generic choice
on the next page. The real solutions survive
the perturbation, as shown on page twelve.

The stronger weights now have absolute values
bounded above and below by fixed positive
constants. Divide all strengths by their largest
absolute value, choosing a maximizing label as
anchor. We perform the calculations before this
common rescaling, which does not change the
polar rows' zero sets.

#pagebreak()
= Regularity and the polar rows

On the complex distance graph away from all
zero distances the full equations $F=0$ can
be made simple everywhere by the perturbation
just used. Indeed allow complex parameters for
the stronger strengths. Their columns span
$CC^3$ at every point since the stronger sites
affinely span space. The incidence is smooth
of dimension the number of parameters. The
critical values of its projection are a null set
by Sard and form a constructible set by algebraic
elimination. Hence their Zariski closure is proper,
since a dense constructible set contains an open
Zariski subset. Real vectors outside that closure
are dense in real space. This proves the claim.
There are then only finitely many such zeros.

Let $p_("anc")$ denote the anchor position in auxiliary
coordinates and use the rows on column vectors
$f in CC^3$
$
      B(X) f = mat(a;b)
              (f,-frac(1,3)(c+X-p_("anc")) times f), quad B=B(0).
$
The polar equations in our chart are $B(X) F=0$,
where $F$ is the full field in auxiliary
coordinates. This uses the actual spatial scale
$1/3$ for the second block. Also $norm(H)<=C' norm(F)$
in our chart, since its anchor distance stays
comparable to one.

Almost surely the polar equations are transverse
at every one of the simple zeros, since the
three-column embedding is injective. Off those
zeros use the usual incidence in the two rows,
which is submersive in row parameters at a
solution, and Sard's theorem. The area conclusion
of the #pa can be imposed as well with probability
tending to one. Indeed on page thirteen of that
argument the union bound can fail with probability
at most $e^(-n)$ by increasing its constant.

#pagebreak()
= Typical limiting rows

We work with rank-two $B$ whose kernel is spanned
by $xi=(xi_1,xi_2,xi_3)$ satisfying
$
        a_0=xi_1^2+xi_2^2!=0, quad 2a_0+xi_3^2!=0, quad xi_2!=0.     quad (4)
$
Also require that the following binary quadratic
have no nontrivial real zero $(s,t)$,
$
   (xi_3^2+2xi_2^2)s^2-2xi_1 xi_3 s t+a_0 t^2 .
$
These conditions hold almost surely. Use the
cross product of the two rows for $xi$. Failure
of (4) lies in a proper algebraic subset. For
the extra condition it suffices that the real
and imaginary parts of the displayed quadratic
have no common complex projective zero. Their
resultant is a nonzero polynomial in real and
imaginary coordinates. For example at
$xi=(0,1,1+ii)$ the imaginary part is $2s^2$
while the real part is nonzero at $(0,1)$.
The rows are obtained from Gaussian rows by
normalization, which preserves all conditions
by homogeneity. Before normalization $B$ has
a density by injectivity on page nine.

For any sequence of arrays, pass to a subsequence
where the anchor positions converge, using
boundedness. For almost every pair of rows,
the generic conditions on page nine hold
eventually on this subsequence by the summable
bound, and the limiting $B$ satisfies the
requirements above. We prove the construction
for each such convergent family, without uniform
conditioning over all possible limits. Bounded
convergence and the subsequence criterion then
give probability tending to one.

#pagebreak()
= A scale for each choice of signs

Continue the roots from $X=0$, using the
positive choices at the stronger sites and the
marker. Let $J$ be the leaves with negative
choice, and $tau_j$ their parameters on page
seven. Put
$
   Lambda=sum_(j in J) frac(2 q_j tau_j,norm(c-p(tau_j))^3), quad
   Delta=max(rho,sqrt(Lambda/gamma)), \
   alpha=rho/Delta, quad eta=Lambda/(gamma Delta^2).
$
Thus $alpha,eta in [0,1]$ and $max(alpha,eta)=1$.
Before the final perturbation the field at the
center is $Lambda (e_1+O(sigma))$, where $e_1$
is the first coordinate vector. Indeed each
flipped contribution points along $p(tau_j)-c$
and its first coordinate is positive. Since
$Lambda<=C' n q/sigma^2$, we have
$
        rho<=Delta<=e^(-40P), quad Delta/h=o(1)
$
for large $n$, using $D>=100P$.

For $X=Delta Y$ on bounded complex sets we claim
$
   frac(F(Delta Y),gamma Delta^2)
        = C(Y)+alpha diag(1,1,-2)Y+eta e_1+o(1).                quad (5)
$
The field argument here denotes $X$. The marker
derivative at zero is $beta diag(1,1,-2)$, with
field remainder $O(beta Delta^2/h)$ at this
scale. The adjustment on page eight gives a
variation $O(n beta h Delta)$. The leaves on
$norm(X)<=sigma/4$ have derivatives bounded in
sum by $C'n q/sigma^3=o(beta)$, since their
squared distances have modulus at least $c' sigma^2$
by comparison with their values at zero.

#pagebreak()
= Two real zeros on every choice

The final charge changes give $O(n q^4)=
o(gamma rho^2)$. Thus (2) proves (5) using
$n^(-10)/gamma=o(1)$ and $n Delta/gamma=o(1)$.
The errors are uniform over all leaf choices,
and convergence holds also for derivatives on
smaller balls by Cauchy.

Allow arbitrary sequences of choices and pass
to a subsequence with $alpha,eta$ converging.
Use the same symbols for their limits. Write
$Y=(x,y,z)$ and $U=z+alpha$. The limiting field is
$
  Cc(Y)=(U x+eta,U y,(x^2+y^2)/2+alpha^2-U^2).
$
It has two real zeros given by
$
 U=plus.minus sqrt(frac(alpha^2+sqrt(alpha^4+2eta^2),2)), quad
                 x=-eta/U, quad y=0 .
$
At both points the derivative has determinant
$-U(2U^2+x^2+y^2)!=0$. These zeros persist as
simple zeros of the actual scaled field, each
unique nearby by holomorphic convergence and
the implicit theorem. They are real by conjugation
and uniqueness. Their distance roots over the
real positions agree with the chosen signs at
zero. Zeros from different choices are distinct
as lifts. The two zeros on the positive choices
are physical.

We next connect both starts along the polar
curve to a region at large fixed
$
                         (x-ii y)/2=R .
$
Write $B$ for the limiting matrix. By (5) the
limiting polar equations are $B Cc(Y)=0$.

#pagebreak()
= The limiting curve for zero residual

When $eta=0$ we have $alpha=1$. The condition
that $Cc(Y)$ lie on the kernel line of $B$ is
equivalent to
$
 U(xi_2 x-xi_1 y)=0, \
 (x^2+y^2)/2+1-U^2
            -U xi_3 frac(xi_1 x+xi_2 y,a_0)=0 .
$
Indeed these are two independent rows annihilating
$xi$. The zero set is the union of
$
    U=0, quad x^2+y^2=-2, \
    (x,y)=l(xi_1,xi_2), quad
          a_0 l^2/2+1-U^2-U l xi_3=0 .
$
Both are smooth connected complex conics. For
the second the homogeneous quadratic part in
$l,U$ is nonsingular by (4), and both curves
can be written in suitable affine coordinates
as a product of two coordinates equal to one.

Their two intersections have $U=0$ and
$l^2=-2/a_0$. In the second polar equation the
derivative along $l$ there is $a_0 l!=0$. Thus
that equation defines a smooth surface with
coordinates $U,xi_2 x-xi_1 y$ and the first
equation gives a transverse crossing on it.
Away from these crossings the pair has rank two
on its zero set by the factored equation and
smoothness of the two conics.

The second conic contains both real starts.
The first contains, for any fixed large $R>0$,
the point
$
                      Y_R=R nu-frac(1,2 R) overline(nu)-u .
$
The parameter $(x-ii y)/2$ on the first conic
equals $R$ there and is a local coordinate.

#pagebreak()
= The limiting curve for positive residual

When $eta>0$, write $Cc(Y)=w xi$. Then $U!=0$
because $xi_2!=0$. Substituting
$
          x=(w xi_1-eta)/U, quad y=w xi_2/U
$
gives the double cover of $U!=0$
$
    (a_0 w-eta xi_1-xi_3 U^2)^2
      &=(xi_3^2+2a_0) U^4 \
      &quad +2(eta xi_1 xi_3-a_0 alpha^2) U^2-eta^2 xi_2^2 .
$
The polynomial on the right has four simple
nonzero roots. Its discriminant as a quadratic
in $U^2$ is $4 a_0$ times the binary quadratic
on page ten at $(eta,alpha^2)$, and (4) controls
both ends. Hence the curve is smooth and connected,
since a loop around any one root interchanges the
two sheets. The substitutions solve the first
two equations with invertible derivative in
$x,y$ and the remaining equation is regular.
Eliminating $w$ by a nonzero component of $xi$
shows that the original polar pair has rank two.

For large fixed $R$ we again have a point
$
               Y_R=R nu+y' overline(nu)+z' u
$
with $(y',z')$ bounded and $(x-ii y)/2$ a local
coordinate. Indeed divide the polar equations
by $R$ and set $1/R=0$. This gives
$
                   B(2 y' u+(z'+alpha)nu)=0,
$
with invertible derivative since (4) excludes
the kernel line from the span of $u,nu$.
The implicit theorem gives the point with
$norm((y',z'))<=2$ for all sufficiently large
$R$, uniformly by compactness of the limiting
parameters. The same bound holds on page thirteen.

#pagebreak()
= Passage through a crossing

In the central variables the actual smooth polar
curve joins both zeros of page twelve to a point
tending to $Y_R$ with $(x-ii y)/2=R$. Here is a
local justification to ensure that passage is on
one smooth component. For $eta=0$ we need to
cross one of the nodes on page thirteen.

Take such a crossing. By constant
row combinations and the implicit function
theorem use the same surface coordinates nearby
for the perturbed second equation. The other
equation on this surface is a holomorphic
perturbation of the product of the two coordinates.
Its unique nearby critical point has invertible
Hessian. The critical value tends to zero and is
nonzero by rank two of the actual pair on its
zero set, from page nine.

In fixed smaller neighborhoods the equation
therefore becomes $a' b'=c'$ with $c'!=0$ small
in holomorphic coordinates tending to the model
ones. To see this translate the critical point
to zero and subtract its value. Write the
remainder as $w^t M(w)w$ by integrating the
second derivative along segments, with $M$ near
the constant invertible symmetric matrix $M_0$
of the product. The power-series square root
$S=(M_0^(-1) M)^(1/2)$ near the identity is
self-adjoint for $M_0$ in the bilinear sense.
Then $w mapsto S(w) w$ gives the coordinates
by the inverse function theorem. In a small
bidisk the perturbed product equation is a
connected annulus.

Connect the two starts and $Y_R$ on their respective
conics to this bidisk along fixed compact arcs
avoiding the other crossing. For $eta>0$ use
compact arcs directly in the smooth limit curve.
On regular parts continue nearby arcs by a
finite chain of implicit charts, using overlapping
smaller charts at their common endpoints. This
joins the desired points,
with the terminal coordinate fixed by the same
implicit theorem. All these paths stay bounded
in the central scale. Since this works on a
subsequence of every
sequence of leaf choices, the joins hold for
all choices at large $n$ with bounded paths in
the central scale and terminal transverse norm
at most three.

#pagebreak()
= The region along the null line

Return to the $X$ scale. Use coordinates
$
                X=t nu+y overline(nu)+z u .
$
On the line $y=z=0$ the marker square is $h^2$.
The leaf of parameter $s$ has square
$
             Q_s (t)=s^2+s^4+(h-s^3)^2-2t(s+ii s^2).
$
Its simple zero $t_s=s/2+O(sigma^2)$ has modulus
between $sigma/3$ and $2 sigma$. These zeros
have mutual gaps at least $c' sigma/n$ by the
explicit linear approximation and the parameter
spacing. Use the annulus
$
                        R Delta<=abs(t)<=sigma/10, quad "then" quad sigma/10<=abs(t)<=3 sigma
$
with the open disks of radius $h$ about these
zeros removed. The disks are disjoint and well
inside the outer region. On the inner region
use the choices of leaf signs from the center,
and on the outer one take the cover with all
leaf square roots of $Q_s (t)$.

In each region we solve the two polar equations
as a graph with
$
       norm((y,z))<= C_1 W(t), quad W(t)=d_0+n^10 (4 abs(t))^d .                         quad (6)
$
Use $d_0=Delta$ inside and $d_0=rho$ outside.
Here $C_1$ is a sufficiently large fixed constant
and $R$ is chosen larger still, depending on the
limiting matrix. We can work on a neighborhood
of the closed region. In particular
$
           W(t)<=e^(-39P), quad W(t)/abs(t)<=1/R+o(1).
$
Indeed $Delta<=e^(-40P)$, $d=floor(m/3)$,
and $K$ on page seven was chosen large enough
that $n^10 (12 sigma)^d<=e^(-100P)$ for large $n$.
After division by $abs(t)$ the power $d-1$
still gives $o(1)$.

#pagebreak()
= Uniform estimates on the annulus

On (6) the marker square differs from $h^2$ by
$O(C_1 W(t))=o(h^2)$. The other weak squares
differ from $Q_s (t)$ by the same error and
$abs(Q_s (t))>=c' sigma h$. Thus the roots are
defined with the indicated choices by taking
square roots of relative corrections close to
one. Use the marker root near $h$.

On $y=z=0$ the change in marker field from the
center is exactly $beta t nu$. In the whole tube
the first derivatives of this field are bounded by
$
                   C' beta (1+abs(t)^2/h^2).
$
Indeed the numerator has size $O(h+abs(t))$.
Consequently the derivative bound divided by
$gamma abs(t)$ is $O(1/R)+o(1)$ since
$rho=beta/gamma$ and $rho/h^2=o(1)$.
The strength adjustment has derivative bound
$O(n beta h)$ by page eight.

Inside, use the leaf derivative estimate on
page eleven, since the tube lies in
$norm(X)<=sigma/4$. Their changes on the line
from the center cost $o(beta abs(t))$. The
uncanceled field at zero is
$O(Lambda+n q^4)=O(gamma Delta^2)$.
Outside, bound the leaves on every choice in
both value and first derivative by
$
           C' n q (sigma h)^(-5/2)=o(beta sigma)
$
using the lower bound on their squares and
$beta=q/h^3$. The physical leaf values canceled
at zero and the final perturbation also cost
$o(beta sigma)$ there.

By (2) and the adjustment increments we obtain
$
             norm(F(t nu))<=C' gamma abs(t) W(t) .           quad (7)
$
Indeed $n (4 abs(t))^(d+1)<=
C' gamma abs(t)n^10 (4 abs(t))^d$. The constant
in (7) can be taken independent of $C_1,R$.

#pagebreak()
= The graph and its sign choices

The leading transverse columns of the unprojected
field from (2) are
$
                      gamma t (2 u,nu).
$
The errors on (6) have size at most
$
    gamma abs(t) (O(C_1/R)+o(1)) .
$
For the quadratic part use linearity of its
derivative and the bound on $E_2$. For the higher
terms use $n sigma/gamma=o(1)$. The other terms
were estimated on page seventeen.

After projection take the linearization
$gamma t B(2 u,nu)$ with the limiting matrix.
It is invertible because the kernel in (4)
misses the plane spanned by $u,nu$. The derivative
of the varying row matrix times the field costs
$o(gamma abs(t))$ by (7) and the transverse
bounds, while the matrix itself converges to
the limit uniformly. Choose $C_1$ so the inverse
linearization applied to the residual at
$y=z=0$ has norm at most $C_1 W(t)/4$. Choose
$R$ large enough that the inverse applied to the
derivative errors costs at most $1/2$ in operator
norm. Iteration after subtracting the transformed
rows is a contraction into the ball (6). This
gives a unique regular graph there. Holomorphic
continuation follows locally by uniqueness.

At the common circle the outer tube lies in
the inner one for the corresponding leaf choices.
The graphs therefore agree there by uniqueness.

The outer annulus with holes is connected.
A loop around the hole at $t_s$ flips just the
corresponding root on the cover. Thus the cover
is connected, and all changes of leaf choices
are possible over a fixed $t$. The full graph
has the same property using the roots with
relative corrections from page seventeen. Its
position can change slightly between different
lifts over the same parameter. The marker and
stronger roots use single analytic choices
throughout the tube.

#pagebreak()
= Joining the two scales

At $t=R Delta$ each terminal point of page fifteen
has $norm((y,z))<=3 Delta$. Thus
it is inside (6), taking $C_1>=4$. The marker
root there is near $h$. On the central scale,
every leaf distance is close to its nonzero
initial value with the chosen sign. Hence the
terminal point belongs to the graph by uniqueness
for those root choices. This proves connectedness
through all the specified zeros. The paths are
on the smooth curve itself by page nine.

The central part has field $O(gamma Delta^2)$ by (5).
On the annular part, (7) and the transverse
derivative estimates bound it by
$O(gamma abs(t) W(t))$ with fixed $C_1$. Both
bounds are $o(e^(-P))$ and remain so for $H$.
The marker depth is $4P+O(1)$ and all stronger
depths are bounded. This proves (1).

At the circle of radius $h$ about a leaf zero,
that leaf has depth $2P+O_A(log n)$. On a circle
of radius $sigma/n^2$ about the same point its
depth is $O_A(log n)$. The other leaf squares
throughout this closed annulus have modulus
at least $c' sigma^2/n$ by the gaps of page
sixteen. These statements use the relative
estimates on page seventeen and the bounded
anchor distance. Continuity gives every visit
in the range on page three, with $C_*$ chosen
large enough. The punctured parameter domain
allows excursions to each of these annuli
successively.

For fixed large $n$ and successful rows the
connections and visits persist under sufficiently
small real perturbations. Use a finite list of
compact paths including both ends of each visit,
with strict slack at the depth thresholds and
in (1). Each real start persists by its invertible
derivative. Continue the paths by overlapping
implicit charts as on page fifteen and use
continuity of the depths. One can increase
$C_A,C_*$ for slack. This gives no uniform
perturbation radius.

#pagebreak()
= A limit on straight null lines

Here is a separate estimate explaining a precision
limit in this construction. It controls a field on
the *straight line* used to obtain the annular
graph. It leaves open how small the field might
be on a nonlinear polar graph.

Take sites satisfying the same four-column margin
with parameter $L>=log(n+2)$ and $n>=4$. Designate
one as the marker at $p_*$. Choose a real
orthonormal frame and in that frame put
$
  nu=(1,ii,0), quad u=(0,0,1), quad
        c=p_*+h u, quad 0<abs(h)<=e^(-C_0 L)
$
with $h$ real and $C_0$ sufficiently large and
absolute. Use arbitrary complex strengths on the
other sites with maximum modulus one. We allow
any strength at the marker, including zero.

*Line estimate.* For $0<r<=e^(-C_0 L)$, on any
choice of the distance roots along $x=c+t nu$,
$
           max_(abs(t)<=r) norm(F(c+t nu))
                     >=exp(-C n (L+log(1/r))) .                quad (8)
$
Here $F$ is the ordinary physical-coordinate
field continued holomorphically, and $C$ is
absolute. The roots are well defined there
with either choice at zero.

Thus when both the site margins and the disk
radius are inverse polynomial, the negative
logarithm of the supremum cannot exceed order
$n log n$. In the example one can take a disk
of radius comparable to $sigma$ sufficiently
small to avoid the leaf contacts, or decrease
the radius to another inverse polynomial to
meet the hypothesis of (8). The marker offset
can be arbitrarily smaller.

#pagebreak()
= Clusters of projected frequencies

For each other site put
$
 r_l=norm(p_l-c), quad b_l=(p_l-c)/r_l^2=(X_l,Y_l,Z_l), quad
                      w_l=X_l+ii Y_l.
$
All $r_l,norm(b_l)$ and their reciprocals lie
between $e^(-C L)$ and $e^(C L)$, and the $b_l$
have gaps at least $e^(-C L)$ by the inversion
distance formula. These bounds follow from site
separation by the margin and small $h$.

There is a constant $C_2$ so that no three $w_l$
lie in a disk of radius $delta=e^(-C_2 L)$, and
at most one is in the disk of radius $delta$
about zero. To see the first assertion translate
the coordinates by $-c$ and replace the marker
by $c$. The translation preserves the margin
up to a fixed factor by an invertible change of
lifted coordinates. The replacement changes the
column by $O(abs(h))$, so the margin still holds
up to a constant. Divide the three nonmarker
columns by $r_l^2$ to obtain
$
                        (norm(b_l)^2,b_l,1).
$
The marker column is $(1,0,0)$. Hence the three
columns $(b_l,1)$ have least singular value at
least $e^(-C L)$ by eliminating the first entry
with the marker. If their horizontal coordinates
are within $delta$ of one common point they are
within $C delta$ of a rank-two matrix. This is
impossible for large $C_2$. The same argument
with two sites, marker and infinity gives the
second assertion. Indeed the column at infinity
becomes the additional $(0,1)$ after dropping
the first entry.

#pagebreak()
= Isolating the largest coefficient

Choose a nonmarker $i$ with strength of modulus
one. Form a cluster containing $i$ and any
other $j$ with $abs(w_i-w_j)<eta$, where
$eta=e^(-C_3 L)$ is sufficiently small compared
with $delta$ and the separation bounds.
The cluster has size at most two.

Write $a_l$ for the signed strength divided
by $r_l$, absorbing the chosen root signs.
The nonmarker field is
$
       sum_l a_l (norm(b_l)^2 t nu-b_l)(1-2w_l t)^(-3/2).
$
On the stated disk the last factors are analytic
since $C_0$ can be taken large. The marker field
is exactly $lambda(t nu+h u)$ for a constant
$lambda$. Suppose the supremum on page twenty
is $M<=1$. Its first Taylor coefficient shows
$
                      abs(lambda)<=C'(M/r+e^(C L))
$
since the nonmarker first coefficients are
bounded by $e^(C L)$. Divide the $k$th Taylor
coefficients of the projections onto $-nu,-u$
by the numbers $a_k$ of page five, here denoted
by $A_k$ to distinguish them from the strengths.
Using the bilinear dot product gives the moments
$
            sum_l a_l w_l w_l^k, quad
            sum_l a_l Z_l w_l^k-lambda h " " 1_(k=0) .
$
Their moduli are at most $C' M r^(-k)$ by Cauchy,
since $A_k>=1$.

A polynomial of degree at most $n$ with coefficients
bounded by $e^(C_4 n L)$ may now be tested against
either sequence with cost at most
$M exp(C_5 n(L+log(1/r)))$, for a corresponding
absolute $C_5$.

#pagebreak()
= The two moment tests

First suppose $abs(w_i)>=eta^2$. Use the polynomial
$
               W(z)=frac(z,w_i)
                 product_(l " outside cluster")
                      frac(z-w_l,w_i-w_l)
$
over nonmarkers. It vanishes at zero and has
the stated coefficient bounds by the gaps to
the sites outside the cluster. Testing the two moment
lists leaves only
$
                 sum_(l " in cluster") a_l W(w_l) (w_l,Z_l).
$
For a singleton its norm is at least $e^(-C L)$.
For a pair we have $abs(w_i)>=delta/2$, since
otherwise both would be close to zero. Then
$abs(Z_i-Z_j)>=e^(-C L)$ by the gap of the $b_l$.
The determinant $w_i Z_j-w_j Z_i$ has modulus
at least $e^(-C L)$ by making $eta$ sufficiently
small. Thus the pair of columns has polynomially
controlled inverse in $e^L$. Since $W(w_i)=1$
and $abs(a_i)>=e^(-C L)$ we obtain (8).

If $abs(w_i)<eta^2$ the cluster is a singleton.
Omit the initial $z/w_i$ factor in $W$. Then
$abs(W(0))<=2$ since each factor differs from
one by at most $eta$ there and $n eta$ is small.
The vertical test leaves
$
                    a_i Z_i-lambda h W(0).
$
If $M>=r$ then (8) already holds. Otherwise
$abs(lambda)<=e^(C L)$, so the second term is
smaller than half the first for large $C_0$,
using $abs(Z_i)>=e^(-C L)$. This completes (8).

All constants for the gaps and tests can be
chosen before increasing $C_0$. The estimate
uses the affine dependence of the squared
distances on $t$.

The example and the line estimate are paper
results.
