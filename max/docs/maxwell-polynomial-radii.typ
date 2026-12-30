#set document(title: "Polynomial thresholds for two Coulomb distances")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.6pt, lang: "en")
#set par(leading: 0.72em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#let dc = link("maxwell-deep-cone.typ")[deep cone argument]
#let dw = link("maxwell-dormant-witnesses.typ")[missing radii theorem]
#let cc = link("maxwell-cone-clearance.typ")[tilted slices]
#let pc = link("maxwell-packet-curves.typ")[packet count on a curve]
#let ct = link("maxwell-contact-transfers.typ")[transfer theorem]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball theorem]
#let ii = math.upright("i")
#let card = math.op("card")
#let diam = math.op("diam")
#let wedge = $∧$
#let dist = math.op("dist")
#let Wr = math.op("Wr")
#let deg = math.op("deg")

= Missing radii at polynomial depths

Suppose the Coulomb field is small and
one normalized squared distance is small
too. We give a restriction on a *second*
distance. At inverse polynomial site
margins we use only a polynomial in the
site count times one plus the logarithmic
depth of the second strength. The other
strengths are unrestricted.

Compared to the #dw this works further
into the second contact. But the new
threshold for the second contact can
also be sublinear, for example if few
terms matter in an angular equation.
We give a test for this even with many
terms. It asks about smallness on a disk
on the exact conic of the two contacts.

We use a determinant that removes the
second strength and a different equation
in which it supplies a constant term.
The product of the latter equation over
the angular roots is holomorphic, even
through collisions. Its value at the
center pays for a Jensen estimate. A third
charge arbitrarily close to its distance
divisor is allowed throughout.

We prove these results on paper and give
a sign consequence for exit from a region
with a deep first contact.

#pagebreak()
= Data

Let $n>=4$, $ell=log(n+2)$, $A>=1$ fixed.
Take real sites $p_l$ of norm at most two
in three dimensions. Require every four
distinct columns among
$
                   (1,p_l,norm(p_l)^2), quad (0,0,1)
$
to have least singular value at least
$n^(-A)$, using a zero middle block for the
last column. Use complex charges with
$
  0<abs(q_l)<=abs(q_1)=1, quad D_l=-log abs(q_l).
$
Use bilinear products and Hermitian norms.
For $z in CC^3$ write
$
 b_l=p_l-p_1, quad c_l=norm(b_l)^2, quad u=z dot z, \
 G_l=1-2 b_l dot z+c_l u, quad s_l=-log abs(G_l), \
 a_l=z-u b_l, quad C_l=(a_l,z times b_l)
$
with depth $+infinity$ at a zero. For a
list $S$ containing $1$ take any roots
$v_l^2=G_l!=0$ on $S$, $v_1=1$, and put
$
                    H_S=sum_(l in S) q_l C_l/v_l^3 .
$
Fix distinct $j,i$ other than $1$, in order
as first and second contact. Use $i in S$,
$j in.not S$. No root is needed at $j$.
The tested inequalities, at depth $P$, are
$
         s_j>=P, quad norm(H_S wedge C_j)<=e^(-P).            quad (1)
$
On the full graph one can use $S$ equal
to all labels except $j$. In fact adding
the term of $j$ to $H_S$ has no effect on
the exterior product.

#pagebreak()
= The depth estimate

Use parameters $T,P>0$, and a fixed list
$J$ of labels other than $1,i,j$. Require
$
          D_l>=3P quad (l in S without (J union {1,i})).
                                                               quad (2)
$
One may simply include every remaining
label in $J$. Put
$
 M=2+card J, quad W=M^2 ell+M^(5/2) sqrt(ell).
$
Constants $C,c$ can change, with $C$ large
and $c>0$ small, depending only on $A$.
All results hold for sufficiently large
$n$ in terms of $A$.

*Theorem 1.* If
$
        T>=C W, quad P>=C W(1+D_i),                           quad (3)
$
the set of real numbers $y=s_i>=T$ in (1)
has length at most $e^(-T)$. This includes
the union over all $S$ as in (2), all root
choices and all complex positions. We use
outer length, so no regularity is needed.
In particular there is a common missing
value in $[T,T+1]$.

At full size this uses $O(n^(5/2) sqrt(ell))$
for the second threshold and that same
cost times $1+D_i$ for the first. The
#dw uses $O(sqrt(n) ell)$ for the second,
with a much higher first threshold.
Here $T$ can be $o(n)$ if
$
                   M=o(n^(2/5) ell^(-1/5)).
$
A strength beyond the cutoff in (2)
may still contribute substantially
because of a small denominator.

#pagebreak()
= A local test

We will give a collection of angular disks
on $G_j=G_i=0$, using the site data and
the list of terms retained at a point.
The disks have inverse polynomial radii
and fixed enlargements. There are at most
$n^C$ choices of chart before choosing
the list and signs. On each disk we have
two holomorphic functions
$
                              R, quad E .
$
They use exterior terms only, omitting
$i,j$. Their precise formulas below include
a chart at a third contact. The choices
match a tested point by keeping its angular
coordinate and continuing the ordinary
roots to the conic. Write $norm(dot)_0$
for the supremum on the inner eighth of
a disk. A small supremum is required on
the disk of the chart, with its given signs.

*Theorem 2.* Suppose
$
     T>=C ell, quad P>=C(T+M)(1+D_i).                         quad (4)
$
Outside a common set of $y>=T$ of length
at most $e^(-T)$, every point of (1) with
$s_i=y$ satisfies
$
                         norm(R)_0<=e^(-c T) .                quad (5)
$
This holds for every matching chart.
If also
$
  D_i>=C W T, quad P>=C W (T+M)(1+D_i),                      quad (6)
$
then for $T<=y<=2T$ we have in addition
$
                         norm(E)_0<=e^(-c T)                  quad (7)
$
after enlarging the exceptional set within
the same length budget. We give this
second test for the indicated higher
strength depth. It uses a comparison
on an annulus.

#pagebreak()
= Geometry of the charts

In (1) we may use (6) of the #dc, giving
$
    norm(z)+abs(u)+max_l abs(G_l)<=n^C, \
    abs(q_l/v_l^3)<=n^C quad(l in S).
                                                               quad (8)
$
Also at most three squared distances are
below a sufficiently small inverse power
in modulus. The corresponding columns
$C_l$ admit a polynomially bounded left
inverse for two or three such labels. These
facts apply even at $G_j=0$ and any $S$
here. Rescale sites from radius two to
one and double $z$ to use that reference. In particular
$
                         y<=2 D_i/3+C ell .                   quad (9)
$
Thus for (3) we may assume $T<=2D_i/3+C ell$.
This allows us to require $P$ larger than
any needed fixed multiple of $T$ in that
proof. The same requirement in (4) follows
directly from the hypothesis.

Use the coordinates in (6), (7) of the #cc.
Write $h_l=b_l/c_l$ for $l!=1$ and take
a real orthonormal frame so
$
 h=(h_i+h_j)/2, quad h_i=h+a e_3, quad a>0 .
$
In $z=h+sum x_l e_l$ put $t=x_1+ii x_2$,
$t'=x_1-ii x_2$, $xi=G_i$, $eta=G_j$. Then
$
 x_3=frac(eta/c_j-xi/c_i,4a), quad
 t t'=frac(xi/c_i+eta/c_j,2)-a^2-x_3^2 .                    quad (10)
$
Here $a$ and its inverse have polynomial
bounds. With both $s_i,s_j>=T$ the bounds
on position ensure $t$ and $1/t$ have
polynomial bounds. The vertex of either
cone is outside this region.

#pagebreak()
= A third contact

Include $h_* =0$, $c_* =1$, $G_* =u$ just
for the geometry. On the conic $xi=eta=0$,
write $A_l (t)=G_l$. For $l!=1,i,j$ including
$*$, put $h_l-h=sum b'_m e_m$ and
$d=b'_1+ii b'_2$. Then
$
   frac(A_l (t),c_l)=norm(h_l-h)^2-a^2-overline(d)t+a^2 d/t .
                                                               quad (11)
$
All $t A_l$ are quadratics with simple
zeros, at polynomial distances from zero
and infinity in the sense that the moduli
and inverse moduli are bounded by a
polynomial. All pairwise gaps have inverse
polynomial lower bounds, by pages six and
seven of the #cc. Also $abs(d)>=n^(-C)$.

Near each zero of $A_k$ for an actual
exterior label, (10) permits the coordinates
$
                       (G_k,xi,eta) .
$
The coordinate changes have polynomial
bounds up through any fixed derivative
order on disks of inverse polynomial
radii. Indeed $partial_t G_k$ has modulus
at least $n^(-C)$ at the center. Use the
implicit function theorem with polynomial
bounds on the second derivatives, or
solve by contraction after the linear term.
All other exterior squares stay away from
zero in inverse polynomial units.

At this center $C_i,C_j,C_k$ have a
polynomial left inverse, and $C_i,C_j$
have one everywhere on the bounded part
of the conic. We use the two-column
statement on the polynomial range of $t$
and $1/t$ from (10). Both assertions are
the contact estimates on pages five and
six of the #pa.

#pagebreak()
= The disks and the lists

Take small inverse polynomial neighborhoods
at the third contacts in (11), and work
inside them with angular variable $s$,
$
                              s^2=G_k .
$
This uses a disk centered at zero. Keep
the term of $k$ if present in $S$, regardless
of its size. Use $s=v_k$ then, and either
root, possibly zero, if $k in.not S$.
On ordinary disks use $s=t$. A disk is
always taken with twice its radius still
in the specified chart.

On both kinds take a holomorphic linear
functional $L$ on the six entries with
$
              L C_i=1, quad L C_j=0, \
          L C_k=0 quad "on a third contact chart".           quad (12)
$
Use an invertible minor of the columns at
the center, on a fixed enlargement where
its inverse stays polynomially bounded.

Here are further details of choosing sizes.
First choose the third contact disks so
(12) and the ordinary exterior clearances
there hold with relative variation below
$1/100$ for the nonvanishing exterior
squares other than $G_k$. Outside their
inner sixteenths on the conic every
exterior square has an inverse polynomial
lower bound. Cover that remaining range
by inner sixteenths of ordinary disks with
the same variation bounds on all exterior
squares. A grid uses $n^C$ disks. We may
omit $G_*$ from these requirements.
All charts allow $abs(xi),abs(eta)<=n^(-C)$
by choosing these radii small last.

#pagebreak()
= Matching

Choose the charts on a slightly enlarged
polynomial range for $t,1/t$. At the
tested point the two parameters $xi,eta$
change each ordinary $G_l$ at fixed $t$
by at most $n^C e^(-T)$ from the conic.
Thus a chart covers each tested point with
its angular coordinate in the inner eighth.
For a third chart use also the square root
bound $O(n^C e^(-T/2))$ up to sign. Work
with any such chart containing the point
in its given coordinates. Choose each
ordinary root by continuation from that
point, using the near-one root of its ratio.
These are the matching choices in Theorem 2.

Use an exterior list $B$ consisting of
$1$, the labels of $S inter J$ and, in a third
chart, $k$ if in $S$. All other terms of
$S$ except $i$ have total size $<=e^(-2P)$
by (2) and the ordinary bounds on their
denominators. On the chart put
$
 Delta_l=det(a_l,a_j,a_i), quad
 R= b(s) sum_(l in B) frac(q_l Delta_l,v_l^3), \
 E=sum_(l in B) frac(q_l L C_l,v_l^3),
                                                               quad (13)
$
where $b(s)=s^3$ in a third chart and
$b(s)=1$ otherwise. Omit the identically
zero contribution of $k$ to $E$. In $R$
the $k$ term reduces to $q_k Delta_k$.
These formulas are holomorphic in
$s,xi,eta$ on the enlarged disks with
polynomial bounds including fixed order
derivatives. We use the same letters on the
conic, as in the statement of Theorem 2.

#pagebreak()
= The two inequalities

Write $w=v_i$ at a tested point. Henceforth
put $eta=0$ in (13), and show the radial
variable as $w$ by setting $xi=w^2$. Put
$
                  U(s,w)=q_i+w^3 E(s,w) .
$
By (1), at the actual point we have, after
subtracting a multiple of $C_j$,
$
   norm(H_S-lambda C_j)<=n^C e^(-P)
$
for some $lambda$, by the lower bound on
$norm(C_j)$. The determinant in (13)
kills both $C_i$ and $C_j$ by restriction
to the first three entries. Applying (12)
gives the other equation after multiplying
by $w^3$. By the bounds of page eight we
may change $eta$ to zero at fixed $s,xi$.
Consequently, at the matched $s,w$,
$
            abs(R(s,w))+abs(U(s,w))<=e^(-P/2).               quad (14)
$
No small root has been divided out in this
transfer, other than in the original field.
In particular the change in $eta$ is taken
*after* the pole of $k$ has been removed.

For fixed $i,j,J$ there are at most
$
                              n^C 2^(C M)                    quad (15)
$
choices of these two functions on the
disks, including choices of $B$. The roots
other than $w$ and the possible variable
$s$ account for at most one bit each.
The remaining terms in (2) require no
count. Estimates below hold for each
choice, with no dependence on the sign
of $w$.

#pagebreak()
= An angular lower bound

We prove, on every disk just specified,
$
                         norm(R)_0>=e^(-C W).                quad (16)
$
Work first in $t$ on the exact conic and
remove the factor $b(s)$. The resulting
function
$
               F=sum_(l in B) q_l Delta_l A_l^(-3/2)
$
is a sum of at most $M$ terms, with
$A_1=1$. Each coefficient apart from
the radical is rational of absolutely
bounded degree by (10). The signs are
allowed to change by continuation.

For all choices at sufficiently large
$abs(t)>=n^C$ we have $abs(F)>=1$.
Indeed with $e=(e_1-ii e_2)/2$ we have
$
     z=t e+h+O(n^C/abs(t)), quad
                u=2t h dot e+O(n^C).
$
The leading coefficients $h dot e$ and
$det(e,b_j,b_i)$ have modulus at least
$n^(-C)$. To see this use that $h_i,h_j$
have a polynomial lower bound on their
area by translation and inversion of site
columns, as on page nine of the #dc.
Their difference is $2a e_3$. The
projection of $h$ onto the real first two
coordinates has polynomially bounded
inverse length, and the real normal to
$h_i,h_j$ lies in this plane. Taking the
dot with $e$ uses the length in this plane
up to a factor two. Finally $b_i,b_j$
are polynomially controlled rescalings
with polynomially bounded inverse factors.

#pagebreak()
= A triangular differential system

Thus $Delta_1=u^2 det(z,b_j,b_i)$ has
modulus at least $n^(-C) abs(t)^3$. By
(11) the other terms together cost at most
$n^C abs(t)^(3/2)$. This proves the claimed
dominance.

To propagate the bound, take a maximal
linearly independent list $f_1,...,f_p$
of germs of the terms of $F$, over the
constants. It spans $F$ and $p<=M$.
Use derivatives in $t$ and write
$
 W_0=1, quad W_r=Wr(f_1,...,f_r), \
 U_r=Wr(f_1,...,f_(r-1),F), quad
                        Y_r=U_r/W_(r-1) .
$
The $W_r$ are nonzero as germs by the
distinct Taylor orders argument on page
eight of the #pc. In particular $Y_1=F$.
Away from the singularities,
$
   Y'_r=Y_(r+1)+h_r Y_r, quad
       h_r=frac(W'_r,W_r)-frac(W'_(r-1),W_(r-1)),
            quad Y_(p+1)=0 .                                 quad (17)
$
For $r<p$ use the determinant identity
$
    W_r U'_r-U_r W'_r=W_(r-1) U_(r+1)
$
from (9) there. For $r=p$ the quotient
$U_p/W_p$ is constant by the span property.
The relation holds after continuation,
even if some $U_r$ vanish identically.

#pagebreak()
= Costs of the diagonal entries

Each $W_r^2$ is rational of degree $O(r^2)$.
In fact a term $f$ in a column has $f^2$
rational of bounded degree. After division
by $f$ the successive entries are produced
from $1$ by
$
                  b mapsto b'+b f'/f .
$
The logarithmic derivative is rational with
only simple finite poles in a bounded number
of points, and
is regular at infinity. Thus through order
$r-1$ the column after division has a common
pole divisor of degree $O(r)$. Taking all
columns and restoring the squared factors
gives the assertion.

Consequently, with multiplicities and
absolute weights, we have finite positive
atomic measures $mu_r$ such that
$
   abs(h_r (t))<= integral frac(dif mu_r (v),abs(t-v)), quad
                             mu_r (CC)<=C r^2 .              quad (18)
$
Use half the zeros and poles of $W_r^2$
and $W_(r-1)^2$ in the plane. We can
include all singularities of the individual
terms as a separate excluded set of $O(M)$
points.

Fix any disk of inverse polynomial radius
in the bounded $t$ range of a chart, with
$F$ holomorphic on the disk. We first
assume this disk avoids all the individual
singularities. Choose a point $b$ in its
inner half. We choose it to be at inverse
polynomial distance from every excluded
point and every atom of (18), by area,
since the number is polynomial. Choose
another such point $b'$ in the dominance
region with $abs(b')<=n^C$.

#pagebreak()
= An integral along a path

There is a path between $b,b'$ of polynomial
length avoiding these points, with
$
               integral max_(1<=r<=p) abs(h_r (t)) abs(dif t)
                                                    <=C W .  quad (19)
$
To see this connect both endpoints by
straight segments to a common random
point uniform in a disk about zero of
polynomial radius $R_*$ containing them
in its inner half. Almost surely we avoid
all the forbidden points. From either
endpoint, denoted by $b$ in this argument,
the expected integral of a nonnegative
function $h$ is bounded by
$
      C integral_(abs(t-b)<=2 R_*) frac(h(t),abs(t-b)) dif A(t)
$
by polar coordinates and the uniform
density bound on the direction.

Within half the minimum clearance of $b$
the integral for the maximum in (19) is
$O(M^2)$ by (18). Use $O(ell)$ dyadic
shells of radii $r_0$ for the rest, writing
$r_0<=abs(t-b)<=2r_0$. Terms coming from
points $v$ with
$
                       abs(v-b) in.not [r_0/2,4r_0]
$
cost $O(M^2)$ per shell by the same
inequality. Let $m_r$ be the mass of
$mu_r$ in the displayed interval of
radii, for this shell.

#pagebreak()
= Averaging over the shells

Partition the shell measurably by an
index $r$ attaining the largest of the
remaining integrals in (18). If the part
of index $r$ has area $A_r$, then
$
              integral_("part" r) frac(dif A(t),abs(t-v))
                                <= C sqrt(A_r)
$
by splitting at radius $sqrt(A_r)$.
Null sets can be omitted. Thus the shell
cost from the remaining parts is bounded by
$
    frac(C,r_0) sum_r m_r sqrt(A_r)
                   <= C lr((sum_r m_r^2))^(1/2).
$
Now $m_r<=C M^2$ and over all shells and
indices the masses sum to $O(M^3)$ by
bounded overlap and (18). Cauchy–Schwarz
over shells gives total cost at most
$C M^(5/2) sqrt(ell)$, proving (19)
after adding the other costs.

Use a disk about $b$ with inverse polynomial
radius small enough to keep the clearances
and remain in the initial disk. All $h_r$
are bounded there by $n^C$. From the
supremum of $F$ on that disk we bound
all $abs(Y_r (b))$ by $n^(C M)$ times
the supremum, using (17) forward in the
index. Indeed shrink to half radius in
$M$ equal steps for Cauchy's derivative
estimate. Along the chosen path use (17)
as a first order system. The off-diagonal
entries equal one. We explain how to
avoid a cost exponential in the length
of the path.

#pagebreak()
= Propagation back to the disk

Let $R>=1$ exceed the polynomial path
length, still with $R<=n^C$ in this
paragraph. Replace $Y_r$ by $R^(r-1)Y_r$.
The off-diagonal entries become $1/R$
and the diagonal entries are unchanged.
In the maximum norm the matrix bound
integrated along the path is now at most
$1+C W$. Grönwall's inequality gives
$
        1<=abs(F(b'))<=exp(C W) sup_"disk" abs(F) .
$
Using a disk inside the inner eighth gives
(16) on an ordinary chart.
In a third chart use an inverse polynomial
disk in $t$ corresponding to part of the
inner eighth in $s$, with $abs(s)$ bounded
below there by an inverse polynomial.
Such a disk exists by the nonsingular
coordinate $G_k$ and the squaring map,
using a point with $abs(s)$ one sixteenth
of the chart radius. It avoids the marked
point itself and all other singularities.
Restoring the factor $s^3$ proves (16)
there too.

The argument uses no conditioning of a
basis of the germs. Small constants in
individual Wronskians are removed in the
equation (17). The lower bound is on an
entire disk in the sense of a supremum,
so high multiplicity at its center causes
no exception.

#pagebreak()
= Preparing the angular equation

We record a disk estimate with absolute
constants. Suppose $f$ is holomorphic
past a closed disk, bounded by $e^a$
there and with supremum at least $e^(-a)$
on its inner eighth, $a>=1$. Rescale to
unit radius. There are at most $C a$
zeros in radius $3/4$, with multiplicity,
by Jensen or the Blaschke factors evaluated
in the inner eighth. More precisely
on radius $2/3$ we have
$
  abs(f(s))>=e^(-C a) product_z frac(abs(s-z),2),             quad (20)
$
using those zeros. Indeed divide by the
unit disk Blaschke factors and apply Harnack
to the nonnegative difference between
$a$ and the log modulus of the quotient in
radius $3/4$. Use the lower test point and
the factor bound $abs(s-z)/2$.

There is a circle of radius between $1/3$
and $1/2$ with
$
                    min abs(f)>=e^(-C a) .                   quad (21)
$
Use $abs(s-z)>= abs(abs(s)-abs(z))$ in
(20) and average the negative log of each
factor over the radius. The average cost
is bounded by an absolute constant.
This choice avoids an extra logarithm
in $a$.

Apply this first to $R(s,0)$ in the
notation of (14). For Theorem 1 take
$a=C W$ using (16). For Theorem 2 we
work on a disk violating (5), taking
$a=c T$. Here $c$ is a sufficiently
small absolute constant and $C$ in the
lower bound on $T/ell$ is taken large
after it, to cover polynomial bounds.

#pagebreak()
= A product over the angular roots

In either case use $T$ sufficiently large
compared with $a$, so the lower bound on
the circle in (21) is at least $e^(-T/100)$.
For all $abs(w)<=e^(-T/4)$ the change in
$R$ from $w=0$ is at most $n^C abs(w)^2$.
Thus $R(s,w)$ is nonzero on the same
circle, with lower bound $e^(-T/50)$.
There are $d<=C a$ zeros inside with
multiplicities, independent of $w$.
Use the polynomial in $X$
$
              p_w (X)=product_(R(s,w)=0)(X-U(s,w))
$
over these zeros, with empty product one.
Its coefficients are holomorphic in $w$.
Indeed power sums are given by integrating
$U^h (partial_s R)/R$ on the circle divided
by $2pi ii$, and one can use the Newton
identities. Put $B(w)=p_w (0)$. Then
$
              abs(B)<=2^d, quad B(0)=(-q_i)^d .              quad (22)
$
Here $abs(U)<=2$ throughout by (8), (13)
and the factor $w^3$ in $U$.

At a point satisfying (14) we have
$
                         abs(B(w))<=e^(-P/3) .                quad (23)
$
Indeed $frac(p_w (U(s,w)),R(s,w))$ extends
holomorphically in $s$ on the disk inside
the circle. Each angular zero of order $m$
supplies at least $m$ factors vanishing
there. On the boundary this quotient has
modulus at most $4^d e^(T/50)$. Use the
maximum principle, (14) and the bound
$d 4^d$ for the derivative of $p_w$ on
$abs(X)<=2$. This proves (23) with the
available size of $P$.

#pagebreak()
= A radial estimate

We give the details of estimating *length
in log radius*. Normalize (22) on its disk by
$
             f(z)=2^(-d) B(e^(-T/4) z), quad
           -log abs(f(0))<=H:=d(1+D_i) .
$
We have $abs(f)<=1$. If $d=0$ there is
no (23). For $y>=T$ our points have
$
               abs(z)=e^(-x), quad x=y/2-T/4>=T/4 .
$
We claim that for $P>=C H$ the possible
$x$ in (23) have length at most
$
                   C exp(-c' P T/H)                          quad (24)
$
with absolute positive $c'$.

Divide out the Blaschke factors for zeros
in radius $1/2$. The remaining negative
logarithm is at most $C H$ at our points
by Harnack from zero. For the zeros $b$
in this radius, Jensen gives
$
                          sum_b log(1/abs(b))<=H .
$
Their negative log factor costs are
bounded by
$
       log frac(2,max(abs(b),e^(-x)))
                 +log frac(1,1-e^(-abs(x-x_b))),
                       quad x_b=-log abs(b).
$
This follows from the reverse triangle
inequality. The first costs sum to $O(H)$.
For $x_b<T/8$ the second costs sum to
$O(H)$ as well, using $x>=T/4$.

#pagebreak()
= A common set of bad radii

The remaining $m'$ zeros number at most
$8H/T$. If there are none, (23) is
impossible. Otherwise (23) requires
$
         sum_(x_b>=T/8) log frac(1,1-e^(-abs(x-x_b)))
                                                >=P/4
$
for a sufficiently large absolute constant
in $P>=C H$. Exponentiate after dividing
by $2m'$. Convexity bounds the result by
the average of the individual exponentials
at exponent $1/2$. After subtracting one,
each of those has integral over the whole
real line bounded by an absolute constant.
This proves (24). In particular there is
no extra factor depending on $D_i$ from
the length of its possible range.

For (3) we have $H<=C W(1+D_i)$, and in
(4) we used $H<=C T(1+D_i)$. Thus in either
case we may take
$
                     c' P T/H >= C' (T+M)
$
with $C'$ as large as needed, since in
(3) we already have $T>=C W$. Summing (24)
over (15) and using $dif y=2 dif x$ in
the change of variable gives total length
at most $e^(-2T)$. Apply the comparison only
to disks violating (5) in Theorem 2.
This proves Theorem 1 and the first part
of Theorem 2.

#pagebreak()
= Exchanging the two equations

For the second part of Theorem 2 take
a disk violating (7). We continue to use
the full estimate (16) for $R$, allowing
$W$ much larger than $T$. Apply (21) to
$E(s,0)$ with $a=c T$. On the resulting
circle in $s$ we have modulus at least
$e^(-T/100)$. Use the annulus in $w$
given by
$
    T/4 < x=-log abs(w)< b', quad
                              b'=frac(D_i-T/10,3) .
$
Write
$
          tau=q_i/w^3, quad D(s,w)=E(s,w)+tau .
$
Since
$abs(tau)<=e^(-T/10)$ and the change in
$E$ from zero is at most $n^C abs(w)^2$,
we have $abs(D)>=e^(-T/50)$ on the chosen
angular circle. The number $d$ of zeros
inside is constant with $d<=C T$.

Form the product on the annulus
$
                Z(w)=product_(D(s,w)=0) frac(R(s,w),N_0)
$
where the division by $N_0$ applies to
*each* factor, with $N_0=n^C$ sufficiently
large. Thus $abs(Z)<=1$. The argument of
page seventeen gives holomorphy and, for
a point of (14) in $T<=y<=2T$,
$
                             abs(Z(w))<=e^(-P/4).             quad (25)
$
Indeed $x=y/2$ and there
$abs(D)<=e^(-P/2+3T)$. The same quotient
argument uses the normalized values
$R/N_0$. We may assume $d>0$.

#pagebreak()
= A lower bound near the inner boundary

Use (20) for $R(s,0)$ with $a=C W$ by
(16). We use unit angular coordinates
for this step. There are at most $C W$
zeros $s_l'$ in (20). Choose
$
             e^(-T/5)<=r<=2e^(-T/5)
$
with distance at least $e^(-T/5)n^(-C)$
from all $abs(E(s_l',0))$, possible by
length. On the entire circle $abs(tau)=r$,
$
         x=x_0=frac(D_i+log r,3), quad b'-x_0 asymp T .
$
In particular $x_0>=D_i/4$ by (6). At every
zero of $D$ used for the product on this
circle, the distance to all $s_l'$ is
at least $e^(-T/4)$. Indeed
$
          abs(abs(E(s,0))-r)<=n^C e^(-2x_0)
$
and the derivative of $E$ has polynomial
bound, so use the choice of $r$ and the
size of $T/ell$. Equation (20) gives
$
                          abs(R(s,0))>=e^(-C W T).
$
The correction to $R(s,w)$ is at most
$n^C e^(-2x_0)$, smaller than half this
lower bound by (6). This is the step
requiring the additional size of $D_i$.
We conclude
$
              - log abs(Z(w))<=C d W T quad (x=x_0).          quad (26)
$
Avoiding the *moduli* of the forbidden
shifts gives this estimate at every angle.

#pagebreak()
= A mean on a long annulus

Write $u_0=-log abs(Z)$ and let $m(x)$
be its mean in angle. It is nonnegative
and concave, with downward slope jumps
equal to the numbers of zeros of $Z$ at
the given radii. Indeed on a compact
subannulus remove the finitely many
zero factors there. The mean of the
remaining logarithm is affine and each
zero contributes $min(x,x_l)$ to $m$
for $x_l$ its negative log radius, by
the circular mean formula.

Use (26), comparing with the chord
joining $x$ and a point tending to $b'$.
For $T/4<x<x_0$ we obtain
$
        m(x)<=C d W T frac(b'-x,b'-x_0)
                       <= H_1=C' d W D_i .                   quad (27)
$
In particular this holds up to $3T$.
By concavity and the bound $0<=m<=H_1$
on this larger interval there are at
most $C H_1/T$ zeros with
$
                         T/3<=x_l<=2T .
$
Indeed bound the slopes on both sides by
secant slopes from the larger interval,
using the available margins of order $T$.

We pass from this mean to a bound at all
angles up to logarithmic singularities.
Write the zeros just counted as $w_l$
including multiplicity. The function
$
           u_1=u_0+sum_l log abs(w-w_l)
$
is harmonic for $T/3<x<2T$, including
the removable points.

#pagebreak()
= All angles in the middle

Choose $x_-$ in $[T/3,5T/12]$ and $x_+$
in $[3T/2,2T]$, both interior, so that
on these two circles
$
                   -sum_l log abs(w-w_l)<=C H_1 .
$
In fact each term costs at most
$
          min(x,x_l)+log frac(1,1-e^(-abs(x-x_l))) ,
$
whose average over either interval is
$O(T)$, uniformly in the angle. We have
$u_1>=-C H_1$ between the circles by the
minimum principle. Also $u_1<=u_0$ and
its circle mean there is at most $H_1$.
In $T/2<=x<=T$ it follows that
$u_1<=C' H_1$ at every angle. Apply
Harnack to the nonnegative shifted function
in the logarithm coordinate on a disk
of radius ten around a point of that
circle, comparing all angles. The disk is
inside the strip for sufficiently large $T$.

Thus (25) requires
$
    sum_l log frac(1,1-e^(-abs(x-x_l))) >=P/5
$
once $P>=C H_1$. Exactly as for (24)
the possible $y=2x$ have length at most
$
                         C exp(-c' P T/H_1) .
$
By $d<=C T$, (27) and (6) this exponent
absorbs (15) and gives total length at most
$e^(-2T)$. This proves (7), completing
Theorem 2.

#pagebreak()
= Consequence for the exterior field

Here is one interpretation of the two tests
together. At a matching chart satisfying (5),
(7), return to the exact conic and use
$
               H_B=sum_(l in B) frac(q_l C_l,v_l^3).
$
Then throughout the inner sixteenth,
$
                norm(b(s) H_B wedge C_j)<=e^(-c' T).         quad (28)
$
Use the holomorphic extension at $s=0$
in a third chart. In particular if $k$
is retained on such a chart,
$abs(q_k)<=e^(-c'' T)$ by evaluation at
zero and independence of the columns.

For the proof choose a circle between
the inner sixteenth and the inner eighth
where $abs(u)>=n^(-C)$. This is possible
by (11) with $*$ in an ordinary chart,
avoiding two roots. In a third chart
the roots of $A_*$ are separated from
the center and the chart can be taken
small enough from the start. On this
circle, $a_i,a_j$ are independent with
polynomial inverse bounds. Indeed
$
 a_l dot a_m
   =frac(u,2)(G_l+G_m-u norm(b_l-b_m)^2)
$
so the bilinear Gram determinant is
bounded below in modulus by an inverse
power. Consequently by (5) the first block
of $b(s) H_B$ is within $n^C e^(-c T)$
of a linear combination of $a_i,a_j$.

The second block is obtained from the
first block $a'$ by $-z times a'/u$, for
the field and both columns. Thus the same
estimate holds with all six entries.
Applying (12) and (7) makes the coefficient
of $C_i$ small as well. The maximum
principle now gives (28).

#pagebreak()
= A region with one deep label

We give a way to use the tests with
arbitrary $D_j$. Use the full graph on
a compact connected bordered Riemann
surface with smooth nonempty boundary.
Take $z$ and all the nonvanishing roots
holomorphic past the closure, and use
$H$ for the full field. Require
$
                            norm(H)<=e^(-2P)
$
throughout, with $T,P>=C ell$. Use
$norm(z)+max abs(G_l)<=n^C$ as for the
normalized polar curve on page two of
the #cc. In particular where $s_j>=P$
we have (1) for $S$ all labels except $j$.

Take an interior point $Q$ with $s_j>P$.
Use a list $I$ of labels other than $j$,
allowing the anchor. Require for each
$i in I$ other than $1$
$
                            s_i (Q)<T
$
and one of the following, with its own
$J$ satisfying (2).

+ The estimates (3) hold.
+ The estimates (4) hold, and at every
  point with $s_j>P$, $T<=s_i<=T+1$,
  at least one matching chart fails (5).
+ The estimates (4), (6) hold, and at
  every such point at least one matching
  chart fails one of (5), (7).

Then $s_i<=T+1$ on the closure of the
component of $s_j>P$ containing $Q$.
Indeed each such $i$ has a missing
intermediate level by the theorems.
This also holds for $1$, with $s_1=0$.
The last two alternatives may be checked
on that component alone.

#pagebreak()
= Exit with a sign estimate

Set $x=s_j-P$, $x_0=x(Q)>0$, and take
$X>=x_0$ bounding $x$ on the component.
Write
$
        h=1+ceil(log_2 (X/x_0)), quad
        K=n^(2/3) ell, quad B=frac(K+T,1+log(1+T/K)).
$
A packet prescribes an open half-plane
through zero per root. From any specified
input signs on $I$, using the convention
$
             v_l=epsilon_l sqrt(abs(G_l))
                              exp(ii arg(G_l)/2),
                    quad 0<=arg(G_l)<2pi ,
$
there is a common list of at most
$
     n^C 2^(n-card I)
            sum_(a=0)^(min(n,floor(C h B))) binom(n,a)       quad (29)
$
packets capturing harmonic measure at
least $4^(-h)$ from $Q$ at exit from the
whole surface, with $s_j>P$ at exit.
The list needs only the input signs, the
list $I$, the sites with their order and
the numerical bounds.

Thus if $X<=2x_0$, we pay at most a constant
factor in probability however large the
depth of the strength at $j$. More generally
$
                n-card I=o(n), quad h B=o(n)                 quad (30)
$
give $exp(o(n))$ packets and probability
at least $exp(-o(n))$. Indeed $h=o(n)$,
and the binomial sum has this size by
the usual entropy bound. For example
$T=n^beta$, $2/3<beta<1$, permits
$h=O(log n)$.

#pagebreak()
= A comparison through one doubling

Use the cyclic order of pages five to seven
of the #ct restricted to $I$. Its proof
applies to these position bounds, with a
constant multiple of $ell$ for the site
and size costs. If necessary rescale the
sites from radius two to one, multiplying
$z$ by two. This preserves the $G_l$ and
only changes the polynomial margins by
fixed factors. Relative switches refer to
changes of sign along this order in the
word of ratios of the signs at two points.

At a step start $Q'$ with $x'=x(Q')>0$
choose $abs(alpha_l)=1$ making $alpha_l v_l$
positive there. Use
$
   V=sum_(l arrow.r m)
           log abs(frac(1,2) lr((1+frac(alpha_l v_l,alpha_m v_m)))) .
$
The sum is subharmonic with $V(Q')>=0$
by the geometric mean inequality around
the cycle. It is zero for an empty list.
The estimates there with $s_l<=T+1$ give
$
                V<=A_0=C_0 (K+T),
$
with $C_0$ sufficiently large. Where
$V>=-10 A_0$ the number of relative
switches since $Q'$ is at most $C B$.

On the region $0<x<2x'$ starting at
$Q'$ take the test
$
         w=frac(1,2x') lr((x+frac(x',2A_0)(V-A_0)))_+ .
$
This is continuous, interpreting the value
as zero at any logarithmic singularity.
It is subharmonic since $x$ is harmonic,
lies between zero and one, and is at least
$1/4$ at $Q'$. At a positive boundary point
$x>0$ and $V>=-3 A_0$.

#pagebreak()
= Counting the outcomes

At a positive boundary point we thus have
either a required exit or a doubled value
of $x$ for starting again. After at most
$h$ steps there must be an exit. The total
number of relative switches is at most
$C h B$ by addition. The number of final
words on $I$ costs at most twice the
binomial sum in (29), since one bit and the
switching edges suffice. Use all signs off
$I$. Divide the arguments of $G_l$ into
eight equal half-open sectors. Their joint
words cost $n^C$ by linear ray tests in
$(1,z,u)$ and a hyperplane arrangement in
fixed real dimension. Each outcome lies
in a closed angular window of radius
$pi/16$ per root, strictly within an open
packet. This proves the list bound.

For the probability use continuous boundary
data in $[0,1]$ equal to one on the closed
windows at $x>=0$ and zero off the open
packets. To enforce strict $x>0$ as well,
first note that on each positive step ending
in exit we can instead compare with data
bounded by one and rising linearly from zero
to one as $x$ goes from zero to $x_0$.
Indeed there $w<=x/(2x')$ with $x'>=x_0$.
Multiply the original data by this ramp.
Compare its harmonic extension backwards
at each step with the indicated test times
the bound for the remaining doublings.
This gives at least $4^(-h)$ at $Q$ by
the maximum principle. The intermediate
components need no regular boundaries.

#pagebreak()
= Scope on a Green domain

For instance take the curve and Green
sum $g$ of the #ee, with one mark per
real equilibrium, and sites in the unit
ball. Use regular levels $F<F'$ with
$
      F>=exp(c_0 n), quad
             frac(F'-F,1+F)>=exp(c_0 n)
$
for a fixed $c_0>0$. On the closure of a
component of $g>F$ the field is bounded by
$2 e^(-F)$, so $P<=F/3$ suffices for the
field assumption. Among launches at
$g>=F'$ in this domain with the hypotheses
of page twenty-five and uniform (30),
the $z$ positions are contained in balls
of total radii at most
$
                       exp(-exp(c_0 n/4)).
$
Indeed one of the packets in (29) has
exit probability at least $exp(-c_0 n/2)$
at each such launch for large $n$. Apply
Theorem 1 of the #ee with the packet
flux bound as on page three of the
#link("maxwell-active-witnesses.typ")[active contact estimate].
The packet may depend on the launch.

The general dense case still requires a
further argument. A polynomial second
threshold of order $W$ with all labels
present is too large for (30). We have
not ruled out small angular functions
throughout the disks of Theorem 2, or
bounded the ratio $X/x_0$ at arbitrary
launches. Thus the exit statement retains
hypotheses even when the field level is
arbitrarily small.
