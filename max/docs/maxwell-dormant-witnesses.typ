#set document(title: "A second contact on a very deep Coulomb cone")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let dc = link("maxwell-deep-cone.typ")[deep cone proof]
#let ac = link("maxwell-active-witnesses.typ")[active contact proof]
#let dd = link("maxwell-dormant-distances.typ")[inactive depth comparison]
#let pc = link("maxwell-packet-curves.typ")[one-variable packet theorem]
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let ii = math.upright("i")
#let wedge = $∧$
#let diam = math.op("diam")
#let dist = math.op("dist")
#let card = math.op("card")
#let grad = math.nabla
#let pr = math.op("Pr")
#let EE = math.bb("E")
#let ddC = $dif dif^c$
#let supp = math.op("supp")
#let rank = math.op("rank")

= A second distance on a deep cone

We prove an exclusion for two small Coulomb
distance squares, with arbitrary nonzero strengths
and inverse polynomial margins on the site columns.
When the first logarithmic depth is sufficiently
large, the second cannot cross a prescribed interval
of order $sqrt(n) log n$ while the field is small.
We bound even the measure of the possible radii,
allowing all square root signs.

With $D$ the negative logarithm of the modulus of
the second charge, normalized at a strongest charge,
our threshold for the first depth is
$
               (1+D) exp(C sqrt(n) log^8 n).
$
The other strength depths can be arbitrarily
large and can fill all intermediate scales.

The proof follows a potential and its derivatives
on a cone as charges are removed in order.
A sequence of planar Brownian trials limits the
choice of signs. As the set of labels changes,
we count disks visited while their labels are
still in use. A bound on first visits in a
prescribed order keeps the loss sublinear in
the logarithm of the sign count.

This is a paper argument. We do not obtain
the same threshold for the first distance in
the absence of a second contact.

#pagebreak()
= Sites and distance squares

Use $n>=4$ real sites in the unit ball of three
dimensions. Put $N=n+2$, $ell=log N$.
For fixed $A>=1$ assume each four distinct
columns among
$
                  (1,p_l,norm(p_l)^2), quad (0,0,1)
$
have least singular value at least $N^(-A)$.
Use nonzero complex strengths with
$max_l abs(q_l)=abs(q_1)=1$, and set
$
 D_l=-log abs(q_l), quad b_l=p_l-p_1, quad
                          k_l=norm(b_l)^2 .
$
For $z in CC^3$ use bilinear products and
Hermitian norms. Write
$
 u=z dot z, quad G_l=1-2 b_l dot z+k_l u, \
 C_l=(z-u b_l,z times b_l), quad d_l=-log abs(G_l)
$
with $d_l=+infinity$ at zero.
Take distinct $i,j$ other than $1$. Use any
list $S$ containing $1,i$ but excluding $j$.
For $l in S$ take $v_l^2=G_l!=0$, $v_1=1$.
On such a graph put
$
 H_S=sum_(l in S) q_l C_l/v_l^3, quad
                         F_S=H_S wedge C_j .
$
On $G_j=0$ we call this the cone graph.
A packet prescribes open half-planes through
zero for the $v_l$.

All bounds are for sufficiently large $n$ in
terms of the fixed parameters. Constants denoted
by $C$ may increase. Polynomial bounds mean
$n^C$ and may use the fixed parameters.

#pagebreak()
= Missing radii

Put $K=C_0 sqrt(N) ell$ with $C_0$ sufficiently
large after $A$. Fix $m>=1$.
Take
$
    E=exp(C sqrt(N) ell^8), quad P>=(1+D_i) E ,                  quad (1)
$
with the constant large enough after $A,m$.

*Theorem.* The set of real numbers $abs(v_i)$
at points of the graph with
$
  d_j>=P, quad norm(F_S)<=e^(-P), quad
                          2K<=d_i<=3K                       quad (2)
$
has length at most $exp(-n^m)$. The union can
be taken over all $S$ and all roots simultaneously.
There is no lower bound on $norm(H_S)$ or on a
contribution of the first charge $j$.

For example take $S$ to be all labels except $j$
and add the term of $j$ to obtain the actual
field $H$ of the #pa. Then $F_S=H wedge C_j$.
In the range $d_j>=P$, $norm(H)<=e^(-2P)$
there is a common missing radius for $v_i$ in
the stated strip. Indeed $norm(C_j)<=n^C$
in this range. Continuous paths there cannot
connect the two sides of that radius, including
on the polar curve used to count physical
equilibria.

In the #dd the depth threshold independent of
another marker uses an exponent of order
$N^(5/6) ell^C$. Here the second depth can grow
to the strip with no hypothesis on its charge
beyond (1). There is no upper bound on $D_i$.

#pagebreak()
= Idea of the comparison

On the exact cone at $d_i>K$ use two scalar
coordinates $f$ of $F_S$. Their logarithmic
norm has complex Hessian of rank at most one
where nonzero. Thus smoothing it at radius
$e^(-a)$ gives a Monge–Ampère measure
concentrated at small field. Lowering $a$
dominates the preceding measure when tested
against plurisubharmonic functions, with a
positive term left over. A long interval between
depths supplies this extra term at the beginning.

We need to pass to much smaller $a$ with little
growth from the square roots. During intervals
avoiding all strength depths a disk test on the
cone suffices. At a group of strength depths
we use a different comparison. We first cross
the group without changing the field. The
logarithmic cost is polynomial because we only
cross a short interval in $a$. At the new level,
change the field by deleting the group. The
smoothed complex Hessians admit a pointwise
comparison except on a negligible part of
the measure. One additional charge whose
denominator is small may be kept throughout.

We arrange the crossing by a smooth function
of positions, signs and a potential, imposing
much higher precision in the potential than
in the positions. Its derivatives still have
controlled integrals because the field is small
where the derivatives are charged. This lets
the disk test follow the same potential value
through many changes of the equations.

#pagebreak()
= How signs are charged

A motion on the cone projects to a complex parameter
$t$ on the conic at the second contact, up to a
change of clock. Between motions we will allow
small jumps in position. The near-stationary value
test in the #dc controls actual Brownian encounters
with the zeros of the other distance squares in
the $t$ plane. We include an argument for the
precision lost by the jumps.

The issue is that at a late time the test
constrains only labels still present. If many
removed labels could have become free before
their removal, forgetting the signs could cost
a factor of two at each removal. We use two
observations.

+ Order the marks by increasing strength depth.
  Until it is removed, a mark that is hit can
  have few earlier marks already hit. For
  Brownian motion, record probabilities in
  this order have a useful sum of squares bound.
+ Record a tree of visited squares. Most signs
  at a given endpoint are then prescribed by a
  few bits. On forgetting labels at fixed
  position, the number of choices lost in bits
  is bounded by a *rank difference*. The sum of
  these differences is controlled by the size
  of the final tree even when there are many
  stages.

A further issue is the scale $D_i$ in (1).
We use the harmonic weight $d_i-K$ as a
payoff in the disk test. Failures will be
charged where $d_i$ is polynomially bounded.
We will retain only a linear loss in $1+D_i$
even if this number is very large.

#pagebreak()
= Geometry used below

We recall two facts with the same normalization
from pages six through fifteen of the #dc.
For $abs(G_j)<=n^(-C)$ with a sufficiently large
exponent and $norm(F_S)<=3$ one has
$
 norm(z)+abs(u)+max_l abs(G_l)<=n^C, \
 card{l!=j:d_l>C ell}<=2, \
 abs(q_l/v_l^3)<=n^C quad (l in S).                           quad (3)
$
Two or three small columns have a left inverse
of polynomial cost. These assertions include all
choices of the list $S$. For the bound on $z$
one first divides the columns and the squares
by $max(1,norm(z),abs(u))$. At large positions
the anchor then joins the small list, forcing
a large field even modulo $C_j$, since the
other ordinary terms decay. At bounded positions
one uses the independent small columns again.

In particular all retained $d_l$ in (3) satisfy
$
                 -C ell<=d_l<=D_l+C ell .
$
The near-cone position bound in the application
after (2) also holds directly by (1) of the #ac.

We will work mostly on $G_j=0$ with
$y=d_i>K$. Then $j,i$ are both small, and only
one further $G_l$, $l!=i,j$, can be small at
a time. The label $1$ is always retained.
All statements about retained denominators
refer to points with the corresponding roots
nonzero, as specified in the graph definition.

#pagebreak()
= Coordinates at two contacts

Write $y_l=b_l/k_l$ for $l!=1$ and adjoin
$y_*=0$, $k_*=1$, $G_*=u$. For $l!=1,j$ put
$h_l=y_l-y_j$, $r_l=norm(h_l)^2$.
On $G_j=0$ use coordinates $xi=G_i,t$ as follows,
$
  Psi(s,w)=(s^2-w^2,ii(s^2+w^2),2s w), \
  D(t)=Psi(U(1,t)), quad B_l=2h_l dot D(t), \
  z=y_j+lambda D(t), quad lambda=frac(r_i-xi/k_i,B_i), \
  G_l=a_l+b'_l xi, quad a_l=k_l frac(r_l B_i-r_i B_l,B_i),
      quad b'_l=frac(k_l B_l,k_i B_i).                       quad (4)
$
Use $a_1=1$, $b'_1=0$. The unitary $U$ puts
a zero of $B_i$ at infinity. In (3) with $y>K$
we are separated by inverse powers from both
zeros and from the vertex, with polynomial
bounds on $t$, the formulas and their fixed
order derivatives. Conversely $t$ is a regular
function of the direction with polynomial
costs here.

The two zeros of each $a_l$, $l!=1,i,j$,
including $*$, are separated in the projective
metric by inverse powers from each other,
the other such zeros and both zeros of $B_i$.
These are the separation and coefficient
bounds on pages seven and eight of the #dc,
using the site columns after inversion first
at $p_1$ and then at $y_j$. All finite marks
have polynomial size.

#pagebreak()
= A single pair of field coordinates

Use the graph (4), with the extra root
$w_*^2=u$. This is smooth, including at $u=0$.
Indeed at a zero the $t$ derivative of $G_*$
is nonzero by (4), the simple zeros and
$abs(xi)<=e^(-K)$. Other retained roots are
nonvanishing. We use a polynomially bounded
open collar of the positions just described,
with the same inverse polynomial clearances
and room also for $y>K-1$. Take all collar
bounds with slack around (3).

Write $A',B'$ for the sums of
$q_l/v_l^3$, $q_l b_l/v_l^3$. Let
$R=I-2b_j b_j^top/k_j$. Then
$
              z-u b_j=R(z-y_j).
$
Expand $R(B'-A'b_j)$ in the three coefficient
vectors of $D(t)$ in order of increasing
degree, obtaining coordinates $c_0,c_1,c_2$.
The coefficient matrix and inverse have
bounded norms by the unitary substitution.
Put
$
   f=(c_1-t c_0,c_2-t^2 c_0), quad
   n^(-C) norm(F_S)<=norm(f)<=n^C norm(F_S).                quad (5)
$
To verify this, the kernel of
$(a,b) arrow.r (a z-u b,z times b)$ is spanned
by $(u,z)$, with a polynomial bound for the
inverse on the quotient. Indeed $norm(z)>=n^(-C)$,
so split $b$ along $z$ and its Hermitian
orthogonal complement, bounding the latter by
the cross product first.

#pagebreak()
= The potential and its derivative

Passing also modulo $(1,b_j)$ leaves $B'-A'b_j$
modulo $z-u b_j$. Applying $R$ and eliminating
the direction $D(t)$ now gives (5), since
$abs(lambda)$ has a polynomial inverse bound
and $norm(C_j)>=n^(-C)$. For the last inequality
use $z-u b_j$ directly. In particular the
subset with $y>=K$, $norm(f)<=e^(-K)$
has closure inside our positional collar
by (3), with all retained roots nonzero
for each fixed array.

The holomorphic function
$
             V=w_* sum_(l in S) q_l/v_l
$
on the surface satisfies
$
     abs(dif V)<=n^C norm(f)(norm(dif z)+abs(dif w_*)).
                                                                  quad (6)
$
For detail add a coefficient of $C_j$ pointwise
to minimize the norm of the field. Write
$A'',B'',C''$ for the resulting sums of the
coefficients times $1,b_l,k_l$. The coefficient
of $w_*$ in $V$ is
$A''-2 z dot B''+u C''$ since $G_j=0$.
Using also $dif G_j=0$ gives
$
 dif V=(A''-2 z dot B'') dif w_*+w_* B'' dot dif z .
$
This differentiates the original sum, so no
derivative of the added coefficient is needed.
By the kernel calculation $(A'',B'')$ is
within $n^C norm(f)$ of a multiple of $(u,z)$.
That multiple cancels by
$z dot dif z=w_* dif w_*$, even at the branch.

#pagebreak()
= Confinement with two very small squares

Here is the second fact from the #dc.
For a sufficiently high fixed power $T$ of $n$
and any $l in S$ except the anchor, in
$
       d_j>=4T, quad d_l>=T/2, quad
                              norm(F_S)<=e^(-2T)             quad (7)
$
the $z$ positions lie in at most $exp(C n)$
balls of radius $e^(-sqrt(T)/4)$.
The constants allow any larger fixed power.
This is the pointwise cover in the proof of
(9) there. Indeed, after correction to the
exact pair, its direction lies within
$e^(-sqrt(T))$ of a mark or of a zero in
the list on page fourteen. The list costs
$exp(C n)$ over all signs. The correction and
return to $z$ cost at most polynomial factors
on that scale by (4) for the pair $j,l$.

Choose $T$ with $sqrt(T)$ much larger than
$n^(m+2)+n^2$. All points of (2) with some
$d_l>=T$ for $l in S without {1,i}$ contribute
length at most $exp(-2n^m)$ in all. Indeed
$G_i$ is polynomially Lipschitz in (3),
the modulus of its square root is Hölder
of exponent $1/2$ in $G_i$, and lists and
labels cost only $exp(C n)$.

Fix $T'=10T$. We will also use (7) on the
exact cone with $l=i$ to control *pieces of
motions* on which $y>T'$, even when there
are other small denominators.


#pagebreak()
= Choosing the initial accuracy

Fix $M$ a large power of $n$ after $T'$,
large enough that
$
             M>=n^6 (T'+1)^3 .
$
Its exponent can be increased for fixed
polynomial estimates below, before the final
choice of $C$ in (1). In particular $P/N$
dominates $M$ times every fixed polynomial.

For a fixed list $S$ choose $p$ and $g$ with
$
  [p-g,p] subset [P/8,P/4], quad g=P/(32N) ,                 quad (8)
$
such that the closed interval avoids all $D_l$
in the list. This is possible by removing the
at most $n$ values. Keep
$I_0={l in S:D_l<p-g}$, which includes $1,i$.

At a remaining point in (2), project to
$G_j=0$ with displacement $n^C e^(-P)$.
Since $G_i$ is small, $Z=z-y_j$ has an entry
of modulus at least $n^(-C)$. One of the
linear factors $Z_h plus.minus ii Z_k$ on a
pair including that entry has that lower
bound as well. Hold it and the third entry
fixed and adjust the complementary factor
to make $Z dot Z=0$.

Use (4) at the new point and replace $xi$
by the *original* $G_i$, keeping $t$ fixed.
This still costs $n^C e^(-P)$ and preserves
the desired radius exactly. The bounds on
this chart only need the position and small
$G_i$ at this step.

#pagebreak()
= The collection of inputs

At the corrected point take roots via the
square roots of the ratios near one, using
$d_l<=T$ for all retained labels before
projection. This changes $F_S$ by
$e^(-P+C T)$ at most. The deleted terms cost
at most $e^(-p+C T)$ by (8). In order to have
slack, use as initial smoothing precision
$
             p_0=p-100M .
$
Thus on the cone with list $I_0$ we have
$
    2K<=y<=3K, quad max_(l in I_0)d_l<=2T, \
                              norm(f)<=e^(-p_0-50M).         quad (9)
$
Use (5). Either choice of $w_*$ is allowed.

We will need the following starting
neighborhood, in the same root determinations,
$
   1.9K<=y<=3.1K, quad max_(l in I_0)d_l<=3T, \
                               norm(f)<=e^(-p_0+M).          quad (10)
$
For signs and initial positions use small
charts about points of (9) in $t,xi$, of
radius $r_0=e^(-C_1 T)$ with $C_1$ sufficiently
large. All retained roots extend with relative
variation less than $e^(-T)$ on tenfold
enlargements by (4), and the depth bounds
of (10) hold there. We only impose the last
inequality of (10) when specified. One needs
at most $exp(n^C)$ charts including sign
choices, by a regular grid and the $2^n$
root count. The branch of $w_*$ may change
within the chart.

#pagebreak()
= Deleting one group at a time

From $I_0$ set aside $1,i$. Sort the remaining
labels by increasing $D_l$, including a dummy
zero at the beginning. Form groups across
successive gaps of at most $1000M$, starting
a new group after each larger gap. The phases
process these groups in *decreasing* order.
A label is called current from the start
through the phase of its own group. The dummy
is never a charge. In every phase keep

+ $1,i$,
+ all current labels,
+ at most one previously processed label.
  We may protect a label at the end of its
  own phase, keeping it in all later phases.
  This choice is made at most once.

A state therefore has a specified list $I$,
with $f,V$ formed for that list. For a phase
of top group $J$ among those still current,
let
$
    a=max_(l in J)D_l+200M, quad
                     b=min_(l in J)D_l-200M                  quad (11)
$
including the dummy if present. Use $b$ only
in a nonfinal phase. Then
$
     0<a-b<=2000N M, quad b>a_"next"+600M .
$
The first $a$ is below $p_0-g/2$.
In the last phase, that of the dummy,
$a<=2000N M$. In every phase $a>=200M$
and $D_l<=a-200M$ for all current labels.
There is no such restriction for $i$ or the
protected label.

#pagebreak()
= Where each comparison takes place

During a phase we work on the open portion
$
           y>K, quad norm(f)<e^(-a+5M)                       quad (12)
$
of the lifted cone graph of $I$ in the
positional collar. Its closure there is compact
for the given data by (3), (5). It has an
artificial wall at $y=K$. All comparisons will
stop or vanish at this wall. Choose a fixed
$C_2$ large enough that throughout the collar
$d_l+C_2 ell>=1$ for retained labels and that
$
                  y-K<=D_i+C_2 ell=:D_+
$
wherever $y>=K$ and $norm(f)<=e^(-K)$.

In (12) we will use a nonnegative bounded
plurisubharmonic function $h<=y-K$. One
function is used for each phase and each
choice of protected label and sign record.
It is constructed backwards by taking an
infimum of boundary means on analytic disks.
The initial function must be at least one
on (10) in a prescribed starting chart.

The two comparisons are as follows.

+ From the preceding accuracy, $p_0$ initially
  and the preceding $b$ later, down to $a$,
  we use positivity on (12).
+ Between $a$ and $b$ of the same phase we
  pay for second derivatives of a smooth
  payoff. After arriving at $b$ we can forget
  the labels in $J$ other than a newly protected
  label, using a sign count and a comparison
  of smooth densities.


#pagebreak()
= Smoothing two rows

Use $ddC$ with the normalization giving
$ddC log abs(t)$ unit mass at zero on a line.
For an accuracy $d>=200M$ set
$
     Y=(1,t,xi), quad L=log norm(f), quad Z=log norm(Y), \
     s_d=L+d-Z, quad
     P_d=log norm((f,e^(-d)Y)), quad
                           omega_d=ddC P_d .
$
The symbol $d$ in this formula is a real
parameter. With $epsilon=e^(-2M)$ put
$
  f_d=max^* (P_d,L+epsilon), quad
  T_d=ddC f_d, quad mu_d=T_d^2 ,                              quad (13)
$
where the smooth maximum is the ordinary
maximum convolved in the difference variable
with an even smooth probability supported in
$[-epsilon/10,epsilon/10]$, by rescaling a
fixed one. Thus it is convex increasing in
the arguments, commutes with joint translations
and agrees with their maximum outside a gap
of $epsilon/10$.

Since $P_d-L=1/2 log(1+e^(-2s_d))$, we have
$
   f_d=P_d quad (s_d<=M-2), quad
   f_d=L+epsilon quad (s_d>=M+2).
$
The first formula applies also at $f=0$.
These are smooth plurisubharmonic functions.
Where $f!=0$ the form $ddC L$ has rank at
most one since $f$ has two coordinates.
Consequently $mu_d$ is supported in
$s_d<=M+2$. For $c>=d$ the nonnegative
difference $f_d-f_c$ is at most $c-d$ and
has the same support restriction.

#pagebreak()
= A uniform tail estimate

On $s_d in [j',j'+1]$ with $0<=j'<=M+2$,
put
$
       Q=ddC L, quad R_0=ddC Z, quad
                    R_1=dif s_d dif^c s_d .
$
Then
$
  T_d<=C(Q+e^(-2j')(R_0+R_1)), \
        c'(Q+R_0+R_1)<=omega_(d-j') .                       quad (14)
$
Indeed $P_d=Z-d+1/2 log(1+e^(2s_d))$,
whose Hessian is
$
       w Q+(1-w)R_0+2w(1-w) R_1,
          quad w=(1+e^(-2s_d))^(-1).
$
On the transition interval the smooth
maximum adds at most
$C epsilon^(-1)(1-w)^2 R_1$, which has the
required bound. For the second inequality
use $0<=s_(d-j')<=1$.

Since $Q^2=0$, squaring (14) on this shell
gives $mu_d<=C e^(-2j') omega_(d-j')^2$.
Consequently, throughout the collar, on all
sheets together,
$
             integral_(s_d>=M/10) mu_d<=e^(-c'M).            quad (15)
$
Here $c'>0$ denotes a constant which can
decrease. To see the integral bound use the
following degree estimate on each of the
$O(M)$ shells, starting at $floor(M/10)$.

#pagebreak()
= Full degree and a one-row bound

The form $omega_c$ is the pullback of the
Fubini–Study form by $(f,e^(-c)Y)$ in
projective coordinates. Its square integrates
to at most $exp(C n)$ for every $c$, by
averaging pairs of hyperplane sections. The
formula follows by averaging the log modulus
of a linear form, then using the zero current
formula, twice. Generic intersections giving
mass are isolated by transversality. One can
also restrict to compact subsets first.
By (4), (5), adding a variable for $1/v_l$
at each retained root and one for $1/B_i$
gives equations of bounded degree in $O(n)$
variables, including the two hyperplane
conditions. Bézout gives the claimed bound.
This proves (15).

For a single hyperplane on the slice of a
fixed coordinate
$
          t, xi, z_h, G_l, v_l, w_*                          quad (16)
$
use instead the #pc. Here $z_h$ is any entry
of $z$, and the radical coordinates refer to
retained roots. Nonconstant slices at generic
values are over curves of bounded degree in
$t,xi$, with the one extra radical $w_*$
if needed. Indeed squaring a fixed root
condition gives such an equation, and
$w_*^2=u$ has bounded degree after clearing.
Normalize each projective curve component.
The genus and degrees of the base data are
bounded by absolute constants. Discard
components on which a required denominator
vanishes identically.

#pagebreak()
= Derivative costs per packet

On these curves the remaining radicals
satisfy a packet restriction. A hyperplane
condition is a sum of $O(n)$ terms with
bounded-degree meromorphic coefficients
using single radicals to inverse third
powers, plus a rational term. The total
pole and radical degrees after clearing even
powers are $O(n)$. Thus by (1) of the #pc
the number of isolated points per packet is
$n^C$. Normalization overcounts harmlessly.
Generic hyperplanes avoid identically zero
restrictions since $Y$ includes a constant.

Write $[w]=dif w dif^c w$ for real coordinates,
and use the sum for real and imaginary parts
for complex coordinates. By slicing and (14),
for every packet we have
$
  integral sum_W [W] T_d<=n^C (1+M)                           quad (17)
$
on the polynomial collar, using (16) and
also $W=log(d_l+C_2 ell)$ for retained $l$.
Indeed for $s_d<=0$ we use $omega_d$.
For $0<=s_d<=M+2$ we sum (14), and above
this range use $Q<=2omega_d$.
The areas of the coordinate ranges in (16)
are polynomial. For the extra real coordinates
slice by $G_l$ and integrate the weight
$
        frac(C,abs(G_l)^2 (d_l+C_2 ell)^2).
$
Its integral in that coordinate is bounded
by a constant in polar coordinates, with no
dependence on the largest depth. Constant
coordinates cost zero. This proves (17), also
on the branched cover at $u=0$.

#pagebreak()
= Mass at polynomial accuracy

In the last phase the integral of $mu_a$ on
$y>=K$ in any packet is at most $n^C$.
We give details, adapting (30) of the #dc.
On the support we have (3) by (13), (5).
Use $n^C$ coordinate balls in $t,xi$ of small
inverse polynomial radius centered there.
At each center put aside at most two retained
labels of small $abs(G_l)$ by (3). The other
radicals are analytic choices with relative
variation below $1/100$ on quadrupled balls.
Only polynomially many choices can meet
one packet, since the argument sectors of
width $pi/8$ refining its half-planes have
only polynomially many joint possibilities.
Indeed tests on $G_l$ for these sectors are
signs of bounded-degree real polynomials by
(4), after clearing denominators. Lift to
the space of monomials and count hyperplane
arrangement faces in fixed dimension.

On each such chart add coordinates
$
                 v_l, quad q_l/v_l^3
$
for the labels put aside, and always $w_*$.
They have polynomial bounds on the part
contributing mass, and form a graph of bounded
algebraic degree over the two coordinates.
Use two nested smooth cutoffs on the ball
and bounds on all these extra coordinates,
one on the part in question and the next
one on its support, all within the enlarged
chart. Take fixed enlargements and polynomial
derivative costs. Their supports are compact
there since each $q_l$ is nonzero.

#pagebreak()
= A positive comparison

On the cutoff supports $abs(f_a)<=n^C$,
using the protected coordinates for the poles
and $a<=2000 N M$ for the lower floor.
Integrate by parts twice against the cutoffs,
replacing one $T_a$ each time by a polynomial
times the ambient Euclidean form. The other
factor is positive and closed. The resulting
area is polynomial by Bézout on the coordinate
projections of this graph. This completes the
last phase mass estimate.

For $c>=a$ and $h$ as in (12) we have
$
 integral h mu_c+
 integral (f_a-f_c)(ddC h)(T_a+T_c)
                    <=integral h mu_a .                     quad (18)
$
All integrals here are on (12). The formula
with equality for a test vanishing near
$y=K$ follows from
$
      mu_a-mu_c=ddC ((f_a-f_c)(T_a+T_c)).
$
The difference has support away from the
other boundaries by (13), (3) and (5).
For general $h$ first take $(h-delta)_+$,
$delta>0$, which vanishes near the wall.
Use monotone convergence for the measure
terms and weak convergence of positive currents
on the interior for the middle term.

We will also use this equality for smooth
payoffs across the interval from $a$ to $b$
in a nonfinal phase. There one integrates on
$y>K$, $norm(f)<e^(-b+5M)$, with the *same*
ordered roots and the same function $f$ at
both accuracies.


#pagebreak()
= A record of squares

Fix one starting chart of page twelve with
center $t_0,xi_0$ and initial root choices
$v_l^0$. Mark the two zeros of each $a_l$
for the labels processed in groups, excluding
the dummy. Fix $r=n^(-C_3)$ sufficiently
small for the trials on page nine of the #dc,
so disks of radius $100r$ at the marks are
disjoint and avoid the roots for $*$ and
the denominator. Use a large disk of polynomial
radius containing the marks and the whole
$t$ range well inside it. Take a square covering
the disk, bisecting both axes down to side
between $r/10$ and $r/5$, with ties assigned
consistently. Keep squares containing assigned
marks. Their number is $O(n ell)$.

Let $cal(E)$ be a set of kept squares,
closed under taking parents, of size at most
$
                       H_0=ceil(sqrt(N) ell^7) .             quad (19)
$
We will call the recorded squares visited.
A frontier square is an unvisited kept square
whose parent is visited, including the root
if unvisited. Use one bit per frontier square.
There are at most $4H_0+1$ of these squares.

Each mark is either in such a frontier square
or in a visited bottom square, the latter
containing just one mark. A label with at
least one mark of the latter kind has a free
sign. We specify what the bits mean for the
other labels, always considering only those
currently processed or still to come.

#pagebreak()
= The test at an endpoint

For each current label $l$ without a free
sign require, for both marks $alpha$ of $l$
in their respective frontier squares $Q$,
$
    abs(t-t_Q), abs(t_0-t_Q)>=4 h_Q ,
$
where $t_Q,h_Q$ are center and side. Use the
identity
$
   frac(t-alpha,t_0-alpha)
   =frac(t-t_Q,t_0-t_Q)
       frac(1-(alpha-t_Q)/(t-t_Q),1-(alpha-t_Q)/(t_0-t_Q)).
$
Take the square root of the first ratio by
any fixed convention, with its sign the bit
for $Q$. In the second ratio take the two
roots near one. Multiply these contributions
for the two marks and include the factor
$sqrt(frac(B_i (t_0),B_i (t)))$, using one common
choice of sign. Finally include
$
  frac(sqrt(1+frac(b'_l xi,a_l)),sqrt(1+frac(b'_l (t_0) xi_0,a_l (t_0)))),
$
with roots near one, since every distance from
the relevant zeros is bounded below by an
inverse power and $y>K-1$.

Call an endpoint compatible if the requirements
hold and there are choices of these bits for
which the resulting products equal $v_l/v_l^0$
for every such current label. Free signs are
arbitrary. The sign of $v_i$, that of any
protected label and the choice of $w_*$
are always arbitrary. The test is on the
current list alone, with no conditions on
roots already removed.

#pagebreak()
= Packet count and rank

The compatible points of any one record are
covered by $n^C exp(C H_0)$ packets. Cover
the possible $t$ by a sufficiently fine inverse
polynomial grid. In a cell meeting the test,
all required square root factors can be chosen
with relative variation below $1/100$ by
increasing the grid exponent, using the same
branch for every use of one bit. This holds
also for the small $xi$ corrections. A change
of convention just changes bits. There are
$O(H_0+1)$ bits including free signs. For
each bit list we can thus put all required
roots into prescribed open half-planes. Use
a bounded number of half-planes per unrestricted
root.

At a fixed position on this cover of the base
the sign relation is affine over $bb(F)_2$.
Its matrix has one row for each current label
and columns for

+ the frontier squares, contributing parity
  of its two marks in the square,
+ the common denominator,
+ an individual bit for each free row.

Set the first two contributions to zero on
free rows. Let $R(I,cal(E))$ denote the
rank. Here $I$ includes the information of
which labels are current. A compatible lift
of a given reduced point, after a group
leaves the current list with the record fixed,
has at most
$
          2^(R(I,cal(E))-R(I',cal(E)))               quad (20)
$
choices. Indeed fix the remaining current
signs and use the kernel of the projection
of the sign space onto those rows. The roots
always kept are fixed in this projection of
graphs, including the auxiliary root.

#pagebreak()
= Accumulating the rank losses

Enlarging the record by one square, in
parent-first order, increases rank by at
most five and never decreases it. Each old
frontier contribution splits into child
contributions or is transferred to a free
bit. The restrictions of the old columns
to rows that become free are supplied by
those free bits. There are at most four new
frontier columns and at most one newly
free row. This proves both assertions.

Starting with the empty record, take only
enlargements and remove current rows in
the specified groups. Then the sum of rank
differences in (20) is at most $2+5H_0$.
This estimate is independent of the number
of phases. The choice of the one protected
label and the entire sequence of record
enlargements, even up to any intermediate
phase, cost at most
$
                         exp(C(H_0+1)ell)                    quad (21)
$
possibilities. Indeed specify the phase when
each visited square is first added, among
at most $n+1$ phases, and specify the label
if there is one. There are $O(n ell)$ possible
squares. We do not keep a list of the bits
from each phase.

The record entering a phase constrains
the later records by inclusion. Within the
phase, a terminal comparison can enlarge it
once, using the same enlargement for the
current endpoint test and the input record
of the next phase.

#pagebreak()
= Smooth payoffs across a group

We now define the disk tests by backward
induction. An incoming state specifies the
phase, its protected label if any, and its
record. In a nonfinal phase choose an output
by enlarging the record within (19) and
choosing any allowed protection at this
group. Call the new record $cal(E)'$,
the new label list $I'$, and the next test
$h'$. Denote the map forgetting removed
roots by $pi'$.

For a point $X$ of the present collar
$y>K-1$ define a raw payoff in $[0,D_+]$.

+ Use zero for $y<=K$, for incompatibility
  on the current list with $cal(E)'$, or
  if $d_l>M$ for any label being forgotten.
+ Otherwise use $h'(pi' X)$ if $pi' X$
  belongs to (12) of the next phase. Use
  $D_+$ in every other case.

Call this function $J_0$. In particular
it is zero at an incompatible point even
when the field is far outside (12).

Use real and imaginary parts as appropriate
in the following map to real Euclidean space,
$
  Xi=(t,xi,z,w_*,(v_l)_(l in I), \
        (log(d_l+C_2 ell))_(l in I), e^(b-10M)V).
                                                               quad (22)
$
Set $rho=exp(-ell^8)$. The last entry forces
a special accuracy for $V$. We will use
(6) to pay for it.

#pagebreak()
= Taking the lower envelope

At a real argument $w$ take the infimum of
$J_0 (X')$ over all collar points with
$norm(Xi(X')-w)<3rho$, using $D_+$ for
the empty set. This is upper semicontinuous
by the strict inequality. Convolve in $w$
with a nonnegative smooth probability in a
ball of radius $rho$, and evaluate at $Xi(X)$.
Multiply by a smooth cutoff from zero for
$y<=K+1/4$ to one for $y>=K+1$. Denote
the result by $chi$.

In particular $0<=chi<=J_0$ pointwise.
A point with $J_0=0$ makes $chi$ vanish
on a neighborhood, by using that point in
every nearby infimum. For $y>=K+1$ we have
$
  chi(X)>=inf_(norm(Xi(X')-Xi(X))<4rho) J_0 (X').             quad (23)
$
The derivatives of orders one and two of the
convolution before composition are bounded
by $n^C rho^(-2)D_+$, using a product of
smooth probabilities at scale $rho/sqrt(d')$
in dimension $d'=O(n)$ and differentiating
the kernel.

The terminal payoff for the disk test in (12)
is the minimum of $y-K$ and the maximum of
$chi$ over the outputs. At the final phase
use a simpler terminal payoff. It is $y-K$
if some record enlargement is compatible,
and zero otherwise. There is no deletion at
the end of the final phase.


#pagebreak()
= Disk tests

Both terminal payoffs are upper semicontinuous.
In the last one, compatibility is closed
relative to the chart, using the non-strict
clearances and taking all choices for each
square and for the denominator. Locally one
can use continuous branches in the endpoint
test whenever the clearances hold.

Starting from a terminal payoff $h_0$, iterate
$
    h_(s+1)(X)=inf_phi
      integral_0^(2pi) h_s (phi(e^(ii theta))) frac(dif theta,2pi).
$
Here $phi$ runs over analytic disks centered
at $X$ with closed disk in one local coordinate
neighborhood in (12), holomorphic past the
boundary. Use a countable atlas and include
constant disks. These functions decrease and
remain upper semicontinuous, by translation
of any one disk in its coordinates and the
upper bound $D_+$. The limit $h$ satisfies
the submean inequality on small disks by
bounded convergence. It is plurisubharmonic,
$0<=h<=y-K$.

Each finite iterate is the infimum of expected
terminal payoffs over adaptive chains of
the indicated length. To justify the choices,
in local coordinates it suffices to take
polynomials with rational complex nonconstant
coefficients and prescribed center. Uniform
approximation after Taylor expansion and
upper semicontinuity give the same infimum.
Use the first available choice within a given
positive error, measurably in the center, then
let the error go to zero. We can thus compare
expected payoffs by using actual motions along
finite chains, with uniform bounds independent
of their lengths.

#pagebreak()
= Derivatives across the short interval

For each smooth payoff we claim
$
  integral chi mu_a
    <=integral chi mu_b+D_+ exp(C(H_0 ell+ell^8)).            quad (24)
$
Use the identity after (18) between $a,b$.
On the support of $f_b-f_a$ we have
$norm(f)<=e^(-b+2M)$, and the difference
is at most $2000 N M$. There,
$
  plus.minus ddC chi<=n^C rho^(-2)D_+
                     lr((sum_W [W]+ bold(1)_(K<y<K+1)[y])) ,
$
where the sum is as in (17). Indeed the last
coordinate of (22) is holomorphic and its
squared derivative costs at most polynomial
multiples of those of $z,w_*$ by (6).
For $log(d_l+C_2 ell)$ the absolute complex
Hessian is exactly the square form of its
gradient because $d_l$ is harmonic along
analytic disks. For the cutoff in $y$ use the
same harmonicity, localizing the derivative
to the displayed strip. Mixed terms are
bounded by sums of squares.

The extra form from the strip obeys (17)
as well, slicing by $G_i$ and integrating
$C/abs(G_i)^2$ on an annulus of logarithmic
width one. Since $chi$ vanishes in a neighborhood
of every incompatible point, we need (17)
only on the compatible packets for this
one output. Their number on page twenty-three
and the bound on $rho^(-2)$ prove (24).

#pagebreak()
= Changing the equations at the lower accuracy

At a point contributing to $chi mu_b$ with
$s_b<=M/10$ we may pass to the new list $I'$.
Write $tilde(f)$ for its pair of coordinates
and $tilde(mu)_b$ for the measure with that
pair. The retained roots and $w_*$ are the
same. The dropped labels have $d_l<=M$ and
$D_l>=b+200M$, so by (4), (5),
$
  e^b norm(f-tilde(f))+
  e^b norm(partial_((t,xi))(f-tilde(f))) <= e^(-190M).       quad (25)
$
Indeed differentiating an inverse cube of
a root adds at most a polynomial times
$e^M$ to its multiplicative cost. This
estimate is in base coordinates, and can
also be pulled back at the branch.

Hence $pi' X$ lies in the next (12) by (11).
Both smooth measures are on their inner
formula in (13), and we have
$
         mu_b <= (1+e^(-M))(pi')^* tilde(mu)_b .             quad (26)
$
For detail use the homogeneous map
$U'=(Y,e^b f)$. Its norm is between one
and $e^(M/5)$. For any tangent vector the
Fubini–Study form, up to a constant, is
$
  frac(norm(P_(U'^perp) dif U')^2,norm(U')^2),
$
where the projection is Hermitian. The
projected derivative controls
$norm(dif U')/(1+norm(U'))$ because the
first coordinate is one with zero derivative.

#pagebreak()
= Comparing the densities and adding costs

Indeed the first entry of the projected
derivative bounds the coefficient subtracted
along $U'$. The change of the projector costs
$C e^(-190M)$, and the change of derivative
costs at most $e^(-190M) norm(dif U')$
by (25) and the inclusion of both base
coordinates in $Y$. Thus we have relative
error below $e^(-2M)$ for the forms, including
zero tangent values. Taking squares proves
(26), with no division by an extra radical
or any Jacobian at $w_*=0$.

By (15), (20), (26) and $chi<=J_0$, on the
present and next domains of integration,
$
 integral chi mu_b
 &<=D_+ e^(-c'M) \
 &quad +(1+e^(-M))2^(R(I,cal(E)')-R(I',cal(E)'))
                      integral h' tilde(mu)_b .             quad (27)
$
For the first term use all packets. For the
second use the projection formula under
forgetting nonzero roots. This map is locally
biholomorphic, retaining even the branched
coordinate, and (20) bounds the multiplicity
on the support in use.

In each phase (18) bounds the incoming mass
tested with $h$ by $integral h mu_a$. In a
nonfinal phase this last integral is at most
the sum of $integral chi mu_a$ over outputs,
by the constant disk. Apply (24), (27) to
each one. In the final phase use the packet
mass bound on pages nineteen and twenty,
summing over compatible enlargements.

#pagebreak()
= The resulting budget

For the initial state, with no protected label
and empty record, this gives
$
        integral h mu_a<= D_+ cal(W), quad
        cal(W)=exp(C sqrt(N) ell^8).                         quad (28)
$
Indeed expand the estimates in the preceding
paragraph, indexing terms by prefixes of
histories. Each error is at most the displayed
bound in (24) or (27) before multiplication
by earlier factors. The product of those
factors is at most $2^(3+5H_0)$ by the rank
calculation, since $(1+e^(-M))^N<=2$.
The number of prefixes has the bound (21)
after adjusting its constant. The final
packet costs obey the same total estimate.
All polynomial factors are included in
$cal(W)$.

This bound holds for any starting chart,
regardless of whether $h$ is large on it.
The remaining task for the test is
$
                      h>=1 " on " (10)                      quad (29)
$
in that chart with the prescribed starting
roots. We prove this next, keeping any
choice of the initial $w_*$. We will then
return to the middle term of (18), taking
$c=p_0$. The logarithmic interval reserved
in (8) will be used there.

Notice that (28) has only a linear factor
$D_+$. We must preserve a nontrivial lower
bound in (29) even if a possible payoff at
the end of the comparison is of the order
of this entire factor.


#pagebreak()
= Motions through successive phases

Start at a point of (10). The minimizing
choices in the disk tests can be read as
motions. In each disk run Brownian motion
from its center to its boundary and apply
the disk map throughout. At the end of the
chosen chain, with endpoint $X$, use the
following rules.

+ At $y<K+1$ allow immediate payment zero.
+ At a final phase use its terminal payoff.
+ Otherwise specify an allowed output from
  the past of the motion. The minimizing
  side may pay $y-K$ immediately, or use
  the infimum in (23). This allows a jump
  to $X'$ with
  $norm(Xi(X')-Xi(X))<4rho$ and payment
  as in $J_0$. When that rule prescribes
  $h'$ continue instead at $pi' X'$ with
  the next phase and state.

A declared failure may always be given
payment zero, ending the motion. We will
specify when this is done. With these rules,
to prove (29) it suffices to bound the
expected final payment below by more than
one for all minimizing choices, using a
particular output strategy. Indeed each
terminal payoff is at least the indicated
minimum by (23), and the disk infima can
be approached arbitrarily closely. We give
the measurability detail next.

Each motion has finitely many phases and
almost surely finitely many disk steps,
without a uniform step bound. We include in
the history the full paths and all choices
up to the present time.

#pagebreak()
= Choice and approximation

The set of pairs consisting of $Xi(X')$ and
$J_0 (X')$ has a countable dense subset, with
one fixed preimage for each member. The
strict inequality in (23) thus allows measurable
choices of $X'$ approaching that infimum.
The inequality also allows $X'=X$.
Compatibility and the domain rules are
Borel. Output choices below use only finitely
many comparisons and running visits of
continuous paths between jumps.

For an arbitrary error $delta>0$, choose at
each phase start a finite disk length whose
iterate is within $delta$ of $h$, using the
first such length. By page twenty-seven the
expected cost with the terminal payoff can
be approximated to another $delta$. At each
phase end choose an allowed payment or
continuation with cost at most that payoff
plus $delta$, using $h'$ for the continuation
cost. By conditional expectation the actual
payment thus has mean at most
$h_"initial"+3N delta$. This proves the
sufficiency assertion including histories
which stop early.

Use $Y_0=y-K$ for the nonnegative harmonic
height on each phase. It is bounded by $D_+$.
At a continued jump,
$
 abs(Delta y)<=C rho(y+C_2 ell)                              quad (30)
$
by (22). The same holds for each retained
depth with its own value. All retained root
coordinates, $z,t,xi,w_*$ change by at most
$4rho$ each. This includes the information
about the actual root signs when the radicals
are of ordinary size.

#pagebreak()
= The output strategy

The records count squares with at least one
mark of a label current at the time of a
visit. Record the square on coming within
$10 h_Q$ of its center, at any point along
the motion including starts and endpoints
of the phases, before the new jump. Keep
all records from the past. Parent closure
holds by geometry. At a phase end use the
resulting enlargement, or declare failure
if its size exceeds (19).

If removing a group, examine at $X$ all
labels to be removed with $d_l>=M/2$.
There is at most one by (3) since $i,j$
are already small. Protect that one if
present. If a previous distinct protection
was used, declare failure in this case.
If none needs protection, keep the old
choice, if any.

In every allowed jump after these choices
each forgotten label has $d_l<M$ at $X'$
by (22). When $y>=K+1$ we also have $y>K$
at $X'$ by (30) and monotonicity of its
relative lower bound. No jump is needed
at the final phase.

We verify the compatibility requirement
including the freedom to take a jump without
following an analytic path. Fix a current
label at the end of a phase, with neither
of its marks in visited bottom squares.
It has been current since the start. For
each of its marks in a frontier square,
the entire $t$ trajectory has stayed more
than $10 h_Q$ from that center, through
the chosen endpoint $X$.

#pagebreak()
= Continuing the square roots

Join the $t$ positions across jumps by straight
segments, also from the initial chart center
and to $X'$ for the endpoint being tested.
Include the latter segment even if the
transition to a next domain would fail.
The distances in question remain above
$4 h_Q$. The denominator $B_i$ stays away
from zero in inverse polynomial units by
(4). The small corrections involving $xi$
can be taken continuously near one using
linear interpolation of $xi$ across the same
segments, with $abs(xi)<=e^(-K+1)$.

Each relevant $G_l$ along this interpolation
has modulus at least an inverse power by
(4). Its square root on a jump segment has
variation at most $n^C rho$ by the inverse
power clearances. The actual root differs
across the jump by at most $4rho$, so it is
the continued choice. The initial root also
has this property relative to $v_l^0$ by
the chart choice. The endpoint formula now
follows by continuation of its factors. One
bit suffices for each frontier square and
one common bit for the denominator.
This proves compatibility at $X'$ and in the
final phase at $X$ itself. The remaining
labels are allowed free signs.

Thus, apart from the abort at height below
one, only two failures must be charged,
excess records and a second protection.
Every successful payment covers the current
height just before payment or a last
noncontinued jump, since a fallback uses
$D_+$. It suffices to charge failures in
expectation *with this height weight*.

#pagebreak()
= Two controls by harmonic functions

Within a phase the bounded coordinates
$z,w_*$ are martingales. The sum of their
expected quadratic variations, conditionally
from the phase start, is polynomial by the
martingale square identity. Use the bound on
the coordinates also at intermediate times
to pass from finite truncations. By (6),
(12) and the martingale maximal inequality,
except for probability at most $e^(-c'M)$
per phase, throughout that phase
$
                        abs(V-V_"start")<=e^(-a+9M).
$
At a continued jump (22) bounds the change
before dropping terms by $4rho e^(-b+10M)$.
Dropping them costs at most $e^(-b-190M)$,
since their depths at $X'$ are at most $M$
and their strength depths at least $b+200M$.
Thus, writing $V_0$ for the very first value,
outside total probability $N e^(-c'M)$,
$
                        abs(V-V_0)<=e^(-a+20M)               quad (31)
$
at every time in every phase by the decrease
of accuracies. This uses no comparison of the
two possible choices of an unlifted square root.

Secondly, concatenate the martingale pieces
of $t$, subtracting its jumps. They give
a free planar Brownian motion $W$ from the
initial $t$, up to a continuous change of
clock and stopping. Indeed the two real
martingales have equal quadratic variations
and zero mutual variation. We use the
standard Brownian time change, retaining
the filtration of past choices and extending
by independent motion after stopping.

#pagebreak()
= Trials for a decreasing list

The free path satisfies
$
                       abs(t-W)<=4N rho                      quad (32)
$
on the motion, with plateaus of the new clock
allowed. It stays before exit from the large
disk chosen on page twenty-one. We use only
the free motion up to this exit, except for
local attempts which can be completed by
independent continuation. The time change
can use the right inverse of quadratic
variation, so information during a plateau
is available before the subsequent Brownian
increments. The assumed bounds on coordinates
ensure finite total clock almost surely.

Fix any desired failure power $B_0$. We claim
that outside probability $n^(-B_0)$, at every
time the number of distinct *currently present*
group labels whose radius $r$ disks have
been reached by $W$ so far is at most
$
                      2k+1, quad k=ceil(C_4 ell) .           quad (33)
$
Here and for the visit count, currently
present means current in the group ordering,
excluding any old protected label. Reaching
either of the two marked disks counts.
Disregard the possible one label starting
within $2r$ of a mark and allow it the extra
one in (33).

The coefficient $C_4$ will be large enough
after $B_0$. The constants of the separation
bounds do not depend on $C_4$. We use (31),
the stationary value test, and one additional
sampling argument for the jumps.


#pagebreak()
= The stationary value input

Use circles of radius between $2r$ and $3r$
centered at any mark. For any list of at most
$k$ current labels, outside an arc fraction
$e^(-c'k)$ on each such circle, the following
test holds. Freeze $t$ at that point and
work with the field of a phase containing
the list. Choose all exterior signs and the
branch of $sqrt(u)$, leaving the listed
signs variable, and take $w=v_i$ as variable.
For a sign word $sigma$ let $V_sigma (w)$ be
the potential with $xi=w^2$. With an arbitrary
fixed target $v_0$, there are at most $C n$
words admitting
$
   0<abs(w)<=e^(-K/2), \
   abs(V_sigma (w)-v_0)+abs(V'_sigma (w))<=e^(-a+30M).
                                                               quad (34)
$
Each choice of signs means a holomorphic
root in the small $w$ disk for that $t$,
since all the $a_l$ other than the omitted
$i,j$ have polynomial inverse bounds on the
circle. This includes $*$.

Here we use (8), (18) on pages nine through
eleven and twenty through twenty-three of
the #dc. We check the uniformity of their
inputs. The estimates on the test circle
apply throughout the indicated fixed factor
of radii, with the same constants, since the
clearances, relative disk covers and arc
fractions use only these comparisons of
radii and the fixed polynomial separations.

#pagebreak()
= Strengths in the word count

In more detail, the circle estimates exclude
small neighborhoods of the zeros of the
slope differences $b'_l/a_l-b'_s/a_s$.
They give inverse polynomial gaps there and
a lower bound for each nonempty signed sum
of $q_l/sqrt(a_l)$ from the trial list, relative
to its largest coefficient, of
$exp(-C k^6 ell)$. They hold for every sublist
and all signs for that fixed list.

Formula (19) of the #dc bounds the derivative
zero count by $C n$ using the anchor term
and the slope gaps. The bound does not
require a lower bound on $q_i$ or on the
exterior coefficients. The splitting argument
there uses $K^2$ sufficiently large compared
with $n$, $K/(k+1)$ large compared with
$k^6 ell$, and accuracy at most
$e^(-2K)$ times the smallest coefficient
of a variable sign. Here each such strength
has modulus at least $e^(-a+200M)$ by (11).
Thus (34) uses ample margin. A protected
label of arbitrarily small strength enters
as an exterior sign. The two choices for the
auxiliary root are also exterior data.

At a point of (12) reached in that phase,
on this circle, (6) gives
$abs(V'_sigma (w))<=n^C e^(-a+5M)$ by (4),
since $z,w_*$ have polynomial derivatives
in $w$ there. Thus (31) supplies a witness
for (34) with $v_0=V_0$. This is a derivative
in the whole cone chart, regardless of the
direction of the disk motion.

#pagebreak()
= The first excess of live visits

Consider the first time that $2k$ distinct
current labels have been reached, omitting
the possible initial label. Since current
sets only decrease, any violation of (33)
has such a time. Specify the current list
$L_0$ then, among at most $N$ possibilities.
For the free path alone take the first $k$
new label entrances for $L_0$ and their trial
segments, each from radius $r$ to first exit
from radius $2r$ at the encountered mark.
They are disjoint in time by separation.
They are complete before the excess, with
room for the free path to move at least
$r$ from the last exit position.

For a fixed $L_0$ consider these trials to
the extent they exist up to the large disk
exit. Condition on the parts of the free
path outside them through the last exit,
including all entrance and exit positions
and omitting all durations of trials. The
parities of the trials about their own
centers are then independent, and both
probabilities of each bit are bounded below
by an absolute $c'>0$. Indeed this is the
strong Markov property with each kernel
conditioned on its exit position. Under
the square root about the center the two
lifts of an exit have Poisson densities
bounded above and below at relative starting
radius $1/sqrt(2)$. The identity of each
next new label is determined outside trials,
even though each label has two marks.

We condition here on free path data alone.
In particular we impose no survival or phase
condition in this calculation.

#pagebreak()
= Visits affected by very small disks

Call a label affected if either of its
radius $r_*=exp(-ell^6)$ disks has been hit by
the free path. We use this radius so that
$
            N rho << r_* , quad e^(-K)<<r_* .
$
Fix a small constant $eta>0$. For each possible
current set, among labels of that set through
its first $2k$ entrances of distinct labels
and up to the next new entrance, the probability
of at least $ceil(eta k)$ distinct affected
labels, omitting the initial one, is at most
$
                (C k ell/ell^6)^(ceil(eta k)).               quad (35)
$
Stop also at large disk exit. Indeed at the
first entrance of each new label the chance
of a small disk hit for that label before
exit is at most $C ell/ell^6$, by the harmonic
logarithm with outer radius a polynomial
enclosing the large disk. This covers later
returns. At the first affected hit, every
other label is at least $r$ away. Apply the
same union bound conditionally, for already
entered labels and at future first entrances,
and iterate. This proves (35), also for a
shorter history before those entrances.

Take a union over the possible current sets.
The bound is smaller than any inverse power.
At the last trial exit preceding the first
excess, consider any set of labels current
between then and the excess. Among them at
most $2k$ labels besides the initial one have
been reached at the last exit, and fewer
than $ceil(eta k)$ are affected there,
outside this exception.

#pagebreak()
= A sample after the trials

We need the exact argument $t$ at a point of
the motion, despite the accumulated error
in (32). Fix a large constant $B_1$ after
$B_0$ and set $Delta=r n^(-B_1)$. After the
$k$th trial at center $alpha$ consider the
successive first passages of the free path
through radii
$
       R_s=2r+s Delta quad (s=0,...,N+2)
$
there. Here $R_0$ is the last trial exit.
Except for conditional probability
$O(N Delta/r)$, the path until $R_(N+2)$
stays within $r/10$ of that exit. For example
in the larger disk use the Poisson integral
of $abs(W-W_0)^2$ on its boundary, with
$W_0$ the exit position at radius $2r$.
At the beginning this integral is
$R_(N+2)^2-(2r)^2$ and it dominates the
squared displacement. Use the nonnegative
martingale maximal bound.

On the event of excess with this exception
discarded, all passages occurred before the
excess. Since there are at most $N$ jumps,
at least one open passage interval has no
jump. On it $t$ is $W$ plus a constant shift
of size at most $4N rho$. The shifted path
crosses the deterministic circle
$
                    abs(t-alpha)=R_s+Delta/2
$
in that interval. Use its first such crossing.
It has the estimates required in (34) if the
sample avoids the exceptional arcs and (31)
holds.

#pagebreak()
= A Poisson bound with the past fixed

For each candidate interval condition on
the history through the first passage of
$R_s$, including any jumps on its starting
plateau. For a test requiring the absence
of jumps in its interior, keep the starting
shift fixed and continue the free path,
dropping all further constraints. The
crossing distribution of this shifted path
has density at most $C n^(B_1)$ relative to
uniform angle on the deterministic circle.
Indeed the starting clearance is at least
$Delta/3$. Thus the conditional probability
of a necessary set of angles is bounded by
this factor times its uniform measure. This
holds on histories reaching the passage
while still in motion. On other histories
the test can charge zero. No conditioning
on future jumps is needed.

We describe necessary sets that depend only
on the free exterior data through the last
trial exit and the trial parities, with the
specified input held fixed. Take a union
over the at most $N$ choices of current set
$L_1$ at the sample, containing $L_0$, and
the at most $N$ protection choices. The list
of trial labels is known from the exterior
data, so the exceptional arcs of (34) already
cost at most $e^(-c' k)$ in uniform measure
for that list.

For $L_1$ the labels reached up through
the last exit are also known from the
exterior data. Indeed the only mark reached
inside any trial disk is its own. Restrict
to lists with at most $2k$ such labels
apart from the initial one. We may choose
an exceptional subset of at most $eta k$
of them and allow their signs to be free.

#pagebreak()
= Prescribed signs at a candidate angle

To justify the remaining signs, remove from
the prescription the possible initial label
and the labels affected at the last trial
exit. For every other member of $L_1$, both
marked zeros are avoided up to that exit at
distance $r_*$. The denominator is avoided
in inverse polynomial units on a surviving
motion by (4), (32). The continuation of the
actual radical then agrees with that of
$sqrt(a_l (W))$ up to a factor near one.

Indeed along the trajectory use (4), (32).
The relative discrepancy of squared values
is at most
$
                    n^C (N rho+e^(-K)) / r_*^2=o(1).
$
On jumps the sign agrees since $v_l$ changes
by at most $4rho$ and has modulus at least
$n^(-C) r_*$. At the initial point the
prescription is given by its actual root.
From the last exit to the sample use the
neighborhood of radius $r/5$ of that exit,
which avoids every marked zero and denominator
zero by at least an inverse power. Continue
there to the proposed angle, using the near-one
correction for $xi$. Angles outside that
neighborhood are unnecessary.

Thus for fixed exterior data and angle the
remaining signs are fixed except for one
parity per unexcepted trial. Inside each
trial the other factors have no zeros or
poles. The sign at the trial label is its
own parity times a fixed choice. These
prescriptions need only be made for exterior
data consistent with the stated clearances.
We use the unconditional free parity bound
without requiring avoidance in the trials.

#pagebreak()
= Summing the trial bounds

Each possible exceptional subset has at most
$eta k$ free signs in addition to the bounded
number of initial, protected and auxiliary
choices. At a fixed angle off the exceptional
arcs, apply (34) to the unexcepted trial
labels. Its estimates hold for every sublist
of the chosen trials. For the resulting
necessary angle set, averaged over the
free parities at fixed exterior data, uniform
measure is bounded by
$
  e^(-c' k)+C n
     sum_(s<=eta k) binom(2k,s) 2^s
                     (1-c')^((1-eta)k) .                    quad (36)
$
This is for one choice of phase, protection
and sample circle. Indeed at most $C n$
successful words are possible at each good
angle for each exterior sign assignment.
Independence and the upper bound $1-c'$
apply to the specified parities. Integrate
over the angle. This order of integration
is legitimate because the Poisson estimate
was uniform in all the history through the
start of the chosen passage.

Take $eta$ sufficiently small for exponential
decay of the sum without its $C n$ factor.
Then choose $C_4$ large after $B_1,B_0$ so
(36) absorbs $C n^(B_1)$, all the polynomial
list and sampling choices and the desired
power. The other failures cost (35), the
exception to (31), and $O(N Delta/r)$ for
each possible $L_0$. This proves (33) by
taking $B_1$ sufficiently large after $B_0$.
All choices of trial constants are independent
of $D_i$ and the initial precision.


#pagebreak()
= Visited squares for one current list

At a fixed dyadic side $h$ use the disks
$abs(W-t_Q)<=30h$ in the free plane. We
first claim that, except with probability
smaller than a prescribed inverse power,
at every time at most $C ell^2$ of these
disks for squares occupied by the labels
*then current* have been hit so far. This
assertion holds simultaneously at all scales.

Fix such a list. Start an attempt at first
entry of a yet unvisited disk and run to
exit the disk of radius $100h$ at the same
center, allowing continuation of the free
motion. Mark all visits, even inside this
attempt, before choosing the next one.
Only a bounded number of squares of this
side can be newly visited per attempt. Use
a point assigned to the chosen square of
a label of the fixed list. The chance of
visiting its radius $r$ disk on an attempt
is at least $c'/ell$, by the logarithm in
concentric circles about that point, or
immediate success if already inside.
The assigned points are distinct.

By (33) the number of successes on completed
attempts up to the indicated time is $O(k)$,
since each label has two points. There is
at most one unfinished attempt. For the
first $m'$ attempts the probability of
completing them with at most $C k$ successes
is at most $exp(C k-c' m'/ell)$ by multiplying
conditional bounds for the exponential of
minus the success count. Take $m'=C' ell^2$
and sum over the lists and scales, first
taking the power in (33) large enough.
This proves the claim.

#pagebreak()
= A planar record estimate

Fix a scale and color the squares with a
bounded number of colors so the $30h$ disks
of each color have disjoint concentric
fourfold enlargements. Within one color
give the disks a fixed order. A record for a
free Brownian path is a disk reached before
any of its predecessors. Consider motion
from any point of our large disk, up to exit.
If $q$ disks are used, we have
$
               EE " number of records " <= C(1+sqrt(q ell)).
                                                               quad (37)
$
We include a proof since the quantitative
dependence will matter. Enlarge the outer
disk to polynomial radius so it contains
all enlarged disks, with margin at least
$100h$ around all possible starts. Remove
from the list the at most one disk whose
double contains the start $x$. This costs
at most one record and can only increase
the later record probabilities. Use the
enlarged outer disk also for stopping.

Insert the remaining closed disks in order.
Let $g_0,g_1,...$ denote Green functions with
pole at $x$ in the successive domains, zero
extended to inserted disks, with logarithmic
coefficient one. Normalize Dirichlet energy
by $1/(2pi)$. If $g_-,g_+$ denote consecutive
functions then
$
       integral abs(grad(g_--g_+))^2 frac(dif A,2pi)
                                     =(g_--g_+)(x).
$
Indeed the singularities cancel, and pairing
the difference with $g_-$ gives its value
at the pole. Pairing with $g_+$ gives zero
by harmonicity of the difference in the new
domain and zero boundary values of $g_+$.

#pagebreak()
= The cost of one insertion

In the preceding identity one can first
excise a circle of radius tending to zero at
$x$. The boundary error for the second pairing
is $O(r' abs(log r'))$ for radius $r'$ since
the difference has bounded derivative near
$x$ for these fixed data.

Take a cutoff equal to one on the inserted
disk, supported within its double, of bounded
Dirichlet energy. Its pairing with $g_-$
vanishes since it misses $x$ and all earlier
disks. The absolute value of its pairing with
$g_+$ is the harmonic measure at $x$ of the
new circle by Green's formula. Thus the
square of the probability of this record is
at most $C(g_--g_+)(x)$. The sum of these
drops is $O(ell)$ by monotonicity of Green
functions, since the last domain still
contains a disk about $x$ of radius $h$,
and the first lies in a disk of polynomial
radius there. Cauchy–Schwarz proves (37).

More generally count each disk hit with at
most $b'$ predecessors already hit at its
first visit, for an integer $b'>=1$. Thin
the ordered list independently at rate
$1/(1+b')$. Given the path, each counted
disk becomes a record in the thinned list
with probability at least $c'/(1+b')$.
Taking expectations in (37) therefore gives
$
 EE " number counted " <= C(1+b')(1+sqrt(q ell)).
                                                               quad (38)
$
In particular the estimate allows an order
entirely unrelated to planar distance.

#pagebreak()
= The total number of squares

Order each color at this scale by the
*smallest* strength depth of an assigned
label, ties broken arbitrarily. A disk hit
while occupied by some current label has
every predecessor still occupied by a current
label at that time, since whole groups are
removed from the high end. On the event
on page forty-six, each such hit therefore
counts in (38) with $b'=ceil(C ell^2)$.
Take the first visit to each disk, which
also has this property.

For clarity, a tail bound for (38) follows
by restarting. Stop when twice its uniform
expectation bound, rounded up, has been
counted. The chance to do so is at most
$1/2$. Conditional on this, all future first
visits which qualify also qualify on a fresh
path from this stop ignoring past hits, so
the same bound applies to another such
increment. Iterate by the strong Markov
property, restarting the free path before
the original large disk exit. The disjoint
disks in each color have no simultaneous
first visits.

There are at most $2n$ squares at one scale.
After $C ell$ increments, and a union over
scales and colors, we get a bound
$C sqrt(N) ell^(9/2)$ on the total number
of disks hit while occupied by current
labels, except for probability smaller
than any prescribed inverse power with
suitable constants. This is below $H_0$.
All these estimates are on the free path
or on the event from (33). They apply
through the end of a motion stopped by
the strategy.


#pagebreak()
= Charging visits at low height

We must still control the height when the
exceptional count is used. During a connected
piece in a phase on which $y>T'$, (7) for $i$
implies the variation in $t$ is smaller than
$rho$. Indeed $G_j=0$ and (5), (12) give the
field bound in (7), and the connected position
image in its union of balls has diameter at
most $exp(C n-sqrt(T)/4)$ up to a constant.
Use the regular direction function of (4).
This holds on the closure of each such piece.
Over several successive phases with $y>T'$
the variation is thus at most $5N rho$
including jumps.

The starting height has $y<T'$. Every
$10 h_Q$ visit counted in the actual record
can therefore be charged to the same square
at a time when it was still occupied by a
current label, $y<=T'$ and $abs(t-t_Q)<=20h_Q$.
For a high visit take the last preceding low
time, including a left endpoint just before a
jump if necessary. Labels current at the visit
were current then.

Watch for the first time when more than $H_0$
squares have had the latter low visits. This
is a stopping time, using closed disks and
the continuous pieces with both endpoints.
By (32) and the preceding page its probability
is at most $n^(-B_2)$ for any fixed $B_2$,
by choosing the trial constants accordingly.
At this stopping time $y<=T'$. Any actual
failure from the record count is preceded
by this stop or coincides with it.

#pagebreak()
= Charging a second protection

For each group label in $I_0$, follow
$d_l+C_2 ell$ up to removal or the end of the
motion. This is a positive bounded martingale
within phases, with any continued increases
at jumps bounded by the relative factor
$e^(4rho)$ from (22). Thus the chance that
any of these labels reaches $d_l>=M/2$ is
at most
$
                 C n (T+ell)/M .                            quad (39)
$
Indeed divide by the successive factors at
continued jumps and apply the nonnegative
supermartingale maximal bound, with (10)
at the start. We need hits on the motion,
including endpoints before a deletion,
without counting unused candidate jumps.

After the first such hit wait for $y<=T'$,
using the time of that hit if already low.
There cannot be a hit for another label
until this return. Otherwise both hits are
at $y>T'$, and $t$ stays within $5N rho$
of its earlier position. At either hit, for
its own label (4) gives
$
                  abs(a_l)<=e^(-M/2)+n^C e^(-T') .
$
Thus $t$ is within $rho$ of one of its
marks by the inverse polynomial factor bounds.
Marks of distinct labels are separated by
much more than $(5N+2)rho$. This also rules
out a switch directly across a jump with
both heights high.

Consequently a failure when a second
protection is required is preceded by or
coincides with this low return, a stopping
time of probability at most (39).

#pagebreak()
= Estimating the mean payment

Let $y_e$ denote $y$ at the terminal point
before payment, failure or a last noncontinued
jump. For any stopping time on the motion we
have conditionally, at its value $y_s$,
$
  e^(-4N rho)(y_s+C_2 ell)
       <=EE_s (y_e+C_2 ell)<=e^(4N rho)(y_s+C_2 ell).
$
Use harmonicity and the relative bounds at
continued jumps, or multiply by the inverse
cumulative upper and lower factors. These
stopped comparisons are valid since the
height is bounded for fixed data. This also
handles adaptive chain lengths and stopping
inside a disk step.

In particular $EE(y_e-K)>=0.9K-o(1)$ by
(10). The expected loss of $y_e-K$ at
the two failures together is at most
$
 C(T'+ell) lr((n^(-B_2)+C n(T+ell)/M))=o(1)
$
by the two low stopping times and the
conditional upper estimate. Here take $B_2$
large after $T'$ and recall the choice of
$M$. The abort at $y_e<K+1$ loses at most
one in expectation. All other payments
cover $y_e-K$ as proved on page thirty-five.

The expected terminal payment is therefore
at least $0.9K-1-o(1)$. The approximation
on page thirty-three proves (29). In
particular the proof did not multiply a
fixed inverse power failure probability by
the possibly very large $D_+$. This feature
allows the linear strength cost in (28)
to be used at the initial precision.

#pagebreak()
= Slicing the initial comparison

Fix the starting chart again. In its closed
inner ball take the compact subset satisfying
(9) for its chosen retained roots. Let $s$
denote the length of its projection on
$abs(xi)$, and suppose $s>0$. Use a probability
measure on its complex $xi$ projection whose
radial projection is normalized length on
that compact set of radii. Such a measure
exists by compactness, taking weak limits
of finite approximations with one lift per
sampled radius.

Convolve in the plane with a sufficiently
small smooth probability supported in a disk
about zero. Denote the new measure by $nu$.
Each $xi$ in its support has a point with
that coordinate in the doubled chart where
$
                         norm(f)<=e^(-p_0-40M)               quad (40)
$
by continuity and compactness. We may take
the convolution radius as small as needed
depending on all data. On the full collar
$abs(xi)<1$ put
$
      U_0 (xi)=integral log(abs(xi-zeta)/10) dif nu(zeta).
$
This is smooth subharmonic and
$
          -B<= U_0<=0, quad B=C(1+log(2/s)).
$
Before convolution use the reverse triangle
inequality, integrating the negative logarithm
of distance from one radius against normalized
length on a set of length $s$. At scale
$e^(-b')$ the mass is at most
$min(1,2e^(-b')/s)$. The bound holds on the
slightly enlarged unit disk as well, giving
the estimate after convolution.

#pagebreak()
= A positive term measuring the slices

Use
$
    h_* = frac(h^2,h+1-U_0), quad beta=ddC U_0 .
$
We have $0<=h_*<=h$ on (12), and
$
  ddC h_* >= frac(h^2,(h+1-U_0)^2) beta .
$
Indeed the convex perspective $x^2/w$ at
$x=h$, $w=h+1-U_0$ has nonnegative second
variation. The derivative in $h$ at fixed
$U_0$ is nonnegative. For the nonsmooth
$h$ first regularize locally by ordinary
radial convolutions of plurisubharmonic
functions, pass to distributions and use
bounded convergence for the coefficient
of the smooth form $beta$.

Take $a$ of the first phase and $c=p_0$
in (18) for $h_*$. By (28), (29),
$
    integral_(cal(U)) (f_a-f_(p_0)) beta T_(p_0)
                       <= C(1+B)^2 D_+ cal(W),               quad (41)
$
where $cal(U)$ is the portion satisfying
(10) in the tenfold chart with the prescribed
initial roots, allowing both lifts of $w_*$.
Here $beta$ is pulled back from the plane.
In (41) we mean only the part in (12), which
includes the indicated region by (8), (11).

We will show that the left side is at least
$n^(-C) g$. This uses a local one-variable
estimate for the other coordinate at fixed
$xi$, and the natural area form at the
smoothing precision.

#pagebreak()
= A circle on each slice

Fix $xi$ from the support of $nu$ and a point
as in (40), with parameter $t_1$. There is a
circle centered at $t_1$ of radius between
$r_0$ and $2r_0$ on which
$
                           norm(f)>=e^(-n^C).                quad (42)
$
The exponent can depend on $T$ and the chart
radius. It is independent of the accuracies
and the strengths.

Use the determinant on page twelve of the
#dc with the present value of $xi$ in (4),
$
   R_i=det lr((sum_(l in I_0 without {i})
          frac(q_l (z-u b_l),v_l^3),z-u b_j,z-u b_i)).
$
It is bounded in modulus by $n^C norm(f)$ in
the enlarged chart, by (5) and exterior
multiplication with $C_i$. On the fixed slice
it is a sum of bounded-degree rational terms
with inverse third powers of radicals. Their
squared arguments are the functions
$a_l+b'_l xi$ of $t$. The small perturbation
$abs(xi)<=e^(-1.9K)$ preserves the separation
and factor bounds of the marked zeros on the
sphere. Indeed after clearing $B_i$ these are
binary quadratics with polynomial coefficients,
simple separated roots of inverse polynomial
derivative size at $xi=0$, and coefficient
changes of size $n^C abs(xi)$. The possible
poles at $B_i=0$ stay fixed.

#pagebreak()
= A lower bound independent of sign

Near a zero of $B_i$ the anchor dominates
on all sheets at a sufficiently small inverse
polynomial distance, as on page thirteen of
the #dc. For detail in a unit representative
of the direction write again
$z=y_j+lambda D$,
$lambda=(r_i-xi/k_i)/B_i$. At the zero,
$abs(y_j dot D)$ and $abs(det(D,b_j,b_i))$
are at least inverse powers, by the real
frame computation there. These bounds persist
nearby. Thus the anchor determinant of
modulus $abs(u^2 det(z,b_j,b_i))$ has size
at least $n^(-C)abs(lambda)^3$, while the
other terms together are bounded by
$n^C abs(lambda)^(3/2)$ by the separations
and (4). This proves the dominance.

Join such a test disk to the disk about
$t_1$ by a chain on the sphere staying off
the $O(n)$ poles and radical zeros. Only
polynomially many disks are needed, since
the endpoint clearances and sizes are at
least $exp(-C T)$ by (10) and the chosen
chart radius. Use the reciprocal distance
construction on page eleven of the #dc
with $b=C T$. Take disks at small fixed
fractions of local clearance, with fixed
overlap in their inner parts. Each radical
has a single half-plane there by its bounded
factor degree, allowing either continuation.
The chart at $t_1$ itself has room for disks
of radius $6r_0$ with these properties.

#pagebreak()
= Valence and the surrounding circle

The #pc gives valence at most $n^C$ on each
such disk after subtracting any constant.
There are no constant branches because
dominance persists towards the zero of
$B_i$ with unbounded growth. The supremum
on a half disk is bounded by $e^(C v)$
times that on its inner eighth for valence
$v$, by Jensen applied to shifts of modulus
the inner supremum and averaging their
arguments as on page ten of the #dc.
Follow the actual germ at $t_1$ back to
the dominance disk and apply this estimate
along the chain. We obtain a supremum at
least $e^(-n^C)$ in the inner eighth of
the disk of radius $6r_0$.

On this disk the modulus of $R_i$ is at
most $e^(C T)$ by the chart clearances.
Normalize by this upper bound, divide out
the Blaschke factors for its at most $n^C$
zeros in relative radius $3/4$, and apply
Harnack to the negative log modulus of the
quotient in that radius. On the half disk
the quotient thus has modulus at least
$e^(-n^C)$. A choice of radius in
$[r_0,2r_0]$ avoids all those zeros by
$r_0 n^(-C)$, using a sufficiently large
exponent. The factors on that circle cost
a total $O(n^C ell)$ in negative logarithm.
Increasing the fixed exponent proves (42).

The scale $p_0$ dominates all these polynomial
losses for large $n$. In particular (42) is
much larger than the floor at $p_0$.

#pagebreak()
= The area at the fine precision

In the disk bounded by (42) the component
through $t_1$ of
$
                        norm(e^(p_0) f)<1
$
maps properly into the unit ball by
$e^(p_0) f$, with nonconstant image. Its
Euclidean area with multiplicity is bounded
below by an absolute constant. Indeed the
image passes through the half ball by (40),
and the monotonicity formula for a complex
curve gives this estimate in a ball of radius
$1/4$ about that image point. Equivalently
one can integrate the positive complex
Hessian of log distance to the image point
up to that radius, using the positive
multiplicity at $t_1$.

On this component $T_(p_0)=omega_(p_0)$ and
its restriction to the slice dominates
$n^(-C)$ times that area form. Use the
coordinates $(Y,e^(p_0) f)$ of page
twenty-nine with polynomial norm bound
and first entry one. Also
$
                    f_a-f_(p_0)>=g/3
$
by (8), (11) and (13). The component belongs
to $cal(U)$. The twofold cover with $w_*$
does not decrease the integral, since the
forms used on the slice are pulled back
and the isolated branch points cost no area.

Finally $beta$ in (41) uses the probability
measure $nu$ in $xi$. Integrating by slices
gives the claimed lower bound $n^(-C)g$.
This argument does not require selecting
$t_1$ or the surrounding circles measurably,
since it bounds the full slice integral
pointwise.

#pagebreak()
= Length and parameter order

From (41), (8) and the lower bound just
proved we get
$
   1+log(2/s)>= n^(-C) sqrt(P/(D_+ cal(W))) .                quad (43)
$
For zero length no estimate was needed.
In the range (9) converting projected length
in $abs(xi)$ to length in $abs(v_i)$ costs
at most $e^(2K)$. There are $exp(n^C)$ charts
and root choices including all original
lists. All these logarithmic costs and
$n^m$ are dominated by the right side of (43)
with (1), (28) and a sufficiently large
constant in (1). Thus these lengths sum to
at most $exp(-2n^m)$. Include page ten to
prove the theorem.

For clarity the constants may be chosen
as follows. Use the site geometry for the
fixed coordinate bounds and trial disks.
Take $T$ after $m$ and those bounds, then
$T'$ and $M$. The required powers for the
record failures follow from $T'$. Choose the
sampling exponent and trial length after
these powers. Any resulting polynomial
slope costs in the stationary estimate are
absorbed as $n$ increases, since
$K/(ell^7 (1+ell))$ tends to infinity and
$K^2/n$ tends to infinity. The chart radius,
slice costs, exponents in the mass bounds
and the constant in (28) are all fixed
before (1) is finalized. No loss in the
argument requires raising $1+D_i$ to a
larger power.
