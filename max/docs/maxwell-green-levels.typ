#set document(title: "Transporting many square root signs by Green levels")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let gc = link("maxwell-green-corridor.typ")[Green corridor]
#let grad = math.nabla

= Transport by Green levels

Let $Omega$ be the interior of a connected compact
bordered Riemann surface with analytic boundary.
Let $G_1,...,G_n$ be nonzero holomorphic functions
on a neighborhood of the closed surface. Suppose
they have no zeros there. Use the cover
$
                v_j^2=G_j quad (1<=j<=n).
$
Take all choices, allowing disconnected covers.
The signs over one point need not have a global
labeling. We want a function on this cover with
the following properties.

+ It is between zero and one, subharmonic in
  the interior and zero over an undesired part
  of the boundary.
+ Given one choice of signs at a point, its value
  there can be appreciable if the desired part
  has appreciable harmonic measure downstairs.
+ At every point of the base, only a small number
  of sign choices can have positive value.

For Coulomb fields the $G_j$ are squared distance
ratios. We give a construction independent of the
number of Green critical points, genus and local
inverse radii. The main inputs are an area bound
and a bound on the possible lists of *directions*
of the $G_j$ at a single point. A single function
will work at all starts of the specified type.

This is a paper argument. It replaces the part
of the #gc using a narrow strip avoiding critical
points. The issue of using an auxiliary curve to
control actual solutions still needs a separate
argument.

#pagebreak()
= Hypotheses

Use $n>=2$, $B>=L>=log(n+2)$. Suppose on
$overline(Omega)$ that
$
   abs(G_j)<=e^L, quad
         sharp {j:abs(G_j)<e^(-L)}<=3, \
         sum_j integral_Omega norm(grad G_j)^2 <= e^B.       quad (1)
$
Use ordinary unnormalized conformally invariant
Dirichlet integrals. It suffices to control the
areas with multiplicities, since the integral
for a holomorphic map is twice that area.

Divide the circle into 32 equal half-open sectors
starting at angle zero. Record the sector of each
$G_j$. Assume that the possible words of $n$
sectors lie in a fixed list of size at most
$(n+2)^a$, $a>=1$ fixed.

For instance this holds when every $G_j$ is a
fixed complex affine form of the same point
$Y in CC^5$, even with unrestricted $Y$ and no
bounds on the coefficients. The signs, including
zeros, of $O(n)$ real affine forms determine the
word by testing rays. They give only polynomially
many cells in ten real dimensions. Indeed to count
open cells in a flat one can insert hyperplanes
one by one, bounding each increase by the count
on the new hyperplane. A flat itself uses at most
ten independent equations from the list.

A *packet* is a list of unit numbers $alpha_j$.
At a start we require angular distance at most
$pi/4$ from $alpha_j$ for $v_j$, whenever
$abs(G_j)>=e^(-L)$. There is no requirement at
the other labels. Angular distances are the shorter
distances modulo $2pi$.

#pagebreak()
= Statement

Specify a packet and a continuous function
$0<=f<=1$ on the base boundary. Write $omega_P$
for harmonic measure from $P in Omega$.
Let $0<p<=1$ and choose an integer $b>=2$. Set
$
   E=(1+b B+frac(1+n L^2/b,p)) log(n+2).                         quad (2)
$
Constants below may depend on $a$ only.

*Theorem.* There is a continuous function $h$
on the closed cover, subharmonic inside, with
$0<=h<=1$, boundary values at most $f$ pulled
back from the base, and
$
    h(P,v)>=p exp(-C b B)
         quad "if" quad integral f dif omega_P >=p            quad (3)
$
at every start matching the packet. Its support
lies in a union of at most $exp(C E)$ output
packets, with angular distance at most $pi/8$
at the labels of modulus $abs(G_j)>=e^(-L)$.
Also $h$ is *unchanged* by flipping any signs
with $abs(G_j)<=e^(-L)/4$. In particular
$
                   sum_v h(P,v)<=exp(C E).                   quad (4)
$
Indeed each packet leaves at most three signs
free. The output list depends only on the input
packet, the sector list and the numerical bounds,
even when the surface and $f$ vary.

Alternatively one can keep (3) and (4) alone
with $h$ harmonic. Take the harmonic extension
of the same boundary data. This increases $h$,
and the sum over all sheets is harmonic on the
base, hence bounded by its boundary maximum.

For fixed $p$ one can take
$b=max(2,ceil(L sqrt(n/B)))$. The cost in (2)
is then $O((B+L sqrt(n B))log(n+2))$. It is
sublinear, for example, at $L=O(log n)$ and
$B=O(n^(2/3) log n)$.

#pagebreak()
= Idea of the proof

Use the positive Green function $g$ with pole
at $P$, normalized by a singularity $-log abs(z)$
in a centered local coordinate $z$. On each
regular level $g=s$ use probability measure
$
                   dif nu_s=frac(norm(grad g),2pi) dif l
$
with arc length $dif l$. The product is invariant
under changes of conformal metric. It is harmonic
measure from $P$ on the part above $s$. At zero
use $nu_0=omega_P$. See pages seven and eight of
the #gc for these facts by Green's formula.

We take jumps by harmonic measure between levels.
In the band $s-d<g<s+d$, starting at height $s$,
either exit side has probability one half.
Pay a factor two to choose the *lower* one.
The new base law, starting at $nu_s$, is precisely
$nu_(s-d)$. The choice of lift at the start of
this step is immaterial to this identity.

By taking $d=s/b$ we can descend in $O(b B)$
steps to where the area bound allows one final
jump to the boundary. Compared with ordinary
harmonic measure from the pole the total energy
used in the steps gains a factor of order $1/b$.
This keeps the number of unexpected signs small.

The sector words at all the visited levels
suffice to predict the signs between jumps, up to
these errors. To build a subharmonic function
we work backwards, subtracting the cost of changes
from one level to the next. This lets us forget
a sign completely where its squared distance is
very small.


#pagebreak()
= A band identity

Let $s>=d>0$ with $s-d,s,s+d$ regular, allowing
$s-d=0$. Write $D$ for this open band. Put
$
                 k=min(g-s+d,s+d-g) quad "in" D .
$
For any smooth real $u$ on its closure, Green's
formula on the two half bands gives
$
   frac(nu_(s-d)(u)+nu_(s+d)(u),2)-nu_s (u)
                        =frac(1,4pi) integral_D k Delta u.    quad (5)
$
Here $nu_s (u)$ denotes integration over the
whole level and $Delta$ includes the area element.
Indeed $k$ is zero on the two outer levels.
The jump in its normal derivative at $s$ gives
twice the flux there with the opposite sign to
the outer terms. Critical points in the interiors
do not give any terms. The identity holds component
by component with the measures restricted, before
adding them.

For harmonic $u$ the right side vanishes. The
Dirichlet problem then gives the exit law in
the preceding description, first for continuous
boundary data and then as an identity of measures.
The function $(s+d-g)/(2d)$ gives probability
one half for the lower side from *each* starting
point on the middle level. On the cover, functions
of the base lift to harmonic functions when
harmonic. Thus exit from the full lifted band
projects to exactly the same law.

If $F>=0$ is smooth and $P_D$ solves
$
            -Delta P_D=F quad "in" D, quad P_D=0
                                  quad "on" partial D ,
$
then $P_D>=0$ and
$
                      nu_s (P_D)=frac(1,4pi) integral_D k F. quad (6)
$
One can equivalently define $P_D$ by integration
of the Dirichlet Green function against $F/(2pi)$.

#pagebreak()
= A cost for changing a sign

We measure change of the direction of $v_j$
only away from the small values in (1). Fix
a smooth map $phi:CC->CC$ with $abs(phi)<=1$,
zero on $abs(z)<=1/2$ and equal to $z/abs(z)$
on $abs(z)>=1$. Put
$
                Z_j=phi(e^(L/2) v_j) .
$
For arbitrary $abs(c_j)<=1$ the function
$
                      K=sum_j abs(Z_j-c_j)^2
$
on the cover satisfies
$
 abs(Delta K)<=F, quad
 F=C sum_j frac(chi(e^L abs(G_j)) norm(grad G_j)^2,(abs(G_j)+e^(-L))^2) .        quad (7)
$
Here $F$ is pulled back from the base, $C$ is
absolute and $0<=chi<=1$ is smooth, zero up
to $1/5$ and one from $1/4$ on. To see this, the first and
second real derivatives in $v$ of the squared
difference are bounded by $C/abs(v)$ and
$C/abs(v)^2$ and vanish below the cutoff.
Use holomorphy and $2v dif v=dif G$ above
that cutoff. In particular
$
                      integral_Omega F<=C exp(B+2L).         quad (8)
$

The important estimate at a pole $P$ is
$
                  integral_Omega g F<=C n L^2.              quad (9)
$
It needs no lower bound for the $G_j$ at the
pole. Put $x=log abs(G_j)<=L$. Apply Green's
formula with pole $P$ to the subharmonic function
$(x+L+3)_+^2$. Its boundary values are at most
$(2L+3)^2$ and its Laplacian dominates twice
$norm(grad x)^2$ on $x>=-L-2$. This is enough
by the cutoff in (7).

#pagebreak()
= A superharmonic penalty

In detail $x>=-L-2$ on the support of the
corresponding term of $F$. We have
$norm(grad G_j)^2=2 abs(G_j)^2 norm(grad x)^2$
by the Cauchy–Riemann equations. The positive
part squared in the Green calculation can be
smoothed in a small interval about zero by
convolution, keeping second derivative two on
the required range. This proves (9).

On the lifted band, given a starting point $X$
over $g=s$, put
$
            K_X (Y)=sum_j abs(Z_j (Y)-Z_j (X))^2.
$
Both $X$ and $Y$ denote points of the cover here.
The key comparison for (6) and (7) is that
$
               K_X + P_D quad "is superharmonic".            quad (10)
$
Here and below we pull functions of the base
back to the cover. At $X$ the penalty is exactly
$P_D (X)$, irrespective of the starting signs.
But at any other point it charges *at least*
the squared change in the list $Z$.

This is useful even when the starting and ending
points have no distinguished connecting path.
Indeed the penalty is defined on the whole band.
It detects a change of sign at a large label
and makes no distinction between the two signs
on $abs(G_j)<=e^(-L)/4$. The latter property
will be preserved through the entire construction.
We do not require the initial cover to be trivial
on any band.

#pagebreak()
= The levels

Choose a regular $S$ between $5L+10$ and
$5L+11$. Put $s_i=S(1-1/b)^i$ for $i>=0$,
stopping at the first $m$ for which
$
                         s_m<=exp(-5B-10).
$
Use centered bands at $s_i$ of half-width
$d_i=s_i/b$ for $0<=i<m$. Use one last band
at $s_m$ of half-width $d_m=s_m$.
There are $m+1<=C b B$ jumps. Require all
levels used to be regular. We can choose $S$
this way since only finitely many multiples
of $S$ can occur and the critical points are
isolated away from the boundary and pole.
There are none close to either by the boundary
point lemma and the form of the pole.

For $D_i$ the corresponding open bands, (6)
gives
$
                 sum_(i=0)^m nu_(s_i)(P_(D_i))
                          <=C(1+n L^2/b).                    quad (11)
$
Indeed on the first bands $k<=d_i<=2g/b$,
and their overlap is bounded by an absolute
constant. The centers are equally spaced on the
log scale with spacing at least $1/b$, and the
log widths are at most $4/b$. Apply (9).
On the last band use $k<=s_m$ and (8).
This is the only use of the area bound.

Begin with harmonic measure from the chosen lift
over $P$ on the preimage of $g>S$. Its projection
is $nu_S$. On this whole upper region, including
the boundary, one has
$
                   abs(G_j-G_j (P)) <= 2 e^(L-S).
$
This follows by comparing $g$ with the disk Green
function after mapping by $G_j/e^L$, as on page
eight of the #gc. Constant functions are immediate.

#pagebreak()
= A list for the signs

For the lift of the upper region containing a
matching start, all $v_j$ with
$abs(G_j (P))>=e^(-L)$ stay within angular
distance $pi/3$ of the input directions.
Indeed the last bound keeps their squares within
relative error $1/100$, and their signs cannot
switch there. We allow *three more* arbitrary
initial signs throughout the proof. Thus up to
six exceptions are allowed in the upper region.

Record any lifted point by the sectors of all
its $v_j$, now in 64 equal half-open sectors
starting at zero. This word modulo 32 is exactly
the sector word for the $G_j$. Consequently on
the upper region the number of possible records
is at most $(n+2)^(a+C)$. Indeed for each ordinary
label only one of the two opposite sectors can
meet the prescribed angular window. We may specify
the exceptional labels and arbitrary signs there.

Given one record and the next word downstairs,
predict the next sector for each $v_j$ by taking
the one of the two choices with midpoint nearest
the previous midpoint, breaking ties by going
counterclockwise. If the label has $abs(G_j)>=e^(-L)$ at
both endpoints of a jump, this prediction is
correct whenever
$
                   abs(Z_j ("end")-Z_j ("start"))<1/2 .
$
For then the angular change is less than $pi/3$,
and even after adding a whole sector width it
is less than $pi/2$. Thus the number of errors
in this jump is at most $6+4 K_X ("end")$
if the jump begins at $X$.

Fix
$
             M=C_1 (1+n L^2/b)/p
$
for a large absolute constant. Use all records
from at most $C_2 b B$ jumps from any upper
record, with at most $6 C_2 b B+4M$ errors
in total. Take $C_2$ large enough that the
jump allowance includes $m+1$.


#pagebreak()
= A common list and the base recursion

These records lie in a list of size $exp(C E)$.
We record the downstairs word at each jump.
At most $6 C_2 b B+4M$ final bits differ from
the prediction with no errors. Indeed adding
32 to a previous sector interchanges the
predictions, including at a tie. The choices of
exceptional final bits thus cost at most
$(n+2)^(1+6C_2 b B+4M)$. Use the sector
midpoints as output packets.

Set $a_(m+1)=f$ at level zero. For $i=m,...,0$
let $A_i$ be harmonic on $D_i$, with data
$a_(i+1)$ on the lower level and zero on the
upper. Write
$
     l_i=frac(s_i+d_i-g,2d_i), quad P_i=P_(D_i) .
$
On the middle level $s_i$ set
$
                 a_i=(2 A_i-2 P_i/M)_+ .                     quad (12)
$
All $a_i$ are continuous and between zero and
one since $0<=A_i<=l_i$ inductively, and $l_i$
is one half on the middle level. With $s_(m+1)=0$,
identity (5) gives
$
            nu_(s_i)(a_i)>=nu_(s_(i+1))(a_(i+1))
                              -2 nu_(s_i)(P_i)/M .
$
One can apply (5) to harmonic extensions with
continuous data by uniform approximation.
Consequently (11) gives, for $C_1$ large,
$
                        nu_S (a_0)>=p/2                      quad (13)
$
whenever the harmonic measure hypothesis in (3)
holds. These estimates are on the base only.

#pagebreak()
= Subharmonic functions on the cover

A history at step $i$ is any sequence
$X_0,...,X_i$ over $s_0,...,s_i$ respectively,
with first point in the closed upper piece of
the chosen start *or any of its translates* by
sign changes at $abs(G_j (P))<e^(-L)$. These
all have upper records by page nine. Its cost is
$
                    r=sum_(k<i) K_(X_k)(X_(k+1)).
$
Use histories without any restriction on later
points. For each one set $X=X_i$ and form the function
on the closed lifted band at step $i$ given by
$
 2^(-(m-i)) (A_i-l_i r/M-(K_X +P_i)/M)_+ .                  quad (14)
$
All functions are evaluated at $Y$. This is
continuous, subharmonic inside by (10), at most
one, and zero on the upper level. Positive
values require
$
                     r+K_X (Y)<M
$
since $A_i<=l_i<=1$. Thus the history followed
by $Y$ gives one of the allowed records by page
nine. This applies throughout the band.

Take the maximum of (14) over histories. These
are compact sets independent of $Y$, so the result
is continuous by joint continuity and subharmonic
by the submean property. On the last band the
value on the lower side is at most $f$. On every
earlier band the lower side value is at most
the maximum already obtained in the next band.
Indeed append that point $Y$ to the history.
It is now the middle point of the next step,
so the new cost is $r+K_X (Y)$ and the evaluation
at the start of the step has no further squared
change. By (12) and $l_(i+1)(Y)=1/2$ the resulting
value is exactly
$
      2^(-(m-i)) (a_(i+1)(Y)-(r+K_X (Y))/M)_+ .
$

#pagebreak()
= Pasting and the starts

Take the maximum of all the band functions where
defined, using zero elsewhere. This is continuous
and subharmonic in the interior. Indeed add the
bands from last to first, using the boundary
comparisons on page eleven and the subharmonic
pasting rule. The rule follows at a boundary
point by the submean inequality for the old
function, which agrees there and is dominated
in a neighborhood.

On the chosen lift of the upper piece and *every*
translate allowed on page eleven, take the maximum
also with the pullback of the harmonic extension
from level $S$ of $2^(-m-1) a_0$. At each point
$Y$ of the interface on any of these pieces, we
may use $X_0=Y$ in (14), with $r=K_Y (Y)=0$.
Thus the step zero band dominates the data there
by (12). This includes translates disconnected
from the chosen lift. They must be allowed in
the histories even for a constant $G_j$ in the
transition of the cutoff on page six.

All the added points still have upper records. In the upper region a label
with $abs(G_j)<=e^(-L)/4$ must belong to this
set by page eight. Thus invariance under the
required small sign changes holds also here.
The functions (14) already have it by page seven.

The value at the starting lift is at least
$2^(-m-1) p/2$ by (13) and projection of harmonic
measure. Throughout the construction every
positive point has an allowed record, so the
closed sectors about their midpoints suffice
on the support. At this stage the function was
constructed for just one start. The cost and
the list of records are uniform.

#pagebreak()
= One function for all the starts

In the closed cover consider the compact set
where the harmonic extension of $f$ is at least
$p$ and the $v_j$ lie within $pi/4$ of the input
directions, allowing up to three arbitrary labels.
This includes all required starts. The construction
for a single start applies to each interior point
of this set because of the extra allowance on
page nine.

At a boundary point of the set, take a small
base neighborhood cut by a coordinate circle
meeting the boundary transversely. Use the lift
containing that point and all translates obtained
by changing any signs with $abs(G_j)<e^(-L)$
at the point. On each of these pieces take a
harmonic function with boundary data $f$ tapered
continuously to zero near the ends of the original
boundary arc, and zero on the artificial circle.
Keep the full data at the point. Extend by zero
elsewhere. For a sufficiently small neighborhood
all these points have upper records and only
the freely changed labels can have
$abs(G_j)<=e^(-L)/4$ there. This is the required
invariant function locally, with value at least
$p$ at the boundary point.

Each function gives its lower bound with a factor
two loss in a neighborhood of its start, by
continuity. Take the maximum for a finite subcover.
The number needed costs nothing since the common
list covers all the supports. This proves (3)
and (4), including the small sign invariance.

#pagebreak()
= Zeros and smaller lists

We record two variants of the theorem.

*Ramification.* Interior zeros are allowed if
one works on the normalization, counting sheets
with local degrees in (4). Locally at a zero use
a centered coordinate $z$. Each $G_j$ is a unit
times $z^(k_j)$. If all orders are even, use the
ordinary disks with square roots of the units.
Otherwise put $z=w^2$ and take one disk for each
pair of sign lists related by $w mapsto -w$.
This gives the compact cover with the required
ramification.

The functions $Z_j$ in (7) are smooth, vanishing
near their own zeros. All Laplacian comparisons
pull back in local coordinates. The calculations
of (8) and (9) are downstairs and apply with the
same bounds, since the positive part in (9)
vanishes near zeros. Harmonic extensions from the
base pull back across the ramification. For traces
of harmonic functions use the removable singularity
theorem and continuity with the stated local degrees.

In the words downstairs assign sector zero at a
zero. Allow all changes of at most three entries
in that list, increasing $a$ by an absolute constant.
Upstairs also assign sector zero there. The estimates
on errors already allow the small labels. Take
closed sectors including their vertices in the
compactness and support arguments. Prescribe
no angle at a zero. Choose levels also avoiding
the finitely many branch values. In (14) the
squared change is insensitive to all branches
over a zero when restricted to the signs there.
All other steps are unchanged.

*Fewer labels.* The same estimates with the original
$n$ hold for any shorter list using the same bounds.
Pad by constant functions one with starting direction
one, then restrict to the corresponding fixed sheets.
