#set document(title: "Radial exclusion without exterior strength bounds")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let rc = link("maxwell-radial-conductor.typ")[radial conductor argument]
#let cc = link("maxwell-cone-clearance.typ")[winding theorem]
#let pt = link("maxwell-polynomial-radii.typ")[polynomial depth estimate]
#let dw = link("maxwell-dormant-witnesses.typ")[second contact theorem]
#let dc = link("maxwell-deep-cone.typ")[deep cone proof]
#let pc = link("maxwell-packet-curves.typ")[packet count on a curve]
#let grad = math.nabla
#let EE = math.bb("E")
#let pr = math.op("Pr")
#let dist = math.op("dist")
#let wedge = $∧$
#let card = math.op("card")

= A second radius with arbitrary strengths

Suppose two Coulomb distance squares are
small at a point of small field. We improve
a missing radius result for the second
one. In logarithmic depths our first
threshold uses
$
                         (1+D_i) exp(C sqrt(n) ell^(7/2))
$
where $i$ denotes the second label and
$D_i$ is the depth of its strength.
The second threshold is $C log^9 (n+2)$.
There is no restriction on the other
strength depths.

We also give an interval criterion that
replaces the exponential by a quasipolynomial
in a range allowing arbitrarily many
smaller strengths. It uses the #rc and
can keep one extra label even beyond
the selected interval.

For the general bound we use the #dw
with two new estimates. One works on
disks with a single pole, even at very fine
precision. The other counts visits of a
planar Brownian path to sets selected in
strength order. We give the changes to
the proof and check its quantitative inputs.

We assume inverse polynomial margins on
the site columns. The results are on paper.

#pagebreak()
= Setup

Use the notation on page two of the #rc.
To recall it, let $n>=4$, $ell=log(n+2)$,
and $A>=1$ fixed. Assume the real sites
$p_l$ in three dimensions have norms at
most two and each four distinct columns
among
$
                (1,p_l,norm(p_l)^2), quad (0,0,1)
$
have least singular value at least $n^(-A)$.
Use a zero middle block on the last column.
Take complex strengths with
$
         0<abs(q_l)<=abs(q_1)=1, quad D_l=-log abs(q_l) .
$
For $z in CC^3$ set
$
 b_l=p_l-p_1, quad c_l=norm(b_l)^2, quad u=z dot z, \
 G_l=1-2 b_l dot z+c_l u, quad s_l=-log abs(G_l), \
 C_l=(z-u b_l,z times b_l) .
$
Use bilinear dot and cross products and
Hermitian norms. Set $s_l=+infinity$ at a
zero. Use distinct $j,i$ other than $1$ as
first and second label. Take any list $S$
containing $1,i$ but excluding $j$. Use
arbitrary roots on it with
$
           v_l^2=G_l!=0, quad v_1=1, quad
                       H_S=sum_(l in S) frac(q_l C_l,v_l^3) .
$
For $P,T>0$ test
$
       s_j>=P, quad norm(H_S wedge C_j)<=e^(-P),
                                  quad s_i>=T .               quad (1)
$
In particular the first squared distance
may vanish exactly.

#pagebreak()
= Two estimates

Take sufficiently large $n$ depending on
$A$. Constants $C$ can increase and use only
$A$. Use the second threshold
$
                             T>=C ell^9 .
$
*Interval criterion.* Suppose some $a,b$
satisfy
$
  1+D_i<=a<b<=P, quad
  m=card {l in S without {1,i}:a<=D_l<b}, \
                       log(b/a)>=C(ell^3+m) .                quad (2)
$
Then the set of real numbers $s_i$ in (1)
has length at most
$
                            exp(-exp(ell^3)) .               quad (3)
$
*General estimate.* For any fixed $p>=1$
the length is at most $exp(-n^p)$ if
$
                      P>=(1+D_i) exp(C sqrt(n) ell^(7/2)) .            quad (4)
$
In this second assertion the constants and
size requirement on $n$ may also use $p$.
Use outer length. In both statements take
the union over all positions, lists, pairs
and signs satisfying the hypotheses, for
the given sites and strengths. The interval
can depend on the list and the pair.

Thus on any continuous path of (1) without
the lower bound on $s_i$, one has a missing
intermediate level for $s_i$ in $[T,T+1]$
under either hypothesis. In particular the
motion cannot take $s_i$ from below $T$
to above $T+1$. The #dw used an exponent
of order $sqrt(n) ell^8$ in (4) and a
second threshold of order $sqrt(n) ell$.

#pagebreak()
= Which terms to keep

We prove the interval criterion. Fix the
list, pair and interval. Among the exterior
labels $l in S without {i}$ keep the anchor
and every label with $D_l<b$. We may have
to keep one more exterior label $k$ with
$D_k>=b$.

Indeed by page five of the #rc we have
$
     norm(z)+abs(u)+max_l abs(G_l)<=n^C
$
in (1). At most three of the $G_l$ are
below a sufficiently small inverse power
$n^(-C_0)$ in modulus. Two of them are
$G_i,G_j$ by the hypotheses. If any further
one with index in $S$ is below this cutoff,
keep that label as well. Call the resulting
list, including $i$, $I$. At this point
$
                norm((H_S-H_I) wedge C_j)<=n^C e^(-b) .
$
Use the inverse polynomial lower bounds
for every discarded denominator. This
estimate includes a discarded label at
*exactly* $D_l=b$.

Since $b<=P$ and $b>=exp(C ell^3)$, we have
$
              s_j>=b/2, quad norm(H_I wedge C_j)<=e^(-b/2) . quad (5)
$
Thus the construction on pages five to
fifteen of the #rc works on $I$ with
precision $b/2$. Even when $P=b$, no
additional room is needed at that endpoint.
There are at most $n$ possible choices of
$I$ for this fixed list, pair and interval.

#pagebreak()
= A transfer with one unrestricted term

Here are details of that use of the #rc.
On $G_j=0$ use $w^2=G_i$ and the angular
coordinate $t$ of (5) there. Impose the
scalar equation
$
 R=sum_(l in I without {i})
 frac(q_l det(z-u b_l,b_j-b_l,b_i-b_l),v_l^3)=0 .
$
Keep all exterior radicals on this list
nonzero. The normalized curve is finite over
a disk of inverse polynomial radius in $w$.
Indeed the anchor dominates towards both
angular ends. At a third contact the
numerator determinant for the third label
has inverse polynomial lower bound, hence
$R=0$ bounds $abs(q_l/v_l^3)$ by a polynomial
for *every* retained exterior label. For
fixed nonzero charges this gives compactness
over closed subdisks even for arbitrarily
large $D_k$. This is the proof on pages
seven through nine there, valid for $I$.

On the curve write
$
      H_(I without {i})=E C_i+E' C_j, quad B=q_i+w^3 E, \
                           lambda=log frac(2,abs(B)) .
$
Here $E,E'$ are holomorphic and polynomially
bounded, with $B=q_i$ over zero. By (5)
and the transfer on page fifteen there,
at the same $w=v_i$ there is a point of
the curve with
$
                          lambda>=b/n^(C_3) .                quad (6)
$
Use a sufficiently large fixed $C_3$ to
include the factor two. The transfer
preserves the radial coordinate exactly.

#pagebreak()
= Uniformity of the angular estimates

At a third contact the transfer clears its
pole *before* moving to $G_j=0$, using its
root as angular coordinate. The row defining
$E$ in the chart kills that contact column.
The cleared scalar at the third root zero
is nonzero because the charge is nonzero.
A uniform lower bound at that center is not
used. The estimate is for the supremum on
a disk, using anchor dominance and the flag
of independent germs on pages thirteen and
fourteen of the #rc. No upper bound on the
strength depths is required through (6).

Use the radial domain $Y$ and
$
                x=log(r/abs(w)), quad
                e^(-K/2)/2<r<e^(-K/2)
$
of page sixteen there. Take the power $H$
for confinement at $x>H$, then the failure
exponent $B_0$ with $H n^(-B_0)<=1/100$.
Take $K$ from the #cc with this exponent
and size parameter $n+2$, as on page
twenty-three of the #rc. Thus $K<=C ell^9$.
Assume $T>=4K$ by choosing its constant.

Pages sixteen through twenty-two of the #rc
apply with these choices and list $I$. In
particular every cutoff $chi_alpha$ for a
single angular window there satisfies
$
  integral_(U=delta) (x-1/50)_+ chi_alpha
                          norm(grad U) dif s<=delta n^C      quad (7)
$
for the potentials and levels specified
on page twenty-one there. This estimates
flux on the normalized curve. It will be
used after listing even the untested signs.

#pagebreak()
= Protecting a shorter list

For all these estimates a small third root
may approach zero without changing a power
of $n$. In (7) the angular cutoff releases
the condition on a root below a sufficiently
small inverse polynomial modulus. There is
at most one such exterior root, and the area
proof uses packet valence for the projections
to $w$ and $t$ with a sign free. In particular
no derivative of the argument of an
arbitrarily small root enters the estimates.

Take $D$ satisfying
$
          n^2 K a<= D<=2n^2 K a, \
          [D,D+20K] inter {D_l:l in I without {1,i}}=emptyset .
                                                               quad (8)
$
Indeed delete at most $n$ intervals of length
$20K$ and use $a>=1$. Take the constant
in (2) large so $D+20K<b$. All exterior
labels with $D_l<=D$ will be tested. Among
the other exterior labels on $I$ there are
at most
$
                              m+1                            quad (9)
$
because they belong to the interval of (2)
or constitute the one additional label.

We shall apply the version of the #cc on
the exact cone with a term omitted, including
arbitrary further omissions as explained on
page twenty-seven of the #rc. This requires
the gap (8) but has no upper bound on the
depths of the untested terms.

#pagebreak()
= The comparison level

Repeat pages twenty-three through twenty-five
of the #rc for (6). Explicitly fix an input
window of angular tolerance $pi/8$ on *all*
retained exterior roots. Suppose that on
(6) in this window the values of $x$ in
$[X,2X]$, $X>=1$, have length at least
$
                     exp(-A_0 X), quad A_0=exp(ell^3).
$
There is a conductor inside the open input
packet with $X/2<x<3X$ and
$lambda>=b/n^(C_3+1)$. Its potential $U$
on $Y$ equals one there, vanishes on the
outer circle and has source mass at least
$c/((1+A_0)X)$. The proof projects to the
maximum on each $w$ fiber. It uses no
bound on the full number of sheets.

Choose a regular level $delta$ of $U$ with
$
                     delta_*<delta<2delta_*, \
                 delta_*=exp(-C_1 (ell^3+m)) .              quad (10)
$
Take $C_1$ sufficiently large after the
winding costs and before the constant of
(2). On $U>=delta$, by comparison using
superharmonicity,
$
          lambda>=frac(delta b,n^(C_3+1))
                             >=10(1+D)+100 K+C ell .
$
Indeed $D<=2n^2 K a$ and the ratio $b/a$
in (2) absorbs the indicated exponential
and all polynomial factors. Thus $U<delta$
over $w=0$ by the value of $B$ there. By
(12) of the #rc the field on $I$ meets
the winding test on a neighborhood of
$U>=delta$.

#pagebreak()
= Charging the extra signs

In detail, $s_i>K$, $G_j=0$ and
$
           dist(H_I,CC C_j)<exp(-D-20K)
$
there, with polynomial bounds on position.
Use (33) of the #cc and (8) here to obtain
the subharmonic function $0<=h<=1$ as on
page twenty-seven of the #rc. On the
conductor $h>=1-n^(-B_0)$. It vanishes
off at most $exp(C_2 ell^3)$ angular windows
of tolerance $pi/6$ for the tested roots.

For each of these windows include all
choices from a cover of the circle by
twelve windows of tolerance $pi/6$ on each
untested exterior root. This gives at most
$
                     12^(m+1) exp(C_2 ell^3)                 quad (11)
$
full windows by (9). Taking the maximum
$chi$ of their cutoffs still gives $chi=1$
wherever $h>0$. In particular the comparison
on page twenty-eight there is unchanged.
It uses the oscillation bound $1/20$ on
every component of $x>H$, valid for the
maximum independently of the number of
windows. Thus the harmonic extension on
$U>delta$ of
$
                      x (1-min(1,2chi))
$
is at most $1/100$ on the conductor.
This use of the angular estimate saves a
factor depending on the possible range of
$x$. No control of the largest depth among
the labels in (9) has been assumed.

#pagebreak()
= The length bound

Apply the weighted flux comparison on page
twenty-nine of the #rc with these full
windows. The lower bound uses $x>X/2$ on
the conductor and the estimate on the
extension just obtained. The upper bound
uses (7) for each of (11). They give
$
        frac(c,1+A_0)<=2 delta n^C 12^(m+1) exp(C_2 ell^3) .
$
Choose $C_1>C_2+10$ in (10), with $C_2>=1$,
and then the constant of (2) sufficiently
large. This is impossible for large $n$.
All choices are uniform in $m$.

Thus in each input window the possible $x$
in the specified range have length less
than $exp(-A_0 X)$. At the moved points
of (6) we have $x>=K$ by $T>=4K$ and
$
                          s_i=2x-2 log r .
$
Sum over dyadic $X$ starting at the last
dyadic number below $K$, at least $K/2$,
and use $dif s_i=2 dif x$. The cost is at
most $4 exp(-A_0 K/2)$ per input window.
As in the #rc, attach the input window
after moving the point to the curve.

There are at most $exp(C n)$ choices in
all. Use the lists, pairs, possible extra
labels, and fixed covers of the circles by
bounded numbers of closed input windows.
For each list and pair one interval of (2)
suffices. Summation proves (3). In fact,
the choices of radii and of the analytic
curve in this proof can all be fixed per
retained list and pair.

#pagebreak()
= Why a different comparison is needed

For example in (2) one can take $a$ a
polynomial times $1+D_i$ and allow
$O(ell^3)$ intermediate labels. If the
interval reaches a large enough factor
$exp(C ell^3)$ this gives a quasipolynomial
multiplier with no dependence on the
number of labels at or beyond its upper
end. But (4) alone need not provide an
interval as in (2). For example we could
fill the entire available log range with
a uniform grid of strength depths in log
coordinates, with gap $o(1)$ on that scale.

We now prove the general bound. We use
the proof of the #dw, which compares a
sequence of fields after deleting successive
groups of labels. We specify the changes
including the estimates for the new range
of parameters. From this point we use
equation numbers with a prefix, for instance
$"D"(10)$ for equation (10) in that argument.
The letter $D$ with a subscript still denotes
a strength depth.

As in the #dw, scale to the unit ball,
using half the sites' original coordinates
and doubling $z$. This multiplies the first
block of each $C_l$ by two, preserving the
second and the $G_l$. The scaling of site
columns costs a factor at most four in
the inverse bound, so use $A+1$ in the
#dw for large $n$. Thus one may use
$P/2$ in place of $P$ in (1), absorbed by
the constant in (4). We keep the notation
$P$ for the available precision after this
change.

#pagebreak()
= A range of strips

Set $N=n+2$. The strip in $"D"(2)$ will now
be used with
$
   2K<=s_i<=3K, quad
             C_* ell^9<=K<=n^(p+5) .                         quad (12)
$
Here $C_*$ can be sufficiently large
independently of the choice inside this
range. Use $y=s_i$. We will bound length in
$abs(v_i)$ by $exp(-2 n^(p+6))$ in each strip.

For clarity we describe how the earlier
proof is used. On $G_j=0$ put $xi=G_i$,
so $y=-log abs(xi)$. Use the angular
coordinate $t$ of $"D"(4)$, which parametrizes
the direction from the vertex of the cone.
In these coordinates
$
                         G_l=a_l (t)+b'_l (t) xi
$
for every other exterior label. The fixed
zeros of the $a_l$ are the marks of the
earlier proof. The denominator is common.
The bounds on pages six through nine there
apply here, as those for the angular
coordinate use only $abs(xi)$ below a
sufficiently small inverse power. In
particular use its two holomorphic field
coordinates $f$, with norm comparable to
$norm(H_S wedge C_j)$ up to polynomial
factors, and potential
$
                           V=sqrt(u) sum_(l in S) q_l/v_l
$
on the cover with the extra root, including
its branch points. The estimates apply also
to the successive retained lists.

#pagebreak()
= Initial powers

To avoid confusion use $T_0,T_1$ for
the two auxiliary powers $T,T'$ of $n$
on pages ten to twelve of the #dw. Choose
$T_0$ as there with its length exponent
$m=p+7$, making it much larger than the
upper bound on $K$ in (12). Choose $T_1$
and then $M$ as there. These powers can
be chosen independently of $C_*$ and the
trial constants below. In particular
$M>=n^6 (T_1+1)^3$.

Page ten there disposes of a third square
at depth $T_0$ or more, with length cost
below $exp(-2 n^(p+7))$ in $abs(v_i)$.
This uses $"D"(7)$ and the square root
Hölder bound and does not need the earlier
lower bound on $K$. For the rest use the
projection and input charts in $"D"(8)$
through $"D"(10)$. The projection keeps
$xi$ fixed at the end. Its cost and chart
multiplicities use polynomial powers in
log scale since $3.1K<T_0$. The initial
interval has length $P/(32N)$ and $P/N$
still dominates every fixed polynomial.

Use the phases of $"D"(11)$, with the
same possible protection of a third label,
and the domains $"D"(12)$. Write $a$ for a
phase precision. Throughout a phase
$
              y>K, quad norm(f)<e^(-a+5M) .
$
In particular the actual domain and the
slack in the comparison fit the collar of
pages eight and nine there.

#pagebreak()
= Two parts of the earlier proof

Here are the estimates we need to replace.

+ The trial test $"D"(34)$ used a stationary
  value argument requiring a large $K^2/n$.
  We replace it by a scalar count with a
  polynomial loss in the number of words.
  It needs only the lower bound in (12).
+ We use a smaller record of visited squares
  at $"D"(19)$. We keep the rank calculation
  for successive deletions. We improve the
  probabilistic count allowing prefixes
  of the ordered list to change during
  the motion.

The rest of the analytic test and the
estimate of the initial measure will use
the original comparisons. We give their
dependencies after proving the two new
bounds. In particular the powers of $n$ in
the field and input estimates enter before
the large constant in (4).

For the first replacement take
$k=ceil(C_4 ell)$ with $C_4$ sufficiently
large. Use the trial circles on page
thirty-eight of the #dw, at radii between
$2r$ and $3r$ at the marks, with $r$
sufficiently small in inverse polynomial
units. All the regular exterior factors
including $u$ have inverse polynomial
lower bounds on those circles, as do
their denominators. Thus for $t$ there
we have holomorphic branches of all these
roots in $w=v_i$ on a disk of inverse
polynomial radius, since $xi=w^2$.

#pagebreak()
= The scalar input

Use any list of at most $k$ current labels
other than $1,i$. Fix all exterior signs
outside the list, including that of any
formerly protected label, and the choice
of $sqrt(u)$. At a good point $t$ on the
circle and for any fixed $v_0$, there are
at most $n^C$ sign words $sigma$ on the list
with witnesses to
$
       0<abs(w)<=e^(-K/2), \
       abs(V_sigma (w)-v_0)+abs(V'_sigma (w))<=e^(-a+30M) .
                                                               quad (13)
$
Here the prime is in $w$ holding $t$
fixed. The polynomial power is independent
of $C_4$ and $C_*$. Good points for a
fixed list work also for its sublists,
with excluded arc fraction $e^(-c k)$.

We give the proof to check the use of a
different angular coordinate from the #cc.
Use the circle estimates on page thirty-nine
of the #dw from pages nine through eleven
of the #dc. On the good angles, for any
nonempty sublist $J$ and any signs,
$
    abs(sum_(l in J) frac(plus.minus q_l,sqrt(a_l (t))))
           >= exp(-C k^6 ell) max_(l in J) abs(q_l) .         quad (14)
$
These estimates use only the indicated
separations, inverse polynomial disk sizes
and the fixed list. In particular neither
$K$ nor any absolute lower bound on the
strengths enters this choice of angles.

#pagebreak()
= A meromorphic derivative

Rescale by $R=e^(-K/4)$, $X=w/R$ and write
$U_sigma (X)=V_sigma (R X)$,
$g_sigma=U'_sigma$. Each $g_sigma$ has a
pole at zero and takes any finite value
at most $d=n^C$ times on the unit disk
with multiplicities. Indeed use page two
of the #pc after subtracting a constant.
The squares of the roots in $U_sigma$,
other than the explicit $w$, are polynomials
of bounded degree in $X$, and these roots
stay in fixed half-planes on twice the
disk by the clearances. The root $w$ is
already rational. Differentiation preserves
bounded rational degrees per term. The
pole in $U_sigma$ has nonzero residue since
$q_i!=0$ and $u!=0$ at zero on the circle.

For words differing only at strengths of
modulus at most $lambda$ we have
$
 U_sigma-U_(sigma')=c_(sigma sigma')+E, \
                   abs(E)+abs(E')<=n^C lambda R^2           quad (15)
$
on the unit disk. The constant is the
difference at zero after the common pole
cancels. This follows from even dependence
of all the regular terms on $w$, with
polynomial bounds on a disk of inverse
polynomial radius after each strength
factor has been removed. By (14),
$abs(c_(sigma sigma'))>=lambda exp(-C k^6 ell)$
if $lambda$ is the largest modulus actually
differing. Use also $abs(sqrt(u))>=n^(-C)$
there.

#pagebreak()
= Splitting the words

Take one witness per successful word. In
any group of at least two words let $lambda$
be the largest strength modulus varying in
the group. Choose
$
     lambda e^(-K/30)<=l_0<l_1<=lambda, \
                       l_1/l_0>=exp(K/(30(k+1)))
$
with no varying modulus strictly between
the two cutoffs, by logarithmic gaps.
Split the group by signs on moduli at least
$l_1$. For one representative $U$ of the
group, all its group witnesses have
$
            abs(U')<alpha/4, quad alpha=lambda e^(-K/6) ,
$
and the $U$ values of witnesses in different
parts differ by at least $lambda e^(-K/20)$.
Indeed by $"D"(11)$ every varying modulus
is at least $exp(-a+200M)$. The original
errors in (13) therefore cost less than
$lambda e^(-2K)$. The derivative in $X$
only improves the bound. Now use (15) and
$l_1 exp(-C k^6 ell)$ for the separation.
Here $K$ is sufficiently large compared to
$k^6 ell$ and $M$ is much larger than $K$.

Use the scalar construction on pages
forty-two through forty-four of the #cc.
Choose a regular level $s$ between $alpha$
and $2alpha$ of $abs(U')$ in the unit
$X$ disk. Consider components of $abs(U')<s$
containing witnesses, all of which have
a point within the inner eighth.

#pagebreak()
= Oscillation and multiplicity

Specifically we can choose the level with
perimeter at most $C sqrt(d)$ by coarea
and valence, transverse to the unit circle.
Paths along a segment with boundary detours
in one such component cost at most
$C sqrt(d)$ in length. Thus the oscillation
of $U$ there is at most $C alpha sqrt(d)$,
smaller than the value separation on page
seventeen. No component uses two parts of
the split. Use the witnesses in each
component as a new group, stopping on
single words.

A child component stays within the parent
and in $abs(U')<alpha/4$ for the parent's
function. This follows by the common
witness, the change at most $n^C lambda R^2$
in slope from (15), and the factor at
least $l_1/l_0$ of decrease at the next
split. This factor exceeds any fixed power
of $n$ for large $n$. There are at most
$k$ splitting levels on any branch.

Compact components pass their multiplicity
of derivative zeros to the children as an
upper bound on the sum of the corresponding
multiplicities, by boundary homotopy.
Components approaching the outer circle
use a separate area argument. As on pages
forty-two and forty-four of the #cc there
are at most $C sqrt(d)$ such components
for one function and level, by crossings
of intermediate circles and perimeter.
Each component with such a child has area
at least $c/d$ by the same reference.

#pagebreak()
= Using the word count

For the last area estimate use a cutoff on
the parent equal to one along the child's
path to radius $3/4$, cut off at radius
$7/8$ and $abs(U')=alpha/2$. Its energy
is at most $C d$ by valence. Integrate the
absolute derivative along perpendicular
lines to a projection of the path and use
Cauchy–Schwarz. Thus at each depth, by
disjointness, only $C d$ components can have
children reaching the outer boundary. Each
has only polynomially many such children
and at most $d$ compact children. The first
level has the same bounds for one function.
All later compact descendants are charged
by the multiplicities. This proves the
polynomial count in (13).

Hence use (13) for $"D"(34)$ with $n^C$
in place of $C n$ words. The motion still
supplies the required witness by $"D"(6)$,
$"D"(31)$ and the polynomial derivative
bounds on the trial annuli. In $"D"(36)$
the polynomial factor can be absorbed
by choosing $C_4$ sufficiently large after
the prescribed probability powers. The
valence and tree costs use absolute degree
bounds, so this choice is not circular.
The power in $n^C$ stays fixed since
$k<=n$ eventually.

Also $e^(-K)$ is negligible compared with
any fixed power of $exp(-ell^6)$ by (12).
Thus the small disk, jump and sampling
estimates of pages forty through
forty-five of the #dw still apply. We
obtain $"D"(33)$ for the new strip range.

#pagebreak()
= A planar estimate with a tail bound

We give the second replacement. As on pages
forty-six to forty-nine of the #dw take
$q<=2n$ disks of a common radius $30h$ whose
concentric fourfold enlargements are disjoint.
Use an arbitrary fixed order. Start planar
Brownian motion anywhere in a disk enclosing
them and run until its exit. The outer radius
and $1/h$ are polynomially bounded. We may
enlarge the outer disk by a fixed factor,
so the enlarged small disks are well inside.

At its first hit call a disk a record if
no predecessor has yet been hit. We use
$"D"(37)$, the uniform expectation bound
$
         EE " number of records " <=C(1+sqrt(q ell)) .
$
This bound works also for each sublist.
To recall the cost, insert the disks in
order as holes in a larger domain and use
the Green functions with pole at the start.
One may remove a disk whose double contains
the start. Each squared record probability
is at most a constant times the drop at
the pole of the regular part of the Green
function. Indeed the difference of the two
functions has Dirichlet integral proportional
to that drop. Pair it with a cutoff of
bounded energy supported within the doubled
disk to recover the record probability.
The sum of drops is $O(ell)$ since a disk
of radius $h$ about the start remains and
the outer radius is polynomial. This yields
the displayed bound by Cauchy–Schwarz.
The enlargement for this proof can always
be made after specifying the stopping disk.

#pagebreak()
= Breaking up the ordered list

For every fixed $B>=1$ we claim that except
for probability $n^(-B)$ the number of
records is at most
$
                             C_B sqrt(q) ell .               quad (16)
$
This is immediate for $q<=ceil(ell)$.
Otherwise partition the ordered list into
$L=ceil(ell)$ consecutive blocks of size
at most $ceil(q/L)$. Run through the blocks
in *reverse* order. In the phase of a block
run until a disk in a strictly earlier block
is hit, or until the outer exit. This allows
immediate stops for skipped blocks.

Any record in the block is accounted for
by a record for the fresh path in this phase,
using just this block. Indeed earlier hits
of a strictly earlier block preclude any
later record in this block. At a transition
give the hit causing it to the new block
if applicable. A starting hit is counted
when running its own block. The disjointness
excludes simultaneous hits. More explicitly
one can take the number of fresh records in
a phase, through its stop, as a bound for
the records from that block. Use zero for
the remaining phases after the outer exit.

Conditionally from the start of a phase,
the uniform expected number of fresh records
is at most $C sqrt(q)$ by page twenty.
The same bound holds for the remaining
records after any stopping time within the
phase, since forgetting earlier hits only
increases the count available on the new
path.

#pagebreak()
= Thinning the disks

The conditional probability of making
$ceil(2 C sqrt(q))$ more records is at
most $1/2$, so by restarting the conditional
exponential moment of the phase count
divided by $C' sqrt(q)$ is at most two
for large $C'$. Multiplying over the $L$
phases by conditioning gives (16).

Count now the disks with at most $b'$
predecessors hit before their first visit,
where
$
                             b'=ceil(C_5 ell^2)
$
for a fixed constant $C_5>=1$. The constants
$C_B$ below may depend on $C_5$. As always
only visited disks count. We claim that
outside probability $n^(-B)$ their number
$Z$ satisfies
$
                     Z<=C_B (sqrt(q) ell^2+ell^(7/2)) .     quad (17)
$
Thin the list independently with probability
$1/(1+b')$, also independently of the path.
Conditionally on the path, the expected
number $R'$ of records in the thinned list
is at least $c Z/(1+b')$, by retaining
each qualifying disk and deleting its at
most $b'$ earlier hits among predecessors.
Thus if $Z>=1$ we have
$
         pr(R'>=c Z/(2(1+b')) | "path")
                          >=frac(c Z,2 q(1+b'))>=n^(-3)
$
for large $n$, using $R'<=q$ and $q<=2n$.
This inverse polynomial lower bound suffices
because (16) allows any fixed failure power.

#pagebreak()
= Summing over the scales

The thinned size $q'$ is at most
$C_B (q/(1+b')+ell)$ outside probability
$n^(-B-5)$ by the binomial exponential
moment. Conditional on the list, (16)
applies with $q'$ and failure exponent
$B+5$. Thus
$
             R'<=C_B ell (sqrt(q/(1+b'))+sqrt(ell))
$
except with probability at most $2 n^(-B-5)$.
By the conditional estimate on page
twenty-two this proves (17) after changing
the constant. Indeed multiplication of
the displayed bound by $2(1+b')/c$ gives
the proposed threshold up to a fixed
factor. The case $q=0$ is immediate.

Use dyadic squares as in $"D"(19)$, counting
a square as occupied if at least one mark
was assigned to it. A mark is assigned at
every scale down to the stopping scale of
page twenty-one of the #dw, with at most
one mark per bottom square. Keep for the
new tree just
+ occupied bottom squares,
+ squares with at least two occupied
  children.

Join to the closest remaining ancestor.
For a nonempty tree this gives one root.
It has at most $2n$ leaves and fewer than
$2n$ other vertices, since every branching
vertex has degree at least two downwards.
An empty tree needs no records. Every
vertex remembers the center and side of
its actual square.

#pagebreak()
= Recording at branch points and leaves

At each scale color the remaining squares
with boundedly many colors so their $30h$
disks within a color have disjoint fourfold
enlargements, with $h$ the side. This uses
only the grid of centers. Order them within
each scale and color by the smallest strength
depth of an assigned mark's label, breaking
ties arbitrarily.

Use the free path of $"D"(32)$ and the
consequence on page forty-six of the #dw
of the live visit bound $"D"(33)$. Outside
any prescribed inverse power failure
probability, at each scale and every time
on the motion, at most $C_5 ell^2$ disks
then occupied by current labels have been
visited so far. Indeed for a fixed current
list a new visit starts an attempt up to
exit from a $100h$ disk. Each costs boundedly
many new visits and hits an assigned mark
disk with conditional probability at least
$c/ell$. There are $O(k)$ successes by
$"D"(33)$. The exponential moment argument
there allows the union over every list and
scale. Take $C_5$ sufficiently large.

When a disk is hit while its square still
has a current label, all its predecessors
are still occupied by current labels as
well. This follows from deletion in groups
from the large-depth end, including ties.
Thus at the first visit to this disk it has
at most $b'$ already hit predecessors. We
can use (17) on the free path up to outer
exit. This probability bound uses no
conditioning on the live visits.

#pagebreak()
= A smaller budget

Sum (17) over the $O(ell)$ pairs of scale
and color. The sum of $q$ is now at most
$4n$. Thus the number visited while current
in the sense of page twenty-four is at most
$
            C(sqrt(n ell) ell^2+ell^(9/2)) .
$
Here we used Cauchy–Schwarz. A union bound
using slightly larger probability powers
suffices. Hence we may take
$
                 H_0=ceil(C_6 sqrt(n) ell^(5/2))              quad (18)
$
as the limit on the number of records,
for a large enough fixed $C_6$.

We specify the corresponding test of
compatibility in the #dw. In the new tree
record a vertex on a visit as on page
thirty-four there, using the $10h$ disk
at its center and requiring a current
label assigned to the square. Use only
enlargements of a record. Closure under
the new parents holds since these disks
are nested under containment of dyadic
squares. At any step the frontier consists
of unvisited vertices with visited parent,
or the unvisited root. Each mark is in a
visited bottom square or has its first
unvisited vertex on the frontier.

Thus every frontier square in use for a
current mark was avoided on its $10h$
scale throughout the motion up to this
test. A current label has been current
since the beginning. There is no need to
record the times at which any intermediate
squares with one child were visited.

#pagebreak()
= Checking the rank costs

Apply pages twenty-two to twenty-four and
thirty-four to thirty-five of the #dw with
this frontier. The root continuations and
the bit test for a frontier square use
only its own scale and the avoidance just
proved. All its assigned marks are within
one side of its center. This gives the same
near-one factors for square roots, including
on the segments of jumps, with minimum side
still bounded below by an inverse power.
Thus the packet cover per record costs
$n^C exp(C H_0)$ as before.

Each visited branching vertex splits its
bit column into at most four new columns.
Indeed every occupied child with just one
successor leads to a unique retained
descendant until the next branching or the
bottom. Each visited bottom vertex can free
at most one row. As in $"D"(20)$ the sign
space at a fixed position is affine over
$bb(F)_2$. Rank never decreases on adding
a record and increases by at most five.
Deleting rows for labels leaving the current
list therefore costs a total factor at most
$
                              2^(2+5H_0) .
$
This is the product of multiplicities in
the comparisons with record fixed at each
deletion. The full record histories up to
any phase have at most
$exp(C(H_0+1) ell)$ choices as in $"D"(21)$,
by specifying the vertices, the phase of
each first addition and the possible
protected label. These are all the needed
changes to the record used in the tests.

#pagebreak()
= The initial payment

We check the remaining dependencies.
For the moving disk tests on pages
twenty-five through twenty-seven and
thirty-two through thirty-six of the #dw,
take this tree and limit (18), with all
other rules unchanged. In particular a new
output record may be used at a phase end
also to test the current position. The
displacement estimate $"D"(32)$ has error
at most $4N exp(-ell^8)$, negligible at
the smallest square. The preceding pages
therefore bound even the number of vertices
with visits to their $20h$ disks while
current, as measured along the actual
motion. Use the $30h$ disks for the free
path and (12) in the continuation estimates.

For loss of the payment weighted by $y-K$,
use pages fifty through fifty-two there.
On each phase at $y>T_1$, the bound
$"D"(7)$ makes the angular variation smaller
than $exp(-ell^8)$. We have initially
$y<T_1$ by page thirteen here. Thus the
failure from too many records is preceded
by or coincides with a stop at $y<=T_1$,
using $20h$ visits at these low heights.
The deletion of intermediate squares
does not affect this argument at any
retained vertex. The same second protection
test and return to low height work unchanged.
Take the failure power sufficiently large
after $T_1$, then the sampling and trial
constants, $C_5$ on page twenty-four and
finally $C_6$ in (18). At fixed $C_4$ the
ratio $K/(k^6 ell)$ tends to infinity
uniformly in (12). The expected loss
estimate there still gives $"D"(29)$,
a lower bound of one for the initial test.

#pagebreak()
= The mass estimate

Use the smooth comparisons in $"D"(13)$
through $"D"(18)$ and $"D"(24)$ through
$"D"(27)$. The same interval of accuracies
spans a deletion and the same exponent
$M$ controls the errors. Those estimates
use the collar, the lower wall $y=K$ and
a bound $D_+=D_i+C ell$ on the payment.
The collar has fixed polynomial bounds
and $K$ in (12) leaves all the required
slack. In particular the derivative costs
in the strip $K<y<K+1$ use an annulus of
log width one in $G_i$ irrespective of
$K$. The first and second density comparisons
use no cost growing with the height $K$
of this strip.

In $"D"(24)$ the smoothing radius
$exp(-ell^8)$ and the new packet count give
a bound of
$
                      D_+ exp(C(H_0 ell+ell^8))
$
for the additive error. Together with
the history and rank bounds on page
twenty-six here, the expansion on page
thirty-one there gives $"D"(28)$ with
$
                cal(W)=exp(C_7 sqrt(n) ell^(7/2)) .          quad (19)
$
All fixed polynomial factors and the
smoothing costs are absorbed here. This
is the only change in the conclusion of
that comparison. The power $C_7$ can be
fixed before the constant in (4). All
errors and the final bound remain at most
linear in $D_+$ even if this is larger than
every fixed power of $n$.

#pagebreak()
= Estimating the strip lengths

Finally use the initial comparison of pages
fifty-three through fifty-nine of the #dw.
The lower bound of one from page twenty-seven
here and (19) give $"D"(41)$ with this
$cal(W)$. In its slice proof the determinant
uses $abs(xi)<=e^(-1.9K)$ as a small
perturbation of the pair conic. This
remains smaller than every inverse power.
The marks, dominance and inverse bounds
therefore persist, and the chart radii
have logarithmic costs bounded by fixed
polynomials by page thirteen here. Thus
the same slice estimate gives $"D"(43)$.
Explicitly, for positive length $s$ of
the projection to $abs(xi)$ in one starting
chart it yields
$
      1+log(2/s)>= n^(-C) sqrt(frac(P,D_+ cal(W))) .
$
The right hand side exceeds
$exp(c sqrt(n) ell^(7/2))$ by (4) with
sufficiently large constant.

This bound absorbs $2K$ for conversion to
$abs(v_i)$ length, the polynomial log costs
of the number of charts, all root choices,
and any further fixed powers of $n$. Together
with the discarded set on page thirteen
this proves the strip bound of page twelve.
In particular even after summing over
all the original lists at a fixed strip
we have length at most $exp(-2n^(p+6))$
in $abs(v_i)$ for sufficiently large $n$.
All these estimates hold uniformly over
the range (12).

#pagebreak()
= Covering the remaining depths

Take the constant in $T>=C ell^9$ at
least $2 C_*$. Use consecutive values of
$K$, starting at $C_* ell^9$ and multiplying
by $3/2$ while $K<=n^(p+5)$. The strips
overlap at the endpoints and cover up to
at least $n^(p+5)$. On each the conversion
from $abs(v_i)$ to $s_i$ costs a factor
at most $2 exp(3K/2)$ by the mean value
theorem. Thus the total length of interest
in these $O(ell)$ strips is at most
$exp(-2n^p)$ after also summing over pairs.

For $s_i>=n^(p+5)$ use Theorem 1 of the #pt
with every exterior label included in its
count and second threshold $n^(p+5)$.
Indeed its $W$ is at most
$C n^(5/2) sqrt(ell)$, so both inequalities
there follow for large $n$ by (4). This
step uses no upper bound on $D_i$. Its
length estimate absorbs the number of
pairs. Adding gives the general assertion
of page three.

There are two different mechanisms in the
results. For the general estimate the
cost is still exponential in a power of
$n$ because of the record over many
strength levels. For (2) we can stop at
one precision and pay only for the few
unprotected signs. Neither result gives
a polynomial first threshold with the
logarithmic second threshold in general.
