#set document(title: "Subexponential Coulomb counts across a deep gap")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let jets = link("maxwell-weighted-jets.typ")[weighted jet estimates]
#let deep = link("maxwell-deep-rank.typ")[derivative estimate]
#let pair = link("maxwell-transverse-pair.typ")[uniform pair]
#let gm = link("maxwell-root-mass.typ")[root mass estimate]
#let disks = link("maxwell-projection-disks.typ")[projection disks]
#let mt = link("maxwell-majority-transfer.typ")[majority transfer]
#let ps = link("maxwell-packet-surface.typ")[surface estimates]
#let gl = link("maxwell-green-levels.typ")[Green level estimate]
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let reg = link("../proofs/Max/Hypotheses/PolyMax/Splitting/Strength.lean")[strength regularization]
#let tr = math.op("Tr")
#let grad = math.nabla

= A count across a deep gap

Place $n>=4$ sites $p_i$ in the real unit ball in
three dimensions. Assume each matrix of four
distinct columns among
$
              (1,p_i,norm(p_i)^2), quad (0,0,1)
$
has least singular value at least $e^(-L)$,
where $L>=log(n+2)$. Take arbitrary signed real
strengths with $abs(q_1)=max_i abs(q_i)=1$.
Write
$
        F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3).
$

*Theorem.* There are absolute constants $C_*,C$
with the following property. For $1<=m<=n$,
$H>=L$ suppose
$
        abs(q_s) &>=e^(-H) &&quad(s<=m), \
        abs(q_j) &<=exp(-n^(C_*) (H+L)) &&quad(j>m).              quad (1)
$
Put $B_0=m^(2/3)L+H$, $l=log(n+2)$. The number
of isolated zeros of $F$ off the sites is at most
$
           exp(C (B_0+L sqrt(n l B_0)) l^2).                 quad (2)
$
This includes singular zeros. The second group
can contain vanishing strengths. Neither group
has a size restriction.

For instance take $L=O(log n)$, $H<=n^(2/3) log n$.
Then (2) gives
$
                        exp(O(n^(5/6) log^4 n)).
$
The count uses no test on field derivatives
or separation between roots. The gap (1) may
have a large fixed power of $n$ in the exponent.
The result is a paper proof.

#pagebreak()
= Where the savings enter

Call the first group strong and the second weak.
In the #deep the gap in log strength can be
linear in $n L$ plus the log of the inverse
derivative threshold. Here we take a larger
gap to allow *all* the roots. For example both
groups can have positive density with arbitrary
signs, strong magnitudes between $1/n$ and one
and all other magnitudes below $exp(-n^D)$ for
a sufficiently large fixed $D$.

We use the following chain of estimates.

+ The #jets give a transverse matrix of polynomial
  size from a finite jet at each real start. We
  can use order comparable to $m$. We test the
  norm of the whole vector of minors at once.
+ The #pair gives two equations per frame and
  list, working at all centers passing this test.
  The #disks allow a small affine perturbation
  of these equations. The area bound uses only
  the part selected by a cyclic sign product.
+ The #gm counts nearby roots with multiplicity
  using a continuous plurisuperharmonic function.
  The #mt uses these counts to replace a possibly
  branched model by surfaces with one coordinate,
  paying for $O(log n)$ comparisons.
+ The #ps supply the sign tests on these surfaces
  by the #gl. In particular the area exponent
  for the selected signs enters (2), while the
  full algebraic degree only enters the required
  precision through its logarithm.

All powers denoted by $C$ below are absolute
and can change between estimates. We specify
the order of choices. In particular we will
choose the model after setting all the distances
at which its roots are to be compared.

#pagebreak()
= The two sign sums

First take generic real data with all strengths
nonzero and affinely spanning sites. For complex
strengths $a$ with $1/(2n)<abs(a_i/q_i)<2n$
use all lifts
$
      r_i^2=(x-p_i) dot (x-p_i)!=0, quad
                      sum_i a_i (x-p_i)/r_i^3=0 .
$
Use the bilinear dot product and Hermitian norms.
Write
$
 b_i=p_i-p_1, quad z=(x-p_1)/r_1^2, quad v_i=r_i/r_1, \
 G_i=1-2 b_i dot z+norm(b_i)^2 z dot z=v_i^2, \
                     d_i=z-(z dot z)b_i .
$
Thus $v_1=1$ and $sum_i a_i d_i/v_i^3=0$.

On the strong graph $v_s^2=G_s!=0$ for
$2<=s<=m$ use $A_0,W$ on page two of the
#disks. By pages four and five of the #jets,
$
              norm(A_0)<=1/100                              quad (3)
$
at actual lifts. On $norm(A_0)<=3$ we have
$
             sum_("strong signs") W^2<=exp(C B_0)
$
at fixed $z$. At generic $a$ throughout the box,
$
                    tr W^2 <= 2^(n-m) exp(C B_0) .           quad (4)
$
The trace sums over all lifts. This is the
first sign average from the #jets, using the
#ann. It applies before freezing the strong
strengths. In particular $m=n$ follows since
$W>=1$ at positive lifts. We may assume also
$H<=n L$. Otherwise (2) follows already from
the bound $O(2^n n^3)$ for regular roots in
the #ann and the final perturbation step.

#pagebreak()
= What to construct

Now freeze $a_s=q_s$ for $s<=m$. Seek a continuous
nonnegative function $V$ on all the actual lifts
in the remaining strength box, subharmonic on
local holomorphic solutions, with
$
  V &>= 1 quad "on the physical positive lifts at" a=q, \
             sum_("weak signs") V &<= exp(C E_0) W^2 ,
           quad E_0=(B_0+L sqrt(n l B_0)) l^2 .             quad (5)
$
A positive lift has all $r_i>0$. A weak sign
change flips both $a_j$ and $r_j$, keeping the
strong graph point fixed. It is a bijection
on lifts. Summing the second inequality over
lifts and dividing by $2^(n-m)$
bounds the weak sign average of the trace by
$exp(C E_0)$ by (4).

The #ann applied in the weak coordinates now
gives (2) at $q$. In detail we can work on
the sign-invariant generic set there, where
the finitely many simple roots continue and
exhaust the fibers. On each coordinate line
through a good input only finitely many points
are missing. The trace is bounded for fixed
data by (5) and (4) and has subharmonic removals.
Successive half-annulus comparisons cost at
most the absolute constant on page five of the
#jets. This use of the annuli is separate from
constructing $V$ with the first $m$ strengths
held fixed.

For that construction use the normalized
strong field
$
                    f=sum_(s<=m) q_s d_s/v_s^3
$
on the strong graph. The precision in (1)
will be needed only when comparing its equations
with those at actual lifts.

#pagebreak()
= A test at every start

Take $h=m+10$, $a_*=4h$ and use jet orders
$
   K_0=binom(2a_*+6,2), quad Q_0=10^6 (K_0+2)^2, \
                    N=binom(Q_0+2,2).
$
Use a real orthonormal frame with $z=(y_1,y_2,t)$.
Take as list $u$ the three entries of $f$, or
the six entries of
$
                      G_o^2 f, quad d_o times f               quad (6)
$
for one weak index $o$. Test all weak labels
except $o$ in the second case and all in the
first. The matrix has columns the coefficients
through order $Q_0$ of
$
       w^beta u_i (y+w,t), quad abs(beta)<=Q_0
$
in two variables $w$. Let $chi$ be the vector
of *all* minors of size $N-K_0$.

At each real positive lift some frame and list
give
$
          norm(chi)>=e^(-M), quad
          abs(G_j)>=e^(-M) quad "for tested" j ,             quad (7)
$
where $M=n^C (H+L)$. The frames can be restricted
to a list of polynomial size.

To see this, use the interpolation on pages
six and seven of the #jets with $k=m$. All
strong terms are retained, so there is no
remainder to estimate. Some strong coefficient
through order $2m+1$ is at least $e^(-C h L)$.
In particular the hypothesis (9) there through
order $a_*-1$ holds with its $U=H$. This uses
only separation and the positive distances at
a real point with (3).

#pagebreak()
= The possible omitted label

Use pages eight to ten of the #jets with
this last coefficient bound. If a weak square
is below $exp(-C h^32 H)$ with a sufficiently
large constant, use our alternative list (6). The
recovery of an ordinary potential term at its
vertex uses degrees through $2m+2$, which fit
the same $K_0$ by page ten there. At a real
point all other weak squares are bounded below
by $e^(-C L)$ in that case. Indeed
$
            G_j=norm(b_j)^2 norm(z-b_j/norm(b_j)^2)^2
$
and the centers of these quadratics are
$e^(-C L)$ separated by inversion and the site
margin. With no such small square use $f$.
These are exactly the two transverse estimates
leading to (10) there. In either case we have
(7), enlarging $M$.

Each minor is a polynomial of degree at most
$Q_0 N$ in the frame entries. The rotation
net on page thirteen of the #jets loses at
most a factor two at the maximum of any one
of these polynomials. It suffices to use this
one net for all starts. There are at most
$n+1$ lists of equations.

We use Euclidean norm for $chi$. There can be
exponentially many entries, but the logarithm
of their number is $O(N)$ since the matrix has
at most $6N$ columns. On $norm(A_0)<=3$ we
may require, increasing the absolute power in
$M$, that
$
           norm(chi)+norm(grad chi)<=e^M .
$
Use Cauchy bounds on strong branches of radius
$e^(-C H)$, then expand the determinants. We
also include bounds $e^M$ for each $G_j$ and
its first derivatives.

#pagebreak()
= One cutoff per frame and list

Choose $C_1$ sufficiently large that
$W e^(-C_1 B_0)<=1$ on $norm(A_0)<=3$.
Take
$
      B=10^5 (1+C_1)B_0, quad U=10^5 (n+2) M .
$
Use the cutoff
$
 Gamma=e^(-M) norm(chi)
           product_(j " tested") (e^(-M)abs(G_j))
           (W e^(-C_1 B_0))^(U/B) .                         quad (8)
$
Here the last factor occurs just once. We use
the open manifold $norm(A_0)<3$.
All factors are at most one, and $log Gamma$
is plurisubharmonic by holomorphy and the tensor
norm description of $W$ on page five of the
#jets. At the appropriate real starts,
$
                        Gamma>= e^(-U/1000)
$
by (7) and $W>=1$. On the compact set
$
       cal(T)={norm(A_0)<=5/2, Gamma>=e^(-U/5)}
$
we have
$
    norm(chi)>=e^(-U/5), quad W>=e^(-B/5),
                   quad abs(G_j)>=Gamma
$
for tested $j$. Compactness uses the inverse
strong squares in $A_0$.

All chart and Lipschitz bounds required in the
#mt hold with log costs at most $n^C (H+L)$.
For (8) use the derivative bound on $log W$,
the bound by one for its powered factor, and
the norm inequality for differences of the
minor vectors. No derivative of the norm at
its zero is needed.

#pagebreak()
= The fixed model

Apply the #pair with $p=Q_0+6$, $K_0,Q_0$
as above and centers $cal(T)$. A single minor
at each such point is at least $e^(-U)$ by the
number of entries. The charts cost at most
$exp(C(n+H))$ by a mesh of size $e^(-C H)$
in $z$ and the strong signs. The degree and
chart hypotheses are thus met with initial
log costs at most $n^C (H+L)$.

The resulting pair $g$ is common to all tested
points for this frame and list. Choose an integer
$2<=K<=n^C$ to bound its transverse degrees,
the one-variable counts and the exponent in
the inverse estimate. Choose
$
               U+K+10<=A<=n^C (H+L)
$
as a common log bound in the #disks and the
#ps. This choice includes the prefactor loss of
the inverse estimate and the size and derivative
bounds of the #gm. Indeed the pair is formed by
polynomial multipliers of degree $O(K_0+1)$
with bounded coefficients on the monomial basis.
Use the original branch balls for Cauchy
estimates on the smaller cylinders, including
the affine perturbations below.

Choose $P=K^C A$ as in the #ps and use
$
    Q=1+log K, quad J=ceil(frac(log(10K),log(1.005))),
               quad P_s=1000^s P quad(0<=s<=J).
$
In particular $P_J<=n^C (H+L)$. Fix the affine
perturbation of the #disks with
$
                       T=1000 K P_J
$
in the notation of the #ps. It has norm at
most $e^(-T)$ on the charts. Use this one
perturbed pair $h_*$ for all the bands and
scales. Local counts and the inverse estimate
hold by the #pair.

#pagebreak()
= Proximity in the actual fibers

Project every actual lift with the strong
magnitudes and signs fixed in the strengths,
$a_s=q_s$ for $s<=m$, to the strong graph.
The strong *radicals* can still have all their
complex values. At a projected point of $cal(T)$
the list $u$ has norm at most
$
                     exp(C(U+L)) max_(j>m) abs(q_j) .
$
For the tested terms use the lower bound on
$abs(G_j)$ in (8) and the weak strength box.
In (6) the cross product kills the omitted
term and $G_o^2/v_o^3=v_o$ is bounded by
$e^(C L)$. This estimate needs no lower bound
on that one distance.

Take $C_*$ in (1) sufficiently large after all
the preceding choices. The multipliers of the
pair have norm at most $e^A$ on these charts.
We obtain
$
                    norm(h_*)<=2 e^(-T)
$
at every such projected point. Apply (5) of
the #pair with lower bound $e^(-A) d^K$, where
$d$ is distance to the model roots in the
same transverse rectangle and fiber, capped
at one, one for an empty set. There is a root
within
$
               (2 e^(A-T))^(1/K) <= e^(-40 P_J).
$
This is precisely (2) of the #mt. It is
required only inside $cal(T)$.

The model roots are finite multisets in the
rectangles, varying continuously over the
parameter disk at each center. For example this
follows by isolating each root in a smaller ball
and using conservation of local degree along
with the uniform absence of boundary roots.
The buffer and matching requirements follow
from the #disks as in the #ps.

#pagebreak()
= Spending the sign budget

Use the masses from the #gm at error $10^(-6)$.
The rectangles satisfy the bounds on page two
there, also for the perturbed pair. The omitted
roots beyond $e^(-2A)$ in the definition (1)
of the #mt cost at most $2 K A/P_s$ in that
comparison. Thus the mass hypotheses on page
three there hold. All parameters in the #ps
are now fixed. In particular
$
          Q=O(l), quad log P_J<=log T=O(l+log H), \
                          B+log T=O(B_0) .
$
The two surface inputs hold with
$
               E<=C (B_0+L sqrt(n l B_0))l
$
by (2) there and the ensuing choice of jump
parameter. Enlarge $E$ to include $log(J+1)$.

Apply the #mt with all input directions one,
no exceptions, and the whole actual family
above. Each lift has continuous nonzero weak
ratios. The test disks can be all local
holomorphic solution disks with the strong
strengths fixed. The resulting continuous
subharmonic test is at least one at every
start passing the cutoff in this list and
frame. Its weak sign sum is at most
$exp(C E Q)$. On its positive set we have
$Gamma>=e^(-U/10)$, hence $W>=e^(-B/10)$
by (8). Since $W$ stays fixed under weak sign
changes, the sign sum is at most
$
                         exp(C E Q+B/5) W^2 .
$
Sum these tests over the polynomially many
lists and frames of pages five and six.
Every physical positive lift at $q$ passes
at least one of the cutoffs and its ratios
are positive. We have obtained (5) with the
claimed cost.

#pagebreak()
= Isolated zeros and scope

Take any finite selection of isolated zeros
at the stated data. Use the #reg, in particular
#raw("Strength.regularize_in"), on the union of
disjoint small open neighborhoods off the sites.
This gives at least as many regular zeros in
that union for
arbitrarily close strengths. These persist
under small changes of strengths and sites
by the implicit function theorem. We can thus
take nonzero generic strengths and affinely
spanning sites as on page three. No position
of an old zero has to lie in a prescribed
derivative range.

To keep slack, use $2L,2H$ throughout the
perturbed argument. A slight spatial contraction
before the generic choice keeps all sites in the
unit ball. Renormalize strengths and retain a
maximal anchor among the first $m$ labels,
reordering that group if needed. The anchor can
be fixed in this way since we are free to use
any nearby generic array preserving the regular
roots. The original gap exponent can be taken
larger by two than the one needed for generic
data. Thus the weak inequalities, even at zero
strengths, allow the perturbations, and (2)
changes only by an absolute constant in the
exponent. The choice of a finite selection was
arbitrary. This proves the theorem.

The cost of inverse transverse radii in this
argument is paid from the gap in (1). The area
of the selected part uses the control of strong
denominators and the cyclic product, hence the
term $H$ in $B_0$. The proof gives no cut when
the strengths have many intermediate depths
preventing (1) at useful $H$. The four-column
margin is also retained. The unrestricted
subexponential estimate remains open.
