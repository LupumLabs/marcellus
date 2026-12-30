#set document(title: "Active Coulomb contacts and motion through a shell")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain theorem]
#let gj = link("maxwell-green-jets.typ")[Green comparison]
#let pw = link("maxwell-pair-windings.typ")[pair winding argument]
#let dp = link("maxwell-distance-priority.typ")[distance priority theorem]
#let sl = link("maxwell-scalar-levels.typ")[scalar level argument]
#let po = link("maxwell-pair-omission.typ")[pair omission argument]
#let ii = math.upright("i")
#let grad = math.nabla
#let card = math.op("card")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let diam = math.op("diam")
#let pr = math.op("Pr")

= Active charges in a small field

Consider a complex Coulomb field of very small
norm. A very weak charge can still contribute
substantially to it if the corresponding squared
distance is small. What happens if *two* very
weak charges make such contributions?

We prove an exit estimate in this case, allowing
arbitrarily small charges. It uses harmonic
measure and a sign estimate in one complex
variable. From any sufficiently deep pair of
active contacts, at every fixed positive cost in
the exponent, there is a probability bounded
away from zero of exiting within that cost in
signs. The list is common to a packet of starts.

We apply the estimate to counting real equilibria.
Inside a ball we separate off the potential of
exterior charges. With the two active contacts
excluded, *two scalar conditions* hold to high
precision for this potential. The second says
that the gradient has small bilinear square,
even when the gradient itself is substantial.

A test on a shell can now prevent escape from
the ball. We obtain a subexponential count
under conditions on the exterior harmonic
expansion at two radii. The omitted sites may
be distributed arbitrarily, subject to a
four-column margin. In particular there is no
additional density condition about lines, circles
or radial levels.

The proofs are on paper. The conditions on the
expansion are quantitative assumptions, and
we give an example at the end.

#pagebreak()
= Steering one complex variable

Fix $A>=1$, $epsilon>0$. Use $n$ sufficiently
large and at most $n$ labels. On a compact
bordered Riemann surface with nonempty boundary
and connected interior, take a holomorphic
function $t$, continuous up to the boundary,
with $abs(t)<=n^A$. Take at most $A n$ indexed
points $a_j$ in the same disk, with repetitions
allowed. For each label $l$ use a list $I_l$ of
at most $A$ distinct indices, powers
$k_(l j) in ZZ$ of absolute value at most $A$,
and a nonzero complex constant $c_l$.

Up to $A$ indices are shared. Each other index
is private and occurs in at most $A$ lists.
Require $abs(t-a_j)>=n^(-A)$ everywhere for shared
indices. Use continuous nonzero functions $w_l$
with
$
 abs(frac(w_l^2,
      c_l product_(j in I_l) (t-a_j)^(k_(l j)))-1)
                       <= 1/n                                  quad (1)
$
whenever $abs(t-a_j)>=n^(-A-2)$ for every index
in this list. No condition on the quotient
is needed elsewhere.

At the start, with $t=t_0$, at most $A$ private
indices may have $abs(t_0-a_j)<n^(-A)$. No
corresponding restriction is needed along
the path. Prescribe a closed angular window
of radius $pi/8$ for each starting $w_l$.
We use circular distance modulo $2pi$.

#pagebreak()
= The affine estimate

*Theorem 1.* There are at most $exp(epsilon n)$
lists of closed windows of radius $pi/5$, such
that the exit values of the $w_l$ are in one of
the lists with probability at least
$
                              p(A,epsilon)>0 .
$
The list of lists is common to all allowed
starts and surfaces, with the indexed data
and input windows fixed. The probability is
harmonic measure.

The same argument works for a stopped Brownian
path on an open part of a surface, assuming
almost sure finite stopping, with the bounds and
continuity through the stop and $t$ holomorphic
up to stopping in the interior. This includes
stopping at the first wall of a finite set of
continuous strict inequalities on a compact
bordered surface, or on exit from the surface,
whichever comes first. We include ties. In this
form the process must have the usual local
martingale property for harmonic functions of
$t$ until the stop. Bounded stopped processes
below are true martingales.

There is a variant with a single open half-plane
through zero at each label as input. First take sectors of width $pi/8$
for the actual squares. An interval of length $pi$ for the root
meets at most two arcs over a fixed sector,
but its endpoints are antipodal. If a sector
contains a squared bounding ray, split it there.
For this variant require at most $n^A$
simultaneous words *after* the additional cuts, distinguishing
equality. Then one arc suffices, and we apply
the theorem for each word with $epsilon/2$.

#pagebreak()
= Forward stops

Run in any smooth conformal metric. Put
$b=1/20$ and take $0<alpha<b/10$ fixed,
to be chosen small. Set
$
 R_j=n^(-A-1+j alpha), quad j=0,1,...,m,
$
stopping the list at the first $R_m>2n^A$.
Thus $m<=C(A)/alpha$. Write $r=abs(t-t_0)$.
Run first to $r=R_0$ or exit, including in
exit any terminal stop of the theorem.

Upon reaching $R_j$, $0<=j<m$, run to the
first of exit, $R_(j+1)$ and the lower radius
$R_(j-1)$, where we also set
$R_(-1)=R_0 n^(-alpha)$. Accept exit, including
ties, and arrival at the upper radius. The
conditional probability of acceptance is at
least $1/2$. Indeed the stopped harmonic
logarithm $log r$ starts at the midpoint of
its range and takes the lower value at each
rejection. This also works when $t$ is constant
over the motion by stopping at exit.

For the proof change the path law, at each
of these steps conditioning on acceptance
from the current point. Equivalently use the
product of the acceptance indicators divided
by their respective conditional probabilities,
using factors one after exit. This density has
mean one and is at most $2^m$. The new process
must exit, since it cannot reach $R_m$. On any
block of $h$ consecutive steps the conditional
law given the past costs at most $2^h$ relative
to the ordinary stopped law. The later factors
have conditional mean one.

#pagebreak()
= The steps that matter to one point

Set $D=abs(t_0-a)$ for one private point $a$
with $D>=n^(-A)$. Call it lost if
$
                    abs(t-a)<=n^(-b) D
$
at any time through exit. Suppose
$R_j<=D<R_(j+1)$. Here $1<=j<m$.
Up to arrival at $R_(j-1)$ there can be no
loss for large $n$. After arrival at $R_(j+3)$,
if this occurs, $r$ stays at least $R_(j+2)$
under the changed law, so again there is no loss.

Thus only four steps need to be tested, or
fewer by the end of the list. Start them if
the path is still running. At this time
$abs(t-a)>=D/2$, and up to their end it is
at most $2 n^(3alpha) D$, also for the
ordinary law stopped on a first rejection.
Stop additionally at a loss. Applying the
martingale identity to $log abs(t-a)$ bounds
the ordinary loss probability by
$
             frac(3alpha log n+log 4,b log n) .
$
The changed probability is at most sixteen
times this. The factor $2^m$ for the entire
motion is unnecessary here.

Declare every list incident to a lost point
bad. Include also all lists incident to
private indices within $n^(-A)$ of $t_0$,
with the strict inequality. Given any
$0<eta<1/4$ we can take $alpha$ sufficiently
small in terms of $A,eta$ that with changed
probability at least half there are at most
$eta n$ bad labels. Indeed the expected
number is at most $A^2+C A^2 alpha n/b$ for
large $n$. This costs at most $2^(m+1)$ in
the reciprocal of the original probability.

#pagebreak()
= Recording the other signs

Along each such path, at every index needed
by the good labels choose a continuous
determination of the square root of
$
                        frac(t-a_j,t_0-a_j)
$
starting at one. We will record the final
arguments to accuracy $1/(100 A^2)$. This
can be done for the shared indices individually,
using a constant-size mesh.

For private indices partition by dyadic ranges
$D_0<=abs(t_0-a_j)<2D_0$ starting with
$D_0=n^(-A)$. In each range use square cells
of side $n^(-2b)D_0$ on a fixed grid in the
plane. At most $C n^(4b)$ cells meet a given
annulus. There are $O_A (log n)$ annuli.
In a cell meeting indices needed by good
labels record one final argument on a mesh
with error at most $1/(200 A^2)$.

Indeed for any two such indices in one cell
the quotient $(t-a_j)/(t-a_k)$ stays within
$C n^(-b)$ of one, by the definition of loss.
So does the quotient divided by its starting
value. Thus the continuous roots starting at
one differ in angle by $O(n^(-b))$, giving
the claimed accuracy for the whole cell.
The dyadic assignments cost only a polynomial
number of choices over all $t_0$, by the
arrangement of $O_A (n log n)$ circles in the
plane, including their faces. Once the bad
labels are recorded the cells to use are
determined by these assignments.

#pagebreak()
= Number of records

On a good label (1) holds all along the path.
Thus $w_l$ divided by its starting value equals
the product of the recorded continuous roots
to the powers $k_(l j)$ up to a factor within
$O(1/n)$ of one. Its square has this property,
and continuity starting at one selects the
root near one for the factor. The angular
error in using the centers of the starting
windows and the recorded angles is at most
$
                         pi/8+1/100+O(1/n)<pi/5 .
$
For a bad label take one of eight angular
windows to cover its endpoint.

The total number of output lists is at most
$
 exp(O_A (n^(4b) log n))
           sum_(j=0)^(floor(eta n)) binom(n,j) 8^j .
$
Take $eta$ sufficiently small in terms of
$epsilon$ and then $alpha$ as above. This
proves Theorem 1 with a uniform positive
probability, for example
$2^(-2-ceil(C(A)/alpha))$.

It matters that the parameter is bounded in
one affine coordinate. The last radius cannot
be reached, so no prescription is needed for
motion from that circle. The price can get
large for small $epsilon$. In particular this
argument does not give a fixed positive
probability as the logarithmic size per
label of the allowed list tends to zero.

#pagebreak()
= Coulomb coordinates

Take $n$ real sites $p_i$ in the unit ball
of three-space with nonzero charges, allowed
to be complex. Relabel and normalize so
$abs(q_1)=max_i abs(q_i)=1$. Put
$
           ell=log(n+2), quad D_i=-log abs(q_i) .
$
For fixed $A>=1$ suppose every four distinct
columns among
$
              (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $n^(-A)$.
Use bilinear dot and cross products and
Hermitian norms. Write as in the #pa
$
    b_i=p_i-p_1, quad u=z dot z, \
    v_i^2=G_i=1-2b_i dot z+norm(b_i)^2 u!=0, quad v_1=1, \
    C_i=(z-u b_i,z times b_i), quad
    W_i=frac(q_i C_i,v_i^3), quad H=sum_i W_i .
$
Write $s_i=-log abs(G_i)$.
On $norm(H)<=3$ we have
$
   norm(z)+max_i (norm(W_i)+abs(G_i)) <=n^C, \
           s_i<=D_i+C ell, quad
        card {i:s_i>C ell}<=3,                               quad (2)
$
by pages four through six there. Here and below
$C$ can increase, depending only on fixed
parameters. A polynomial bound means $n^C$.

In these coordinates consider motion on a
compact bordered Riemann surface as for
Theorem 1, with the coordinates holomorphic
and (2) in force by $norm(H)<=3$ throughout.

#pagebreak()
= Two active contacts

A packet specifies an open half-plane through
zero for each $v_i$. Take distinct $i,j$ with
$
         min(D_i,D_j)/ell -> infinity .
$
Use sequences, including subsequences, and
assume at the launch
$
      s_l>=2D_l/3-o(D_l) quad (l=i,j).                        quad (3)
$
This implies $i,j!=1$ for large $n$. A sufficient
condition at the launch is
$norm(W_l)>=exp(-o(D_l))$ for both labels, by
the polynomial upper bounds on $norm(C_l)$.

*Theorem 2.* For every fixed $epsilon>0$ and
any input packet, a common list of at most
$exp(epsilon n)$ packets captures probability
at least $p(A,epsilon)>0$ at exit from every
launch satisfying (3) in this input packet,
for large $n$. The error rates in (3) and the
lower growth rate on the two depths must be
uniform in the launches. The list works at
fixed sites and pair, regardless of the
remaining log strength depths. The statement
also holds with the stopped convention of
Theorem 1.

Unlike the #pw this estimate does not require
a small field relative to the smallest charge,
and it applies through exit without a prescribed
wall on either of the two distances. It uses
the more specific launch condition (3).
It gives neither the small list nor the high
probability for motions within the pair
region obtained in that argument.

#pagebreak()
= Retention

Stop also when either of $s_i,s_j$ reaches
$K=C_0 ell$ from above, with a sufficiently
large fixed $C_0$. On the stopped part, for
$l=i,j$,
$
            norm(C_l)>=n^(-C), quad s_l<=2D_l/3+C ell.         quad (4)
$
Indeed set $c_l=norm(b_l)^2$, $h_l=b_l/c_l$
for each $l!=1$. They have polynomial bounds
and the $c_l$ have polynomial inverse bounds
by the site gaps. We have
$
               G_l=c_l (z-h_l) dot (z-h_l) .
$
If $norm(z-u b_i)$ is smaller than a sufficiently
small inverse power, then
$
   abs(1-u c_i)<=abs(G_i)+2 norm(b_i) norm(z-u b_i)
$
makes $z$ close to $h_i$. But $G_j (h_i)$ is
positive with polynomial inverse bound since
$norm(h_i-h_j)=norm(p_i-p_j)/sqrt(c_i c_j)$.
This is impossible. Interchanging the labels
and using the upper bound for $norm(W_l)$
gives (4).

Now stop the nonnegative harmonic functions
$2 D_l/3+C ell-s_l$. They are bounded, with
bounds allowed to depend on the two charges.
By (3) the probability of reaching either
lower wall through the stop is $o(1)$.
Indeed each initial value is $o(D_l)$ and
the value at the corresponding wall is
at least $D_l/2$ eventually.

#pagebreak()
= A single parameter for the other labels

We recall (10) through (12) of the #pw.
Take a real orthonormal frame about the
midpoint $h$ of $h_i,h_j$ with
$h_i=h+a e_3$, $h_j=h-a e_3$. Put
$
 z=h+sum_(l=1)^3 x_l e_l, quad t=x_1+ii x_2, quad t'=x_1-ii x_2 .
$
Then for $S_l=G_l/c_l$,
$
    x_3=frac(S_j-S_i,4a), quad
              t t'=-a^2-x_3^2+frac(S_i+S_j,2).
$
Since $a$ has a polynomial inverse bound,
$t,t'$ and their inverses are polynomially
bounded on this stopped motion.

For $l!=1,i,j$ put
$b=(h_l-h) dot (e_1+ii e_2)$. Substituting
$x_3=0,t'=-a^2/t$ incurs error at most
$n^C exp(-K)$ in $G_l$, giving
$
    A_l (t)=c_l lr((norm(h_l-h)^2-a^2
                            -overline(b)t+a^2 b/t)) .        quad (5)
$
The coefficient bounds and all root separations
of pages fifteen and sixteen of the #pw
apply to the quadratics $t A_l (t)$.
The augmented column condition transfers
under inversion by translating first,
exchanging the two scalar entries and
rescaling the finite columns by $1/c_l$,
with polynomial costs. In particular
$abs(b)$ has a polynomial inverse bound by
the triangle areas.

#pagebreak()
= Paying for the motion

More explicitly, the discriminant after
division by $c_l$ is
$
      (norm(h_l-h)^2-a^2)^2+4a^2 abs(b)^2 .
$
This and the bounds on the leading and constant
coefficients give polynomial bounds for roots
and inverse roots, with inverse polynomial
separation within a quadratic. Separation
between quadratics follows from (2)'s
four-contact exclusion, which uses only
the columns for bounded $z$, as in the #pw.
Indeed at one root, on the exact conic,
a very close root of another quadratic
would give four simultaneous small distances.

Use Theorem 1 with the two private roots in
each quadratic and the single shared pole
at zero. First take its fixed exponent large
enough for all these polynomial bounds and
separations. Then increase $C_0$ so the error
in (5) implies (1) wherever required. The
input variant there applies since simultaneous
sectors and squared bounding rays for actual
$G_l$ have only polynomially many words.
These are signs of $O(n)$ real affine tests in
$(z,u)$ with all faces included.

The two pair labels can be left free, costing
a constant in the number of packets, and
$v_1$ is fixed. Use Theorem 1 with a smaller
$epsilon$ and subtract the $o(1)$ chance
of the lower walls. This proves Theorem 2.

#pagebreak()
= Keeping one contribution

There is also a retention estimate for any
one label $l$, irrespective of the other
labels. Assume just the motion of page
eight. If
$
                    norm(W_l)>=e^(-a)
$
at launch with $a>=0$, then for every $b>a$
$
 pr lr([inf_"motion" norm(W_l)<=e^(-b)])
                           <=frac(a+C ell,b+C ell) .         quad ("R")
$
The infimum includes the endpoint. Indeed
$C ell-log norm(W_l)$ is nonnegative and
superharmonic by (2) and holomorphicity.
Stop at the threshold or exit. Equivalently
use a norm-one linear form attaining the
norm at launch and stop its modulus at the
threshold. Its logarithm is then bounded
and harmonic until this stop.

At every point retaining $norm(W_l)>e^(-b)$,
$
                   s_l>=2/3 (D_l-b-C ell)
$
by (2) and the polynomial bound for $C_l$.
Thus for $a+ell=o(D_l)$ one can take
$b=sqrt((a+ell)D_l)$ to keep both that
contribution and a depth of at least
$2D_l/3-o(D_l)$ through exit with probability
$1-o(1)$. A vanishing column does not require
an extra exception. For a bounded number of
labels with such launches, use the union
bound.

In the statement of Theorem 2, the depth
condition alone implies the launch bound on
each contribution with $a=o(D_l)$ by (4).
So (R) additionally gives control of their
norms in that theorem.

#pagebreak()
= A count with two exterior tests

Keep the hypotheses on sites and charges from
page eight. Consider any sets of distinct
real off-site equilibria
$
         sum_i q_i frac(x-p_i,norm(x-p_i)^3)=0, quad norm(x)<=n^A .
$
For positive charges the position bound follows
from the convex hull property. For each counted
$x$ take parameters and a set $S$ with
$
 n^(-A)<=R<=1, quad E/ell -> infinity, quad E<=n^A, \
 norm(x-p_i)>=n R quad (i in S), \
                      D_i>=E quad (i in.not S).               quad (6)
$
In particular $1 in S$. All data in the tests
can depend on $x$, with rates uniform over the
counted sets. In $norm(X-x)<=2R$ put
$
 Q_i (X)=(X-p_i) dot (X-p_i), quad
                 V_S (X)=sum_(i in S) q_i Q_i (X)^(-1/2) .
$
Here use the roots positive at $x$. They extend
throughout this complex ball by the binomial
series about $x$.

Fix $p>=1$. The two radii for testing are
$
                 R_0=R, quad R_1=R n^(-8p) .
$
Use an amplitude $a_j!=0$ for each, $j=0,1$,
and put
$
 U_j (y)=frac(V_S (x+R_j y)-V_S (x),a_j),
      quad log^+ frac(1,abs(a_j))=o(E).                       quad (7)
$
Use Euclidean norms in the tests. Gradients
of holomorphic functions use complex partials.

#pagebreak()
= Conditions on the modes

Use homogeneous harmonic polynomials
$P_j (y)$ of degrees $2<=m_j<=n^p$, with
$
                    m_0^2 ell=o(E), quad 0<tau<=n^(-40p), quad log(1/tau)=o(E).                          quad (8)
$
Use this tolerance $tau$ at both radii. On $norm(y)=1$ require
$
  max(abs(P_j),norm(grad P_j))<=n^p, \
  abs(U_j-P_j)+norm(grad U_j-grad P_j)<=tau^20 .          quad (9)
$
The $P_j$ can in particular be single Taylor
terms at these scales. The two degrees need
not be equal. Define
$
              J_j=grad P_j dot grad P_j .
$
On the unit sphere require the following.

+ For a complex linear form $L$ of norm one,
  $
  max(abs(P_0),abs(J_0))>=tau^8
                    quad "when" quad abs(L y)<=n^(-4p).     quad (10)
  $
+ Require $norm(grad P_1)>=tau$. Have a list
  of at most $n^(3p)$ unit vectors $d$ with
  $abs(d dot d)>=tau$. Require
  $
   max(abs(P_1),abs(J_1))<=tau^8 \
   ==> norm(y-e^(ii theta) d)<=tau^4
                  quad "for some" quad theta in RR, d
                         " on the list".                    quad (11)
  $

*Theorem 3.* Under (6) through (11) the count
is $exp(o(n))$ as an upper bound. No upper bound
on the $D_i$ is required. The result includes
singular equilibria and does not count them
with multiplicity.

#pagebreak()
= Checking the directions

Here is a sufficient test for the localization
in (11). Write $P=P_1$, $J=J_1$. At each unit
$y$ satisfying the smallness on the left in (11),
suppose the smaller singular value of the
derivative of $(P,J)$ is at least $tau$.
Require also that every projective common
zero has $abs(d dot d)>=tau$ on unit
representatives.

Indeed, in the complex ball of radius $n^(-2p)$
about $y$, the second derivatives of $(P,J)$
are bounded by $n^(8p)$. Use homogeneity and (9)
to bound their values on twice this ball by
$C n^(2p)$, then Cauchy. Restrict the derivative
at $y$ to the Hermitian orthogonal complement
of its kernel, with inverse norm at most $1/tau$.
Correct in this plane by that fixed inverse
times the negative residual. The resulting map
on the closed $tau^5$ ball in the plane
centered at $y$ is a contraction into itself.
The initial correction is at most $2 tau^7$
and the derivative of the map has norm at most
$C n^(8p) tau^4$. Normalize the resulting zero
to see the required proximity.

The projective zeros are isolated by the
rank condition and homogeneity. Bézout bounds
their number by $m_1 (2m_1-2)<=n^(3p)$.
This gives the desired list.

Applied to the outer pair, the same derivative
test suffices for (10) without the condition on
$d dot d$. Choose $L$ with
$abs(L d)>=2 n^(-4p)$ on that list. For a
uniform random unit row, the failure probability
at a single $d$ is $O(n^(-8p))$ by spherical
measure in complex dimension three.

#pagebreak()
= Green levels used in the proof

Suppose the count in Theorem 3 is at least
$exp(c n)$ along a subsequence, $c>0$ fixed.
Use the normalized polar curve, rows and
$Omega={norm(H)<r}$, $1<r<2$, of the #pa.
There is one marked point per physical
equilibrium, using
$
   z=frac(x-p_1,norm(x-p_1)^2),
                 quad v_i=frac(norm(x-p_i),norm(x-p_1)).
$
Take the sum $g$ of the positive Green functions
of $Omega$ with poles at all these marks,
including physical equilibria outside the
counted set. Use singularity $-log abs(t)$ in
a local parameter at a pole.

Take regular levels
$
 e^((j+1)c n/5)<F_j<2e^((j+1)c n/5), quad
         V^j={g>F_j}, quad j=0,1,2 .
$
By the #gc, on $overline(V^j)$ we have
$norm(H)<=2 exp(-F_j)$. At each level the
sum of exit measures from the marks gives
at most
$
                           (1+F_j)n^C                        quad (12)
$
to any packet. Also by Theorem 1 there we
can take one of the counted marks in a
component of $V^2$ of $z$ diameter at least
$n^(-C)$. Indeed all but at most
$(1+F_2)n^C$ marks lie in components with
an inverse polynomial lower bound on area
in one coordinate projection.

Fix this mark, its real position $x$ and
the corresponding component $B_j$ of $V^j$
for each of the three levels. Use the tests
at this one position throughout.

#pagebreak()
= How one launch suffices

We record the argument of the #gj in the
form we need. Take $j=0$ or $1$. At any
$Q in B_(j+1)$ take a closed $z$ ball about
$z(Q)$ of radius $rho=exp(-n^C)$, where
$C$ can be any sufficiently large fixed
constant. Prescribe the branches of all
$v_i$ with $s_i<=C' ell$ at $Q$, continuing
from $Q$ in this ball. They vary by less
than a hundredth of their moduli. Take
$C'$ sufficiently large for (2) and fixed
before $C$. Leave the others free. Denote
the part of $B_j$ meeting these requirements
in the ball by $W$.

Suppose throughout $W$ the chance to exit
$B_j$ in a common union of $M$ packets is at
least $p_*>0$. We claim
$
          F_(j+1)-F_j <= n^(C'') (1+F_j) M/p_* .             quad (13)
$
In particular this is impossible for
$M/p_*<=exp(c n/10)$.

Indeed let $theta$ be the exit probability
in $B_j$ for that union, divided by $p_*$.
It is harmonic and $theta>=1$ on $W$.
The sum over the marks $P in B_j$ satisfies
$
                     sum_P theta(P)<=(1+F_j)n^C M/p_*
$
by (12), adjusting the polynomial bound.
The list can depend on the entire configuration
and on $Q$.

#pagebreak()
= Radial averaging

For $Q' in W$ within half the radius in $z$,
$
    G_(B_j) (P,Q')<=log frac(R',norm(z(P)-z(Q'))) ,
$
with $R'$ a polynomial bigger than twice the
diameter bound in (2). For distinct projections
use a norm-one linear form attaining that
displacement and Green comparison with the
logarithm of its reciprocal times $R'$. For
equal projections the bound is infinite.
On the complement of $W$ improve this to
$
          G_(B_j) (P,Q')<=theta(P) log(2R'/rho) .
$
Indeed the relative boundary lies over the sphere
since the prescribed branches cannot change
over the interior. Use comparison with the
preceding estimate there and nonnegative
lower boundary limits of $theta$ at the outer
boundary.

Every $0<t<rho/2$ occurs as
$norm(z(Q')-z(Q))$ with $Q' in B_(j+1) inter W$.
Use a path in $B_(j+1)$ until its first hit of
that radius, possible by the diameter of $B_2$.
By symmetry the sum of these Green kernels
over the marks in $B_j$ is $g(Q')-F_j$.
It exceeds $F_(j+1)-F_j$. On marks in $W$ use
the first estimate multiplied by $theta(P)$,
and replace the distance in its denominator
by
$
               abs(t-norm(z(P)-z(Q))) .
$
Its mean logarithmic cost over this interval
of $t$ is at most $log(12 R'/rho)$, by integrating
the logarithm on a centered interval of equal
length. This and the bound for the complement
give (13).

#pagebreak()
= The potential on a whole component

Write
$
        U=sum_i q_i/v_i, quad cal(B)=u U^2 .
$
With $H=(H_1,H_2)$ in three-entry blocks,
(11) of the #po is
$
        dif cal(B)=2 U (H_1-2 z times H_2) dot dif z .
$
We have $abs(U)<=n^C$ by (2). We show that
on $overline(B_1)$ the oscillation of
$cal(B)$ is at most $exp(-n^(A+2))$.
Use a regular value $r'$ between
$exp(-2 n^(A+3))$ and $exp(-n^(A+3))$.
Our closed set lies in one component of
$norm(H)<r'$.

The total length in $z$ of this field level
is at most $exp(C n log n)$. Here are details.
The curve away from $H=0$ is smooth and is
given on the open distance graph by two
complex linear tests on $H$. In $z,v$ all
its equations, clearing denominators, have
degrees $O(n)$ and there are $O(n)$ variables.
On its product with the complex conjugate
curve impose
$
 H(z,v) dot overline(H)(z',v')=(r')^2
$
where the bar conjugates coefficients. Impose
also one real coordinate of $z$ equal to a
fixed real level, using the corresponding
complex linear expression in $z,z'$.
The prime on the point coordinates denotes
the second copy.

#pagebreak()
= Variation on the boundary

Each transverse real intersection gives
an isolated complex solution. In fact the
real tangent plane of the fixed locus of
conjugation exchanging the two factors
complexifies to the full complex tangent
plane. On the real plane the two tests
have independent real differentials by
regularity and transversality. This gives
the complex independence as well.

The affine Bézout bound for the isolated
solutions is $exp(O(n log n))$ after clearing
denominators. Extra components do not
contribute to this count. Integrate the
number of intersections over real levels
for each of the six coordinates, using
regular levels almost everywhere. The ranges
are polynomially bounded by (2). Summing
the variations proves the length estimate.

So the total boundary variation of $cal(B)$
in the chosen component costs at most
$
                  r' n^C exp(C n log n) .
$
This bound also controls the range of its real
part throughout the component. If the function
is nonconstant its image is open and bounded.
For any real part in that image go vertically
to the boundary of the image. The limiting
point is attained on the boundary of the
component by compactness and openness.
Thus the projected real interval is covered
by projections of the boundary images, with
length bounded by the total variation. Use
the same argument for the imaginary part.
This proves the oscillation bound, including
the immediate constant case.

#pagebreak()
= Ordinary positions

In $B_1$ consider paths from the fixed mark
over $x$, as long as
$
          X=p_1+z/u, quad norm(X-x)<=R .
$
We have $u!=0$ initially and cannot approach
zero before leaving the ball, since
$norm(z/u)>=1/sqrt(abs(u))$. In this chart
$u=1/Q_1 (X)$ and $z=(X-p_1)/Q_1 (X)$.
All changes of coordinates and their first
derivatives have polynomial bounds by (6).
Let $r_1$ be the physical root of $Q_1$,
continued on the ball, and put $r_i=r_1 v_i$.
Then $r_i^2=Q_i$. The roots for $S$ are the
branches in $V_S$. The full potential $V$
and field $F$ are
$
   V=sum_i q_i/r_i, quad V^2=cal(B), \
   F=sum_i frac(q_i (X-p_i),r_i^3)=H_1/r_1 .
$
Thus $norm(F)<= n^C exp(-F_1)$. Also
$abs(V-V(x))<=3exp(-n^(A+2)/2)$.
Indeed $abs(V^2-V(x)^2)$ is small by page
twenty. The values lie in two disks about
$plus.minus V(x)$ of radius $exp(-n^(A+2)/2)$.
Use continuity, including when the disks meet.

For omitted labels $l in.not S$, (2) gives
$
 abs(q_l/r_l)<=n^C e^(-D_l/2),
   quad abs(V_S (X)-V_S (x))<=e^(-E/3) .                    quad (14)
$
The last bound includes the omissions at
both positions.

#pagebreak()
= Excluding two active labels

Put
$
 M_0= (1+m_0^2)ell+log(1/tau)+sum_(j=0)^1 log^+ frac(1,abs(a_j)), \
                          J=sqrt(E M_0) .
$
Then $M_0=o(J)$ and $J=o(E)$. For $l in.not S$
call the label active when
$
           norm(frac(q_l (X-p_l),r_l^3))>=e^(-100J) .        quad (15)
$
We claim there cannot be two active labels at
any point $Q$ of these paths. This does not
require a fixed polynomial upper bound on
the log depths of the active charges.

Write $d_l=X-p_l$. Any active label satisfies
$
       s_l>=2D_l/3-C J, quad abs(Q_l)<=e^(-E/2) .             quad (16)
$
Indeed all positions are polynomially bounded
and $abs(r_1)$ and its reciprocal have polynomial
bounds. Suppose two labels are active at $Q$.
Put aside all labels with $s_l>C'ell$ there
as in page eighteen. There are two or three
of them. The others use prescribed branches
in $W$ for $j=0$. All the put-aside labels
have small $abs(Q_l)$ by taking $C'$ large
relative to the geometric bounds. This remains
true on the $z$ ball used to define $W$, where
we use the same ordinary position coordinates.

#pagebreak()
= Stability for the two labels

The bilinear Gram matrix of the put-aside
$d_l$ has polynomially bounded inverse on
this ball. Indeed the diagonal is arbitrarily
small in inverse polynomial units by taking
$C'$ large. Off the diagonal the entries are
$
        -norm(p_l-p_k)^2/2+(Q_l+Q_k)/2 .
$
With the small terms removed the determinant
is the negative square of one off-diagonal
entry or twice the product of all three.
The site gaps prove the assertion. In
particular every one of these $d_l$ has
norm at least an inverse polynomial.

In $W$ solve linearly for the coefficients
$q_l/r_l^3$ of these columns. Use as right
hand side $F$ minus all the other contributions,
with left inverse given by the Gram inverse
times the transpose of the column matrix.
The other contributions and this left
inverse have polynomial bounds on values and
first derivatives throughout the ball by
the prescribed branches. The full field
in $W$ has norm at most $n^C exp(-F_0)$.
Thus the coefficients change by at most
$n^C (rho+exp(-F_0))$. This is negligible
relative to (15) for the small radius on
page eighteen. In particular (3) holds on
all of $W$ at the original pair.

There are only constantly many input packets
needed there, since just three signs at most
are free. Theorem 2 for exit from $B_0$,
with $epsilon=c/40$, contradicts (13) at
$j=0$. This proves the exclusion.

#pagebreak()
= A small bilinear square

Let $F_S=-grad_X V_S$. We show on the part of
the path region with $norm(X-x)<=R/2$ that
$
                 abs(F_S dot F_S)<=e^(-8J).                  quad (17)
$
If no label is active, the smallness of
$F$ and (15) suffice. If just one is active,
say $l$, then
$
       norm(F_S+q_l d_l/r_l^3)<=e^(-99J).
$
When $norm(d_l)>=e^(-10J)$ we get
$abs(q_l/r_l^3)<=e^(11J)$ from the polynomial
bound on $F_S$. Squaring bilinearly, the
active term alone contributes at most
$e^(22 J) abs(Q_l)$, and (16) proves (17).

There is an extra check very close to a site.
If $norm(d_l)<e^(-10J)$ when the label is
active, move to the first sphere
$norm(d_l)=e^(-10J)$ within $B_1$. For this
argument we use (17) only up to radius $R/2$
in the path region. Hence this small motion
remains in the original ball and its branches
on $S$ persist. The sphere can be reached
since $B_1$ is path connected and has inverse
polynomial diameter in $z$, whereas the whole
tiny ball has exponentially small $z$ diameter.
At the sphere the bound already proved
applies, with slack, since no other site can
be this close. The first derivatives of
$F_S dot F_S$ in the spatial ball are bounded
by a polynomial. The resulting change is at
most $n^C e^(-10J)$, sufficient for (17).

#pagebreak()
= Reaching a shell

Consider a point of a path as above with
$
       X=x+R_1 y, quad y=s w, quad norm(w)=1, \
                      1-1/(2 m_1)<=s<=1 .
$
By (7), (14) and (17),
$
   abs(U_1 (y))<=e^(-E/4), quad
       abs(grad U_1 (y) dot grad U_1 (y))<=e^(-7J).          quad (18)
$
By the maximum principle (9) extends to
the whole unit ball for the errors in values
and in first derivatives. The error in the
bilinear square is at most $C n^p tau^20$.
The factors $s^(m_1)$ and $s^(2m_1-2)$ in
the two homogeneous tests are bounded below
by absolute positive constants. Hence
$
            max(abs(P_1 (w)),abs(J_1 (w)))<=tau^8.
$
Moreover
$
         norm(grad U_1 (y))>=tau/3 .
$
This follows from the gradient lower bound
and $s^(m_1-1)>=1/2$. Thus
$norm(F_S (X))>=abs(a_1) tau/(3 R_1)$.
At least one label must be active by the
full field bound, (15) and $M_0=o(J)$.

By (11) write
$
        y=t d+O(tau^4), quad abs(t)=s
$
with $d$ on the fixed list. We emphasize
that this list depends on the exterior
test only. An active label may vary from
point to point.

#pagebreak()
= Avoiding every possible contact

For an active label put $a=(p_l-x)/R_1$.
Then $norm(a)<=4$ by (16), since for larger
real $a$ we have
$
   abs((y-a) dot (y-a))>= norm(a)^2-2 norm(a)-1 .
$
Consequently
$
    abs(t^2 d dot d-2t d dot a+norm(a)^2)<=C tau^4
$
by (16), since $R_1$ has a polynomial
inverse bound. The leading coefficient has
modulus at least $tau$. Thus $t$ lies
within $tau$ of one of two complex
roots. The same distance bound holds
between their moduli.

Over all labels and directions this removes
length at most $4 n^(1+3p) tau$ from the
interval of radii on page twenty-six.
The interval has length at least
$1/(2 n^p)$. Choose a remaining radius in
its interior. No path from our mark in
$B_1$ can cross this sphere. We conclude
on $overline(B_1)$ that
$
              X=p_1+z/u, quad norm(X-x)<=R_1 .               quad (19)
$
Indeed any path leaving the ordinary chart
would also first cross the sphere. The roots
on $S$ are the prescribed ones throughout,
and (14) and (17) persist on the closure.

This is why the second scalar equation is
useful. After imposing it, the site test
on a whole shell has become a finite list of
quadratic tests. Their locations and mutual
separations cost nothing in the argument.

#pagebreak()
= An outer polynomial pair

Put $y=(X-x)/R$ for the rest of the proof.
Use a polynomial truncation $P$ of $U_0$
at total degree $N=ceil(n^(A+2))$. Then
$
      abs(P-U_0)+norm(grad P-grad U_0)<=e^(-20E)
                     quad "for" norm(y)<=1 .
$
Indeed (6) gives a polynomial bound for
$V_S$ on the ball of radius $4R$, and
$abs(a_0)^(-1)<=exp(o(E))$. Use radial
Cauchy estimates on the ball of radius
two in $y$ to sum the tail there, then
Cauchy again for the derivatives.

Define the polynomial map
$
               T(y)=(P(y),grad P(y) dot grad P(y)).
$
Its degree is polynomial in $n$. On the
motion (19), (14) and (17) give
$
                        norm(T(y))<=e^(-6J) .                quad (20)
$
On the unit sphere (9) gives
$
             norm(T-(P_0,J_0))<=C n^p tau^20 .
$
In particular the straight homotopy to
the homogeneous pair stays of norm at
least $tau^8/2$ on the portion with
$abs(L y)<=n^(-4p)$.

Choose a unitary completion of $L$ with
the other two coordinates denoted by $b$.
Use as third coordinate
$
                           t=4n^(4p) L y .
$
Thus for $abs(t)<=3$ the relevant boundary
in each fiber is included in this portion
of the unit sphere.

#pagebreak()
= Local degree for every fiber

Over $abs(t)<=3$ take the $b$ coordinates
with $norm(y)<1$. In every such fiber the
map $tau^(-10) T$ over the open unit bidisk
is finite proper of degree
$
                         M=m_0 (2m_0-2).                    quad (21)
$
Indeed all the homotopies above, also
allowing $t$ to vary continuously to zero,
keep the target away from the image of the
boundary. Compact target subsets therefore
have compact preimages. The fibers are
finite since compact analytic subsets of
affine space are finite. The complex local
degrees are positive. Conservation of the
total degree reduces to the homogeneous pair
at $t=0$, with zero as target. The radial
rescalings to identify the varying balls
preserve orientation. At $t=0$ the two
homogeneous polynomials have no common
projective direction by (10). Their only
affine intersection is zero with multiplicity
(21), by Bézout in the projective completion
of that affine plane.

Use the multiset of these $M$ roots at zero
as the model for the #dp. Both the cover
and the boundary margin extend to a
neighborhood of the closed $t$ disk. Indeed
the same argument allows $abs(t)<4$.
The curve pieces come from algebraic curves
of polynomial total degree by Bézout. The
zero set is locally a complete intersection
of dimension one by the finite fibers and
the two equations. Thus higher dimensional
components elsewhere introduce no branches
here. One may equivalently intersect on
the complement of the common hypersurface
factors, which cannot meet this open part.

#pagebreak()
= Using distance priority

On normalized components take the generic
intersection weights and the local covering
degrees. These give the exact multisets above.
On an ordinary fiber this follows by taking
small disjoint balls about its points and
using conservation of intersection number
under small changes of the parameter.
The same argument gives continuity with
multiplicity at the exceptional fibers.
There is no need for reduced equations.

The actual data in (19) have $norm(b)<=1$,
$abs(t)<=1$ and, by (20),
$
                      norm(tau^(-10) T)<=e^(-2J) .
$
Apply the bounded chart example at the end
of the #dp with budget $J$, transverse
coordinate $b$ and the degree in (21).
The whole model has norm at most one in
each fiber, and $M ell=o(J)$. The proper
maps just constructed supply the hypothesis
for the logarithmic profile at the actual
points. Distances in that profile may use
the maximum norm, as there. The fiber
domains are contained in the Euclidean
unit ball, hence also in the required
maximum norm box.

As the sign data use $r_i$ with exact squares
$
                     Q_i (x+R y).
$
These are quadratic in $(b,t)$ and polynomially
bounded on the enlarged box. They have
polynomially many sector words by the
real polynomial sign bound in fixed
dimension. At most three actual squares
can be smaller than an inverse polynomial
by (2) and $abs(r_1)>=n^(-C)$. All bounds
in the #dp can thus use one fixed exponent
chosen sufficiently large.

#pagebreak()
= Finishing the count

Apply the sign test on $overline(B_1)$ with
input directions the positive real axis
for $r_i$. Leave free the at most three
small labels of page eighteen at the fixed
mark. Throughout its $W$ for $j=1$, the
remaining $r_i$ are within the angular
input windows by the choice of branches
and the small variation of $r_1$.

We obtain a continuous subharmonic function
between zero and one, at least $exp(-o(n))$
on $W$, whose positive set lies in at most
$exp(o(n))$ output packets in the $r_i$.
For each one we can use at most a constant
number of ordinary packets in the $v_i$.
Split the phase of $r_1$ into sixteen sectors
and subtract its sector midpoint from each
prescribed phase, using $v_i=r_i/r_1$.
The remaining error at a prescribed phase
is at most $pi/5+pi/16<pi/2$. Record the
up to three free signs by four half-planes
apiece.

Consequently by submean the exit in (13) at
$j=1$ meets these packets with probability
at least $exp(-o(n))$ throughout $W$. This
is the required contradiction and proves
Theorem 3.

All uses of the large levels were at the
original strengths. The argument tolerates
different polynomials and lists of directions
at different real starts, even if no global
family of such lists has been chosen. The
single launch comparison on pages eighteen
and nineteen is essential for this freedom.

#pagebreak()
= A positive example

Here is a check of the assumptions with a
concentrated population of weak sites. Use
six sites $plus.minus d_l e_l$, $l=1,2,3$, on
the real coordinate axes, with
$
     (d_1,d_2,d_3)=(1/3,1/2,2/3), quad
     (lambda_1,lambda_2,lambda_3)=(1,2,-3).
$
At both sites of a pair use charge
$(4+lambda_l)d_l^3/C$, with $C$ chosen
for maximum one. The lifted columns have the
required independence. No three sites are
collinear. Four with just one opposite pair
are affinely independent, and two opposite
pairs cannot be concyclic by the different
radii.

In the cube $[n^(-1200),2n^(-1200)]^3$
choose $n-6$ more sites on the grid of step
$n^(-1220)$, each with charge $exp(-n^2)$.
To choose each in turn, avoid the span of
any three earlier columns, including the
option of infinity. Each prohibition is
contained in the zero set of a nonzero
polynomial of degree at most two in the
new point. Indeed the lifted points span
the five-dimensional ambient space. The
grid bound of twice the square of the number
of coordinate choices per polynomial, by
univariate root counting and induction,
leaves points available. Four-column minors
have common denominator dividing
$(36 n^2440)^4$, so we can use $A=12000$
by bounded column norms and the nonvanishing
minor at each quartet.

#pagebreak()
= The two tests in the example

Take $S$ the six sites, $p=1$, $E=n$ and
$tau=n^(-40)$, $R=n^(-1000)$. At zero the potential of $S$
has zero linear part and quadratic part
$
                 frac(3,C) P(y), quad
                     P(y)=sum_l lambda_l y_l^2 .
$
Indeed each pair contributes
$(4+lambda_l)(3y_l^2-y dot y)/C$ at this
order. The real field therefore has invertible
derivative there. After adding the weak sites
there is still a real zero $x$ within
$exp(-n^2/2)$ of zero. On this tiny real ball
the added field and first derivatives are
bounded by $exp(-n^2)$ times a polynomial.
Iteration with the fixed inverse derivative
of the six-site field maps the closed ball
strictly into itself and contracts there.

Take $P_0=P_1=P$ and $a_j=3 R_j^2/C$.
Taylor expansion with uniformly bounded
third derivatives gives the errors in (9)
bounded by a constant times
$R_j+norm(x)/R_j$. Conditions (6) through
(8) hold. The gradient lower bound is
immediate. The common projective zeros
of $P,grad P dot grad P$ have all three
coordinates nonzero since every pair of
columns $(lambda_l,lambda_l^2)$ is independent.
The two gradients there are independent.
No such direction is null by the Vandermonde
determinant using also the row of ones.
Compactness and page sixteen verify both tests.

This example illustrates the freedom in
placing the omitted sites. Its local real
root is simple and also amenable to the
#gj. It does not require the growing orders
allowed by (8).

#pagebreak()
= Scope of the two tests

The argument separates two questions.

+ At the smaller radius, could a field with
  very small bilinear square still balance
  one active weak charge? The condition on
  directions in (11), together with a gradient
  lower bound, gives one sphere where this is
  impossible.
+ At the larger radius we only need the local
  degree and boundary estimates for an
  approximation to the two scalar equations.
  Here the gradient need not have a lower
  bound on the entire sphere. The degree in
  (21) accounts for the square on $m_0$ in
  (8). The #sl instead uses a small distance
  to supply one equation of bounded degree
  throughout its chart.

For instance the outer term in (9), (10)
can be replaced by *any* polynomial pair
of polynomial degree which is within
$tau^20$ of $(U_0,grad U_0 dot grad U_0)$
on the outer unit sphere. Require its norm
to be at least $tau^8$ on the portion
in (10), and require its intersection number
inside the central plane ball, at target zero,
to be positive and $o(J/ell)$. Here one may
choose $J=o(E)$ with $J/ell$ tending to infinity
and the costs in (7) and $log(1/tau)$ of
order $o(J)$.
The same proofs use that $J$, with the outer
homotopy on page twenty-eight going to this
pair instead. At the last step of (21) use
the indicated intersection number.

No general existence of the exterior tests
has been established. In particular one nonnegligible
multipole somewhere in the expansion does
not give either of the transversality estimates
used here.
