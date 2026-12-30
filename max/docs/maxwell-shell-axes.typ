#set document(title: "Real chords and complex null lines in Coulomb motion")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14.1pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let pr = link("maxwell-pair-rank.typ")[independent pair theorem]
#let rq = link("maxwell-radial-quantiles.typ")[radial excursion estimate]
#let ap = link("maxwell-active-pivot.typ")[one active charge argument]
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let card = math.op("card")
#let diam = math.op("diam")
#let dist = math.op("dist")
#let ii = math.upright("i")

= What directions can a large component take?

Use arbitrary signed Coulomb charges at real
sites in three dimensions, with inverse
polynomial margins on four site columns.
Suppose a high Green component reaches almost
the scale of the motion available at a lower
level. Center at a real point.

*Result.* There is a radial shell, spanning a
polynomial factor, in which each connected
passage follows one complex null line up to
inverse polynomial relative error. Only
boundedly many lines are needed. Each comes
from a real axis such that a positive fraction
of *all* site pairs have chord parallel to
the axis to inverse polynomial accuracy.
A positive fraction of all sites fit in a
thin cylinder in this direction.

Use the sites in the same coordinates as
the motion. These can be inverted sites. For
positive charges the scale can instead be
tied to the distances of polynomially strong
charges in ordinary coordinates.

The argument uses the #pr on a whole connected
set. There is no activity test or upper bound
on log strength depths. Unlike the #rq we need
a comparison of scales across levels. All
results here are on paper.

#pagebreak()
= Setting and levels

Use the setup on pages nine and ten of the
#pr. Take distinct real sites $p_i$ in the
unit ball and nonzero complex strengths with
$abs(q_1)=max_i abs(q_i)=1$. Every four distinct
columns among
$
                   (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $n^(-A)$,
with $A>=1$ fixed. Put
$
 b_i=p_i-p_1, quad u=z dot z, quad
 G_i=1-2 b_i dot z+norm(b_i)^2 u=v_i^2!=0, \
 H=sum_i frac(q_i (z-u b_i,z times b_i),v_i^3) .
$
Use Hermitian norms and bilinear products.
Use $g$ for the sum of positive Green functions
with unit logarithmic poles at the physical
marks on the normalized polar curve of the #pa.
The outer boundary in that construction has
$norm(H)$ at a regular value between one and
two. The marks over real equilibria $x$ have
positive roots at $z=(x-p_1)/norm(x-p_1)^2$.

Take regular levels
$
 F'>F>0, quad frac(F'-F,1+F)>=e^(c n)                         quad (1)
$
with $c>0$ fixed. Let $V$ be a component of
${g>F}$. In $V$ take a connected set
$S subset {g>=F'}$ with
$
                   diam z(S)>=exp(-n^m)                      quad (2)
$
for some fixed $m>=1$. It suffices that (2)
hold on the part where we use our chart.
All constants below are for sufficiently
large $n$.

#pagebreak()
= Two position charts

Use a real center $p$ and radius $R>0$, with
$norm(p),R,1/R$ polynomially bounded. Write
$X$ for position relative to $p$. In the
inverted chart drop label one and use
$
 y_i=frac(b_i,norm(b_i)^2), quad k_i=norm(b_i)^2, \
 U=1, quad Z=z-p, quad T=Z dot Z .
$
In the ordinary chart retain all labels and
use
$
 y_i=p_i, quad k_i=1, quad U=u, quad Z=z+u(p_1-p), \
           T=1+2 z dot (p_1-p)+u norm(p_1-p)^2 .
$
In either chart set $d_i=y_i-p$. We have
$
 L_i=frac(G_i,k_i)=T-2 Z dot d_i+U norm(d_i)^2, \
             Z dot Z=U T, quad X=Z/U                        quad (3)
$
where $X$ is used only at $U!=0$. In particular
$L_i=U (X-d_i) dot (X-d_i)$ there. The sites
$y_i$, gaps and reciprocal gaps have polynomial
upper bounds by the column condition and the
distance formula for inversion.

Take real harmonic $h$ on $V$, continuous on
the closure. Require
$
 e^(-h)<=n^B, quad
 e^(-h) (abs(U)+norm(Z)/R)<=n^(o(1)) quad "on" V, \
 abs(U)>=n^(-B), quad e^(h)<=n^(o(1)) abs(U)
                                             quad "on" S.   quad (4)
$
Fix $B>=1$ large enough also for the bounds on
$p,R,1/R$. For instance in the inverted chart
take $h=0$ when $norm(z-p)<=R$ on $V$.

#pagebreak()
= A shell of directions

There exist constants $gamma,eta>0$ and $K$
depending only on $A,B,c$ with the following
property. Use real unit vectors $v$ up to sign,
with distance $min norm(v plus.minus v')$,
and complex lines through zero, with distance
the operator norm of the difference of their
orthogonal projections.

*Theorem.* Under (1) through (4) one can choose
$
       gamma<=a<b<=2 gamma, quad b-a>=eta                   quad (5)
$
and at most $K$ complex null lines such that
each connected subset of
$
        {Q in S: R n^(-b)<=norm(X(Q))<=R n^(-a)}             quad (6)
$
lies within distance $n^(-eta)$ of one fixed
line in the direction variable $[X(Q)]$.
A null line is spanned by $e+ii f$ for an
orthonormal real pair $e,f$. For every listed
line the real axis $v=e times f$ satisfies

+ at least $eta n^2$ distinct unordered pairs
  with both $norm(d_i),norm(d_j)<=R n^(-b-eta)$
  have chord direction $[d_i-d_j]$ within
  $n^(-eta)$ of $v$,
+ at least $eta n$ sites in that ball lie in
  a cylinder of radius $R n^(-b-2eta)$ parallel
  to $v$.

Only lines needed for (6) are listed. If
$X(S)$ meets both zero and radius $R n^(-gamma)$,
(6) is nonempty. For a continuous path between
them take the portion from its last inner hit
before the first outer hit. It stays near one
line across the entire shell.

#pagebreak()
= Applying the pair test

Write $r=norm(X(Q))$, $r_i=norm(d_i)$ and
$D=max(r_i,r_j)$ for a pair. Theorem 3 of
the #pr with $J=abs(U)$ applies to $S$.
Indeed $U$ is a polynomial of degree at most
two in polynomially bounded $z$, hence $J$
has polynomial size and Lipschitz bound.
The lower bound in (4) applies on $S$.
Also $h(Q)-min h<=C log n$ there by (4).
Here and below constants may depend on
$A,B,c$.

Consequently for a fixed $0<sigma<1$ and
at least $sigma n^2$ pairs at each $Q in S$,
$
 abs((X-d_i) dot (X-d_i))+abs((X-d_j) dot (X-d_j))
       <=n^(-sigma)(R+D) norm(d_i-d_j) .                    quad (7)
$
To see this divide both inequalities (12)
there by the respective $k_i,k_j$. For the
infimum in each direction use the multiple
giving the difference $L_i-L_j$. By (3),
$
 e^(-h) abs(L_i-L_j)
       <= 2 n^(o(1))(R+D) norm(d_i-d_j) .
$
Now use $abs(L_i (Q))=J abs((X-d_i) dot (X-d_i))$,
and likewise at $j$. Take $sigma$ smaller
than a quarter of the constant $delta$ there,
removing the pairs at label one if necessary.
This proves (7).

At a launch with $X=0$, (7) already gives
$D<=4n^(-sigma) R$, since the sites are
real and $D>0$. At complex launches the
left side can instead be small by cancellation.

#pagebreak()
= Choosing the radial gap

Set $gamma=sigma/10$ and choose a fixed
integer $l>4/sigma$. Put $s=gamma/(5l)$.
Use disjoint intervals
$
     [a-s,b+s] subset [gamma,2gamma],
     quad b-a=2s
$
in the exponent of $R/r_i$, to base $n$.
There is room for $l$ intervals, for example
starting at $gamma+5 j s$, $0<=j<l$.
Choose one with fewer than $sigma n/4$
site exponents. A site at the center has
infinite exponent. At most $sigma n^2/4$
pairs are incident to these discarded sites.

Consider any $Q$ in (6). On a remaining
pair either $D<=R n^(-b-s)$ or
$D>=R n^(-a+s)>=n^s r$. In the latter case
the term for the farther site on the left
of (7) has modulus at least
$
              D^2-2 D r-r^2>=D^2/2 .
$
Thus $D<=4n^(-sigma)(R+D)$ and
$D<=8 n^(-sigma) R$, impossible as
$a<=2 gamma$. For every $Q$ in the shell
there are therefore at least $sigma n^2/2$
pairs in (7) with
$
               D<=R n^(-b-s)<=n^(-s) r .                    quad (8)
$
The scale interval is independent of the
launch, although the pairs can change.
Both (7) and the restriction to *real* sites
are used to eliminate the far sites.

#pagebreak()
= A real normal

Set $Y=X/r$ at a launch in the shell.
Take a pair as in (7), (8) and write
$v=(d_i-d_j)/norm(d_i-d_j)$. We claim
$
              abs(Y dot Y)+abs(Y dot v)<=C n^(-s) .          quad (9)
$
Indeed one term and the difference in (7)
respectively give
$
 r^2 abs(Y dot Y) &<=2 n^(-sigma)(R+D) D
                                     +2r D+D^2 , \
 2r abs(Y dot v) &<=n^(-sigma)(R+D)+2D .
$
In the second line we have divided by the
actual chord length, which may be very
small. Since $R/r<=n^b$ and $b<=sigma/5$,
(8) proves (9).

Write $Y=P+ii Q'$ for real vectors.
The first part of (9) and $norm(Y)=1$ give
$
 norm(P)^2,norm(Q')^2=1/2+O(n^(-s)), \
                         P dot Q'=O(n^(-s)).
$
Thus the ordered Gram-Schmidt pair $e,f$
of $P,Q'$ is well defined and
$
  norm(Y-(e+ii f)/sqrt(2))<=C n^(-s).
$
The second part of (9) now gives
$
                 min norm(v plus.minus e times f)<=C n^(-s) . quad (10)
$
In fact the two components of $v$ in
$e,f$ are $O(n^(-s))$ and $v$ is real.
The normal $e times f$ is the same for
all the pairs at this launch.

#pagebreak()
= A bounded list of lines

Use the unit real normals $e times f$ from
page seven, identified up to sign. Select a
maximal list in this set separated by more
than $3C n^(-s)$, with $C$ from (10).
Each normal accounts for at least $sigma n^2/2$
chords and these collections are disjoint by
(10). Thus the list has size at most $2/sigma$,
and can be selected greedily.

For each selected axis $v$ take both null lines
normal to it. For an orthonormal basis $e',f'$
of the real plane perpendicular to $v$ these
are the spans of $e' plus.minus ii f'$. Rotating
the basis preserves the pair. Every $[X]$
in (6) is within $C' n^(-s)$ of a listed line.
Indeed first use page seven and then rotate
the launch normal to a signed representative
of the selected normal by angle $O(n^(-s))$.
The corresponding rank one projections change
by at most twice the operator norm distance
of that rotation from the identity.

In a union of $k$ closed metric balls of
radius $t$, each connected subset lies within
$2 k t$ of one center. Partition the balls
by chains of intersections and use the triangle
inequality. Apply this to the list just obtained
and the continuous direction variable. Remove
unused lines if desired.

Finally for each selected normal some site
is incident to at least $sigma n$ of its
chords by averaging. All those other endpoints
are within $2C R n^(-b-2s)$ of the parallel
line through this site by (8), (10).
Choose $0<eta<min(s/2,sigma/2)$ to absorb
all constants. This proves the theorem.

#pagebreak()
= A restriction on the growth of components

Suppose that for every fixed $epsilon>0$
$
  max_v card {i<j:dist([y_i-y_j],v)<=n^(-epsilon)}
                                                  =o(n^2) . quad (11)
$
Here $v$ ranges over real axes. This holds
for example if the empirical probabilities
of chord directions converge weakly to an
atomless measure. Indeed along any violating
subsequence take a limit of the centers and
use the upper bound on closed balls at every
fixed radius about the limit. It suffices
in (11) to use pairs in the ball of radius
$R n^(-gamma)$ at $p$, by the theorem.

If $X(S)$ contains zero then
$
                  sup_S norm(X)<=R n^(-gamma) .              quad (12)
$
Otherwise (6) is nonempty by connectedness,
contradicting (11) with $epsilon=eta$.

For instance in the inverted chart let $P$
be a mark in $V$, $p=z(P)$, and
$
                 R=max_(overline(V)) norm(z-p) .
$
Assume $R>=n^(-B)$ and increase $B$ if needed
for the other bounds on page three. Under
(11) on the inverse sites the component of
${g>F'}$ containing this mark lies in the
closed ball in (12). Indeed if (2) fails for
$m=1$, the conclusion holds directly. This
bounds the ratio of the two radii by a fixed
negative power of $n$. It does not rule out
such a loss at each of finitely many levels.

#pagebreak()
= Application to positive charges

Suppose the charges are positive and at
least $exp(c_0 n)$ physical equilibria occur,
for fixed $c_0>0$. As in Theorem 3 of the
#ap take $c=c_0/5$ and regular $F,F'$ between
$exp(c n),exp(3c n)$ respectively and twice
these values. Use the subsequence, physical
equilibrium $x$ and upper component $B_1$
there. One can also require $x$ to belong to
any specified subset of at least $exp(c_0 n)$
equilibria, retaining all marks in $g$.

In ordinary position center at $p=x$ and set
$
 h_j=min(1,min_(i:q_i>=n^(-j)) norm(x-p_i)), \
 gamma_*=sup_(j>=1) lim_(n->infinity) frac(log(1/h_j),log n),
                   quad rho=n^(-gamma_*)                    quad (13)
$
where $j$ is an integer. These limits exist
on the subsequence and $gamma_*$ is finite.
The radius in the theorem can be taken to
be $R=rho$.

More precisely, either the shell conclusion
holds on a path in $B_1$ from the mark out
to radius $rho n^(-gamma)$ or
$
     u!=0, quad norm(p_1+z/u-x)<rho n^(-gamma)
                                    quad "on" B_1 .           quad (14)
$
In particular (11) on the ordinary sites
forces (14). Even in the first alternative
all the chords selected by the theorem are
between charges weaker than every fixed
inverse power, by (13) and $b>=gamma$.

#pagebreak()
= Verifying the ordinary chart

Use (24), (25) of the #ap. The harmonic
function $h$ constructed there on the outer
region satisfies, with $R=rho$,
$
 h>=log norm(lr((U,Z/R,T/R^2)))-o(log n), \
 h<=log abs(u)+o(log n)
       quad "when" quad u!=0, quad norm(X)<=rho .
$
The norm in the first line has an absolute
positive lower bound. The inverse translation
and scaling to $(u,z,1)$ have bounded operator
norm since $norm(p),norm(p_1),rho<=1$.
It follows that (4) holds on the full lower
component and on any upper path in the stated
ordinary ball. At the latter points use also
$
            1/u=(X+x-p_1) dot (X+x-p_1)
$
so $abs(u)>=1/9$.

If (14) fails, take a path from the mark in
the connected open component $B_1$ to a point
of failure. It reaches the stated radius before
any zero of $u$, by this last lower bound.
Take $S$ to be the path up to the first such
radius. Its $z$ diameter is inverse polynomial
or larger, since $u$ is bounded away from zero
there and $X$ has a polynomial Lipschitz bound
as a function of $z$ on this part, by (3).
Thus (2) holds, proving the alternative.

To fix the constants in this argument one
may use the whole ball $norm(X)<=rho$ to
choose $B$ before choosing $gamma$. The
normalization is on the lower component,
even if it meets $u=0$. The proof on page
five only subtracts the holomorphic $L_i$.

#pagebreak()
= Scale and direction are different tests

For an example satisfying (11) despite
concentration of the sites in one small
ball, use in ordinary coordinates
$
    y_i=tau (t_i,t_i^2,t_i^3), quad t_i=i/n, \
                   tau=n^(-D)/4, quad D>=0
$
with fixed $D$. These sites have the required
four-column margin for a suitable $A$.
For four finite sites take the Vandermonde
minor from the first four rows, with factor
$tau^3$. With the last column use the first
three rows and the last, giving a Vandermonde
minor with factor $tau^2$. Use the gaps of
the $t_i$ and the bounded column norms.

In any chord the first component of the
unit direction has modulus bounded below
by an absolute constant. The ratio of the
second component to the first is $t_i+t_j$.
This gives at most $C n(1+n^(1-epsilon))$
pairs in any cap in (11), since that ratio
ranges over an interval of length at most
$C n^(-epsilon)$ on the chords there.

In contrast the perturbed straight array
$
           y_i=(t_i,n^(-D) t_i^2,n^(-D) t_i^3)/4
$
with $D>0$ still has polynomial margins
by the same minors, while all directions
approach one axis at rate $O(n^(-D))$.
The linear cylinder conclusion by itself
would allow such concentration. Neither
example supplies a lower bound on the
number of equilibria. The remaining issue
in (14) is confinement to a much smaller
scale than (13) already at the upper level.
