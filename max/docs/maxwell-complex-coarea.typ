#set document(title: "Complex coarea for a random line of Coulomb strengths")
#set page(paper: "us-letter", margin: (x: 0.84in, y: 0.72in), numbering: "1")
#set text(size: 13.35pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let pv = link("maxwell-pivot-area.typ")[largest minor]
#let ln = link("maxwell-strength-lines.typ")[charge directions]
#let mv = link("maxwell-moving-arrays.typ")[moving arrays]
#let EE = math.bb("E")
#let dd = math.upright("d")
#let ii = math.upright("i")
#let co = math.cal("C")
#let ann = math.cal("A")
#let Re = math.op("Re")
#let Im = math.op("Im")

= Complex coarea for a line of strengths

Take arbitrary nonzero signed charges $q_j$ at $n$ real sites
$p_j$ spanning three-dimensional space affinely. On complex
lifts put
$
  r_j^2=Q_j=(x-p_j) dot (x-p_j)!=0, quad
    sum_j q_j (1+lambda c_j) frac(x-p_j,r_j^3)=0 .
$
Use the bilinear dot product and take $c_j$ independently
uniform in the complex disk of radius $1/2$. Use the *same*
$c_j$ throughout the annulus
$
              ann={lambda:e^(-P)<=abs(lambda)<=1},
                       quad P>=1 .
$
Specify one open half-plane through zero for each radical
and keep the solutions with all $r_j$ in their indicated
half-planes. We call this a packet.

With an absolute $C$ the expected number in one packet at
any fixed $lambda in ann$ is at most $(n P)^C$. We also bound
area on the whole complex solution curve. Given $0<a<b$,
take $G=Q_i/Q_j$. In the packet over $ann$, with
$a<=abs(G)<=b$, we have
$
  EE integral (abs(dd log G)^2
           + abs(dd arg lambda and dd log abs(G)))
       <=(n P)^C log(b/a).                                 quad (1)
$
The first term is the area of a local logarithm.
The second uses the absolute density of a real two-form. All sheets
count, even where the projection to $lambda$ turns.

There is no lower bound on spacings, strengths or distances to
the complex poles. The loss for a small perturbation is polynomial
in its logarithmic depth. We prove these paper estimates by
combining the #pv with the rational approximation for #mv.
The approximation here must allow complex ratios.

#pagebreak()
= Systems and packets

Fix integers $d,k>=1$. Take $B>=2$, $n<=B$ and $d<=N<=B$.
In $x in CC^d$ and $lambda in CC without {0}$ take the cover
with $r_l^2=Q_l (x,lambda)!=0$ for $1<=l<=n$, the $Q_l$
polynomials of degrees at most $B$. Use a $d$ by $N$ complex
matrix $A$ with columns
$
         A_j=H_j (x,lambda) product_(l in I_j) r_l ,
                      quad abs(I_j)<=k .                     quad (2)
$
The $H_j$ are rational vectors, numerator and denominator
degrees at most $B$. Even powers and reciprocals of radicals
can be incorporated in these vectors by using their squares.
Work on the open set of rank $d$ with all denominators nonzero.

Fix $a_j in CC$, $abs(a_j)<=1$. Use independent complex
$c_j$ with $abs(c_j)<=1$ and densities at most $D>=1$ for
ordinary plane area. Let $co_c$ be the solutions there of
$
                  A (a+lambda c)=0 .                         quad (3)
$
A packet fixes unit $alpha_l$ and requires
$Re(overline(alpha_l) r_l)>0$ for each $l$. In the estimates
one can allow equality if $Im(overline(alpha_l) r_l)>0$.
Thus each packet still allows at most one lift over a base
point $(x,lambda)$.

A union of $m$ specified packets costs a factor $m$. For
example one can start with angular windows of half-width
$pi/4$ about prescribed directions, with up to three
arbitrary exceptions. Specify the exceptional set and use
the half-plane convention in both directions at each
exception. This needs at most $8(n+1)^3$ packets.

One can use the same angular windows for $r_l/r_j$ with
a common reference $r_j$. First approximate the direction
of $r_j$ by an eighth root of unity to within $pi/8$.
Rotating the prescribed directions by it leaves an error
of at most $3pi/8$ for $r_l$, at a cost of eight choices.
This also works with three exceptions as above.

#pagebreak()
= The area estimate

Use $ann$ as on page one. In one packet use any real map
$Phi=(phi,psi)$ with entries rational of degrees at most $B$
in the real coordinates of $x,lambda$ and at most $k$ of the
complex radicals. Real coordinates include both parts of
each variable. Use the map only where its denominators
are nonzero. The map is fixed independently of $c$.

*Theorem.* Almost surely $co_c$ is smooth of complex dimension
one wherever present. For any fixed $lambda in ann$, almost
surely the slice is simple. Write
$
                    K=D^d (B P)^C
$
with $C$ depending only on $d,k$. At the fixed $lambda$ the
expected count in the packet is at most $K$. On the curve over
$ann$ in the packet, for every nonnegative Borel $f$ on $RR^2$,
$
    EE integral_(co_c) f(Phi) abs(dd phi and dd psi)
                 <=K integral_(RR^2) f(y) dif y .            quad (4)
$
We include the restrictions above in the left side. In
particular (4) is an estimate with multiplicity in the target
of $Phi$. The slice assertion has a separate null set for
each fixed $lambda$.

For page one take $d=3$, $a_j=1$, $H_j=q_j (x-p_j)/Q_j^2$
and $I_j={j}$. The vectors $x-p_j$ span because their
differences span. The same estimates apply to planar sites
spanning a plane when $x$ is outside its complexification.
The rank condition matters. For example, on that plane the
three-row matrix does not have full rank.

We first prove the theorem and then derive (1) and a
corresponding estimate on a fixed circle $abs(G)=a$.

#pagebreak()
= The pivot equations

Use the same proof with $lambda$ fixed and with $lambda$
free. Write $h=0$ in the first case and $h=2$ in the second.
The real dimension before (3) is $2d+h$. For $h=0$ omit
$Phi$ and use the function one on a singleton of mass one.

Take a $d$-set $J$ of columns with largest absolute determinant,
breaking ties by a fixed order. On its selected region,
$
      M=A_J^(-1) A_(J^c), quad abs(M_(i j))<=1
$
by Cramer's rule. Use the open set of invertibility to
differentiate. Conditional on the parameters outside $J$,
(3) prescribes the pivot parameters as
$
   c_i=w_i=-frac(a_i,lambda)
        -sum_(j in J^c) M_(i j) (frac(a_j,lambda)+c_j),
                  quad i in J .                              quad (5)
$
Here we index the rows by the pivot labels. The map $w$ is
holomorphic. By Sard's theorem almost every pivot value
gives a regular level on this open set. Since the left side
of (3) is $lambda A_J (c_J-w)$, this gives the asserted
smoothness or simplicity by Fubini and the finite number
of pivot choices.

Countable coordinate covers suffice here and below. In
particular the integrals on regular levels are measurable
in the parameters by using submersion charts with the
remaining parameters as coordinates as well, partitioning
overlaps into Borel sets. One may first use the full
regular locus, giving zero weight elsewhere. The omitted
critical values are null by the same Sard argument.

#pagebreak()
= One integral for both bounds

List the $2d$ real parts and imaginary parts of $w$ as
$w'_1,...,w'_(2d)$. Write $E$ for the selected region of
this pivot in the packet over $ann$, with $abs(w_i)<=1$
and with the required nonvanishing denominators. Conditional
on the outside parameters, our contribution is at most
$
 D^d integral_E f(Phi)
     abs(dd w'_1 and dots and dd w'_(2d) and dd phi and dd psi) .
                                                               quad (6)
$
As agreed, drop the last two differentials for $h=0$.
Indeed integrate first over the pivot values using their
density bound. At regular points use $w'$ as the first
$2d$ coordinates in a real chart. On each level only the
last $h$ coordinates remain free. Ordinary integration in
these coordinates gives (6) on summing over disjoint chart
pieces. At critical points the top form vanishes.

For large $P$ the terms $a_j/lambda$ in (5) may have size
$e^P$. Bounding the separate summands in (6) before
accounting for cancellation in (5) could lose an exponential
in $P$. Instead approximate the entries of $M$ to absolute
error much smaller than $e^(-P)/N$. We will use the size
of the errors and the algebraic degrees of their graphs.
The derivatives of individual errors may be arbitrarily
large.

The essential feature of (2) is that each
$S_(i j)=M_(i j)^2$ is rational in the base variables.
Indeed the determinant ratio has the radical factor of
column $j$ divided by that of column $i$. The rational
degrees of these squares are at most $B^C$. Throughout
the proof $C$ may increase, depending only on $d,k$.

#pagebreak()
= Only polynomially many choices of signs

Split $E$ by the signs of the real and imaginary parts of
all entries of $M$, including zeros. Only $B^C$ patterns
are possible on one packet. We give the details because
the corresponding assertion without a packet could fail.

After rotating each $r_l$ by $overline(alpha_l)$, write
its square as $s+ii t$ with real $s,t$, using $ii^2=-1$.
The rotated root has real part $sqrt((u+s)/2)$ and
imaginary part $sigma sqrt((u-s)/2)$, where
$
      u=sqrt(s^2+t^2), quad
      sigma=cases(-1 & quad t<0, 1 & quad t>=0).
$
This includes the prescribed tie at a negative real square.
Rotate back to recover $r_l$.

Each entry of $M$ uses at most $2k$ such roots. Reduce
reciprocals by the squares and clear complex denominators
using their conjugates and positive squared moduli. Its
real and imaginary signs are then determined by a bounded
number of real polynomial signs of degrees at most $B^C$
on the base. Indeed, starting with the last square root
introduced, reduce to the sign of $a+b sqrt(T)$ with
$T>=0$. The signs of $a,b,T,a^2-b^2 T$ suffice. The number
of successive eliminations is bounded in terms of $k$.
The starting radical degrees are bounded in terms of $k$
as well, so all these degrees obey the stated bound.

There are at most $B^C$ tests in total in at most $2d+2$
real variables. The polynomial sign bound (4) of #ln,
including zero signs, gives the claim.

#pagebreak()
= Two rational square roots

For every integer $L>=4$ take a real rational function $R$
of degree $O(L^2)$ with denominator positive on $[0,4]$
and
$
          abs(R(t)-sqrt(t))<=eta=4 dot 2^(-L)
                          quad (0<=t<=4).
$
For completeness use the dyadic Newman approximation
from #mv. Set
$
 p(y)=product_(l=1)^L (y+2^(-l))^L, quad
 R(4 y^2)=2 y frac(p(y)-p(-y),p(y)+p(-y)).
$
The numerator and denominator are even. For $0<=y<2^(-L)$
the result lies between zero and $2y$. For $2^(-L)<=y<=1$
one scale is within a factor two of $y$, giving
$abs(p(-y)/p(y))<=3^(-L)$. This proves the error bound
and positivity.

Fix a sign pattern from page six. For one entry $m=M_(i j)$
put $s=m^2$ and define
$
  T=R(abs(s)^2)+eta, quad
  U_+ = R((T+Re s)/2), quad U_- = R((T-Re s)/2).
$
On our piece $abs(m)<=1$. Thus $abs(s)<=T<=abs(s)+2eta$,
both outer arguments are in $[0,4]$, and
$
 abs(U_+ - abs(Re m))<=eta+sqrt(eta), quad
 abs(U_- - abs(Im m))<=eta+sqrt(eta).
$
Use $abs(sqrt(v)-sqrt(w))<=sqrt(abs(v-w))$ for nonnegative
arguments. Restore the fixed signs to these two approximations
to obtain a complex $tilde(M)_(i j)$ rational in the *real*
base coordinates. Its degree is at most $(B L)^C$.

#pagebreak()
= Expanding the volume form

Choose $L=ceil(10(P+log B+10))$. On our piece we have
$
  abs(M_(i j)-tilde(M)_(i j))<=2(eta+sqrt(eta))
                                    <=e^(-P)/(2N).
$
In (5) replace $M$ by $tilde(M)$ to obtain $V_i$. Thus
$
   w_i=V_i+sum_(j in J^c) F_(i j), quad
   F_(i j)=-(M_(i j)-tilde(M)_(i j))(a_j/lambda+c_j).
$
Use the chosen signs as constants on an open neighborhood
of each point. These identities then hold on the neighborhood
even if the error estimates hold only on the piece. In
particular they hold under differentiation. On the piece
$
                    abs(F_(i j))<=1/N, quad abs(V_i)<=2 .
$

Expand (6) in the first $2d$ slots and take absolute values
term by term. There are at most $(N+1)^(2d)$ maps
$
           (T_1,...,T_(2d),Phi)                               quad (7)
$
where each $T_l$ is a real or imaginary part of $V_i$ or
one $F_(i j)$. All are rational maps of degrees at most
$(B P)^C$ in the real coordinates of the base and at most
$(4d+1)k$ retained radicals. Indeed a $V_i$ is rational
on the base alone, using at most $N$ summands. Each chosen
error needs at most $2k$ radicals, and $Phi$ at most $k$.

Over the piece the first $2d$ entries lie in $[-2,2]$.
This is the only size estimate on (7) that the argument
will require.

#pagebreak()
= Regular inverse images

Pass to the graph retaining only the radicals in (7).
The projection is locally a diffeomorphism and is injective
on the piece by the packet condition. In particular the
absolute differential form of (7) can be integrated on
the image piece in the smaller graph, with no multiplicity
for the forgotten radicals. This also follows by partitioning
into a countable collection of charts in the base.

The number of regular inverse images of any point under
(7) on this smaller graph, where its denominators are
nonzero, is at most $(B P)^C$. Indeed use both real
equations for each retained radical and clear denominators
in the equations specifying the value of (7). The number
of real variables is bounded in terms of $d,k$. At regular
inverse images the square system has nonsingular derivative,
since the radical equations solve for the radicals locally.
These are isolated solutions also after complexifying all
the real coordinates. The claim follows by Bézout for the
isolated solutions.

Ordinary change of variables now bounds the integral of
each term, without $D^d$, by
$
              4^(2d) (B P)^C integral f(y) dif y .
$
Use the regular locus, partitioning it into pieces of
injectivity. The determinant is zero on its complement.
The factor $4^(2d)$ is the volume of the first box. This
same calculation with $h=0$ uses just that box.

Sum over the polynomially many maps, sign patterns and
pivot choices, and integrate the remaining parameters.
This proves both bounds. All statements with unbounded
$f$ follow by truncation and monotone convergence.

#pagebreak()
= Logarithms on the curve

Let $G$ be a complex rational function of the allowed
coordinates, holomorphic on its domain in the graph. For
this page and the next allow degrees at most $B^C$ for
fixed $C$, increasing the power in $K$ accordingly. Where
$G!=0$ the area in a logarithm is
$
      abs(dd log G)^2
         = frac(abs(dd Re G and dd Im G),abs(G)^2).
$
This equals half the ordinary Dirichlet density of a local
holomorphic logarithm, counting both real components.
For $a<=abs(G)<=b$ use $Phi=(Re G,Im G)$ and target density
$abs(y)^(-2)$ on this annulus. Its integral is $2 pi log(b/a)$.

For the second term in (1) put $s=abs(G)^2$. On the chart
$abs(Im lambda)<=abs(Re lambda)$ take
$u=frac(Im lambda,Re lambda)$. On the other chart interchange
the roles, so always $abs(u)<=1$. Then
$
  abs(dd arg lambda and dd log abs(G))
          =frac(abs(dd u and dd s),2s (1+u^2)).
$
Apply (4) to $(u,s)$ on each chart, using the displayed
weight on $[-1,1] times [a^2,b^2]$. Its integral is
$(pi/2) log(b/a)$ per chart. This proves (1).
The same proof works with the argument of another
nonvanishing rational function in place of $lambda$,
provided the two observables together use a bounded number
of radicals.

A further weight $log(1/abs(lambda))$ on the left costs
at most $P$. In particular there is no inverse power of
the inner radius in this estimate.

#pagebreak()
= Crossings of a fixed circle

On the packet with strict half-planes and in the open
annulus $e^(-P)<abs(lambda)<1$, take *any* $a>0$.
Use the regular part of the level $abs(G)=a$ on $co_c$,
meaning $dd abs(G)!=0$ along the curve. We have
$
             EE integral_(abs(G)=a) abs(dd arg lambda)
                                      <= C K .                quad (8)
$
Indeed for either map $(u,s)$ of page ten, use its open
chart of definition, even beyond $abs(u)<=1$. The expected
number of regular inverse images in this open region at
*every* prescribed target is at most $K$. Each finite
sample at that target persists disjointly on all sufficiently
small target disks. Thus the number is bounded by the lower
limit of the integral of the absolute Jacobian above shrinking
disks divided by their areas. Fatou's lemma and (4) prove
the assertion. The count is measurable, for instance by
continuation of regular solutions in the parameter variables.

On the regular level $s=a^2$ integrate $abs(dd u)/(1+u^2)$
where $abs(u)<=1$. Every point with nonzero differential
of $u$ on this level is a regular inverse image of $(u,s)$.
One-dimensional change of variables and integration over
$[-1,1]$ prove (8) after summing the charts. Submersion charts
for the level give measurability as in (6).

These estimates control absolute crossing and area
integrals. They do not control an arbitrary point at
$lambda=0$. Summing the bounds over annuli down to zero
would still have a divergent cost. A count at the original
strengths needs a separate argument in that region.
