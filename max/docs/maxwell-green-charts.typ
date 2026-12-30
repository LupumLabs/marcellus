#set document(title: "Physical Coulomb equilibria in one Green domain")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let gl = link("maxwell-green-levels.typ")[Green levels]
#let fm = link("maxwell-fixed-marker.typ")[fixed marker]
#let br = link("maxwell-branching.typ")[precision examples]
#let grad = math.nabla
#let Re = math.op("Re")

= One Green domain

Use the #pa for Coulomb equilibria in three
dimensions. At inverse polynomial site margins,
suppose there are $N$ real equilibria, much
more than a certain polynomial in the site
count $n$. There is no strength margin.

*Result.* A single piece of the polar curve
must then contain at least $N/n^C$ physical
starts. On this piece,

+ the field norm is at most $exp(-N/n^C)$,
+ the position stays in a small ball about
  a real position in inversion coordinates,
+ all radicals except possibly one stay near
  their positive real directions.

The projection in just one coordinate covers
area at least $n^(-C)$. Furthermore from one
point of the piece, the positive Green function
*on the piece itself* reaches at least $n^(-C)$
at every one of the indicated starts. There are
many possible centers with small projection
multiplicity. The starts counted can depend
on the center.

We also bound the number of occupied components
at each fixed precision. These are complex
curve components of open sets. They differ
from the real components of the #br.

The proof is on paper. It combines the flux
and area bounds with a single-variable Jensen
estimate, without an inverse radius for any
branch at a real zero. The result gives a
local counting problem. We do not bound the
number of physical starts in such a Green
domain independently of $N$.

#pagebreak()
= Setup

Take $n>=4$ distinct real sites $p_i$ in the
unit ball of three-space. Require least singular
value at least $e^(-L)$ for any four distinct
columns from $(1,p_i,norm(p_i)^2),(0,0,1)$,
with $L>=log(n+2)$. Use nonzero real or complex
strengths with $abs(q_1)=max_i abs(q_i)=1$.
Write $N$ for the number of real zeros off the
sites of
$
                   sum_i q_i frac(x-p_i,norm(x-p_i)^3).
$
Use the smooth distance graph with
$
 b_i=p_i-p_1, quad u=z dot z, quad
   G_i=1-2b_i dot z+norm(b_i)^2 u=v_i^2!=0, quad v_1=1, \
 H=sum_i frac(q_i,v_i^3)(z-u b_i,z times b_i) .
$
Here $z in CC^3$, products are bilinear and
norms Hermitian. Use the two rows in the #pa
and work on the normalization $Y$ of the
reduced curve they cut out on $H$.

At any regular value $1<r<2$ put
$
               Omega={norm(H)<r} subset Y .
$
For each physical zero $x$ take one point $P$
over
$
    z=frac(x-p_1,norm(x-p_1)^2), quad v_i=frac(norm(x-p_i),norm(x-p_1)).
$
Thus $H(P)=0$ and these $N$ points are distinct.
A packet specifies an open half-plane through
zero for each $v_i$.

For any domain $U$ used below let $G_U (P,Q)$
be its positive Green function with singularity
$-log abs(t)$ in a local parameter centered at
$P$. Use zero between components. Set
$
                g(Q)=sum_P G_Omega (P,Q).
$

#pagebreak()
= Counting and concentrating

Write $E=e^(C L)$ for changing bounds with
absolute exponents. For $F>=0$ let $V$ be
any of the following regions, using regular
levels at their boundary in $Y$.
$
 V=Omega, quad
 V={Q in Omega:g(Q)>F}, quad
 V={norm(H)<r e^(-F)} .
$
In all cases with $F>0$ other than $V=Omega$
we have $norm(H)<=r e^(-F)$ in $V$, as proved
on page four.

*Theorem 1.* At most $(1+F) E$ connected
components of $V$ contain a physical start.
In fact all but $(1+F) E$ starts lie in at
most $E$ components. Each of these components
has a part inside one ball as on page one,
with area at least $1/E$ in one projection.

*Theorem 2.* There is an absolute $C_0$ such
that if
$
                        N> (1+F) e^(C_0 L),                    quad (1)
$
one can take a ball of radius $rho=e^(-O(L))$
about a real center, an index $j$ for a possible
exception and a single component $U$ of
$
  V inter {z " in the ball", Re v_i>0 quad (i!=j)} .
$
Throughout $U$, $abs(arg v_i)<1/20$ modulo
$2pi$ for $i!=j$. In some coordinate $w=z_a$
there is a planar set of area at least $1/E$
such that at each of its points

+ the fiber in $U$ has at most $E$ points,
  all regular for the projection,
+ some $O$ in this fiber has
  $G_U (O,P)>=1/E$ for at least $N/E$ starts.

For page one take $L=O(log n)$ and a regular
$F$ of order $N e^(-C_0 L)/4$ for $N$ sufficiently
large compared to $e^(C_0 L)$. One can always
take a regular value in such an open interval.

#pagebreak()
= Flux on a Green level

We recall the inputs. Closures in $Y$ are
compact for $norm(H)<=2$ and
$norm(z)<=e^(C L)$ there. On each packet in
this range
$
                   integral norm(grad z)^2 dif A<= E .        quad (2)
$
Use any smooth conformal metric, summing the
Dirichlet energies of the coordinates. On the
boundary of $Omega$, the sum of harmonic
measures from the starts is at most $E$ per
packet, by (2), (3) of the #pa. For
$V={norm(H)<r e^(-F)}$ the same assertion with
bound $(1+F) E$ follows by the same proof,
as on page five of the #fm. Only the size
of the truncated logarithm increases.

For Green levels first note the inequality
$
                     g<=log frac(r,norm(H))                   quad (3)
$
on $Omega$. Indeed the right side is
superharmonic, zero on the boundary and has
at least the indicated pole at each start.
Subtract and apply the minimum principle,
extending across the removable singularities.
Take the value plus infinity at the poles
before subtraction. This proves the asserted
field bound.

Extend $g$ by zero outside $Omega$. For $F>0$
at a regular level and $V={g>F}$ the sum
$
                  mu_F=sum_P omega_P^V
$
of harmonic measures on $partial V$ has density
$norm(grad g)/(2pi)$ there. Indeed $g-F$ is
the Green sum in $V$. The same holds on the
outer boundary with $g$ in place of $g-F$.
Use $mu_0=sum_P omega_P^Omega$, allowing empty
components to contribute zero. Green's formula
on the band gives on $Y$
$
        frac(1,2pi) Delta min(g,F)=mu_0-mu_F .                 quad (4)
$
The Laplacian includes the area element. Both
signs follow from the jumps of normal derivatives.

#pagebreak()
= Packet bounds at both ends

Here are details to localize (4). Use the
base balls in the proof of the #pa on pages
seven, fifteen and sixteen. On each enlarged
ball at most three radicals are exceptional.
All others have fixed local reference roots,
and the packet meets at most $n^C$ lists of
choices relative to those roots, jointly
over the ball. This last assertion uses the
linear sign tests there on $(z,u)$.
There are at most $E$ balls.

On each list, without restricting exceptional
signs, use a nonnegative smooth cutoff
$chi<=1$ pulled back from $z$, one on the
smaller ball and supported inside the larger
one. Extend by zero on the other lists.
Its Laplacian satisfies
$
                 abs(Delta chi)<=E norm(grad z)^2 dif A
$
by harmonicity. Only a bounded set of packets
is needed for a fixed list on this ball, using
the small variation of ordinary roots and four
choices of half-plane at each exceptional
label. Hence by (2) and the outer flux bound,
$
 integral chi dif mu_F
     = integral chi dif mu_0
         -frac(1,2pi) integral min(g,F) Delta chi
                                      <=(1+F) E .
$
The formula also follows with an additional
compact cutoff equal to one near $overline(Omega)$
if needed. Sum to conclude
$
            sum_P omega_P^V (cal(P))<=(1+F) E                 quad (5)
$
for every packet $cal(P)$ in all three cases.
For $V={g>0}$ use just the components containing
starts, which give the same harmonic measures
as in $Omega$.

Thus one may stop the polar transport on
levels of the Green sum. This argument uses
the unnormalized sum, with one unit of pole
strength per physical start.

#pagebreak()
= A ball near the real locus

Cover the real $z$ of the starts by at most
$E$ balls of radius $rho_0/4$ with real centers,
where $rho_0=e^(-C_1 L)$ for an absolute $C_1$
sufficiently large. At each center all but
at most one $G_i$ are positive real and at
least $e^(-C L)$, independently of $C_1$.
Indeed for $i!=1$,
$
       G_i=norm(b_i)^2 (z-h_i) dot (z-h_i),
                       quad h_i=b_i/norm(b_i)^2 .
$
The gaps of the $h_i$ are at least $e^(-C L)$
by the original site gaps and the inversion
formula. Also $G_1=1$.

Fix an exceptional index $j$ if needed and
use any index if there is none. Increase
$C_1$ so on twice the ball of radius $rho_0$
about the same center all other $G_i$ vary
by less than a hundredth of the corresponding
central modulus. The reference roots positive
at the center have the angle bound in Theorem 2.

For this center take $rho_0<rho<2 rho_0$ and
the open region in Theorem 2 inside the ball
of radius $rho$, before selecting a component.
Choose $rho$ so the sphere boundary is regular
on $Y$ and also on $partial V$ there. Sard's
theorem permits both choices. Thus the
components $U$ have piecewise smooth boundary
with at most transverse corners, and the sign
restrictions are open and closed on the part
under consideration. We use ordinary Dirichlet
Green functions, symmetric by Green's identity.
These domains are regular for the Dirichlet
problem by their local exterior sectors.

The union of the closures of these pieces
over all balls is covered by four fixed packets
per ball. Only $v_j$ needs the four choices.

#pagebreak()
= A projection with positive area

Assign each start to one covering ball of
radius $rho_0/4$ and take the corresponding
$U$ through that start. By (5), except for
at most $(1+F) E$ starts,
$
     omega_P^V ("union of the packets on page six")<1/2 .
$
For any remaining start, harmonic measure
from $P$ in $U$ gives mass at least $1/2$ to
the sphere portion of the boundary. Indeed
a first exit through $partial V$ would be
in those packets. This follows by stopping
Brownian motion, or by restriction and comparison
of the harmonic functions, using that points
of intersection of the two boundaries have
zero harmonic measure.

Consequently for one coordinate $w=z_a$,
$
       integral_(partial U) abs(w-w(P))^2 dif omega_P^U
                                       >=c rho^2               quad (6)
$
with an absolute $c>0$. Indeed on the sphere
$norm(z-z(P))>=3rho/4$ and summing the three
integrals gives the squared displacement.
In particular $w$ is nonconstant.

Over the planar disk of radius $rho$ about the
corresponding central coordinate use planar
area $dif A_0$. At regular values $t$ put
$
                h_P (t)=sum_(O in U:w(O)=t) G_U (P,O).
$
For almost every $t$,
$
  0<=h_P (t)<=log frac(2rho,abs(t-w(P))), \
  integral h_P dif A_0
     =frac(pi,2) integral_(partial U) abs(w-w(P))^2 dif omega_P^U .
                                                                  quad (7)
$
For the first assertion, Jensen's formula on
$U$ for $w-t$ gives the boundary mean of the
log modulus minus its value at $P$. Use symmetry
of the Green function. We may discard the
boundary image, the critical values and $w(P)$,
all of area zero.

#pagebreak()
= Many starts over the same projection

For the second identity in (7) use Green's
formula with $abs(w-w(P))^2$, whose Laplacian
in a conformal coordinate is four times the
planar Jacobian of $w$. Apply the area formula.
All these Green identities can equally be taken
by exhaustion from smooth inner domains, since
the boundary data in use are continuous, and
the Green functions increase to the indicated
one.

By (6), (7), for absolute constants $c_1,c_2>0$
the set
$
                A_P={t:h_P (t)>=c_1}
$
has area at least $c_2 rho^2$. Indeed in coordinates
scaled by $rho$ the upper bound in (7) has
uniformly bounded second moment, by integrating
$log^2 (2/r)$ against $r dif r$ on $(0,2)$.
Use Cauchy-Schwarz after discarding the part
below $c_1$.

In particular the image of each component $U$
selected by a remaining start has area at
least $c_2 rho^2$ in one projection. Distinct
pieces for one ball are disjoint on $Y$ and
(2) bounds the total projected area with
multiplicity by $E$. Summing over the balls
gives at most $E$ such pieces. This proves
Theorem 1, adding the exceptional starts for
the first assertion.

Under (1) we can ensure at least $N/2$ remaining
starts. Group them by ball, component and chosen
coordinate. Some group has $m>=N/E$ starts.
Integrating $sum_P bold(1)_(A_P)$ in this group
and using the bound $m$ shows that an area of
at least $c_3 rho^2$ has at least $c_3 m$ of
these incidences per point, for $c_3>0$ absolute.
Indeed the disk has area $pi rho^2$ and the
integral is at least $m c_2 rho^2$.

#pagebreak()
= One center

By (2) the multiplicity of $w$ on this piece
has integral at most $E$. Discard another set
of area at most $c_3 rho^2/2$ to get multiplicity
at most $E'<=e^(C L)$. Work at regular values
off the null sets in (7) for every start in the
group. For each remaining $t$, every indicated
incidence yields some $O$ in its fiber with
$
                          G_U (O,P)>=c_1/E' .
$
One point in the fiber serves at least $c_3 m/E'$
starts. This proves Theorem 2.

In particular take a regular value
$frac(c_1,3E')<s<frac(c_1,2E')$ of $G_U (O, dot)$.
All these starts belong to a *single* connected
set
$
                         {G_U (O,dot)>s}
$
relatively compact in $U$, with the pole included.
Indeed a component missing the pole would violate
the maximum principle. Harmonic measure from
$O$ there is the flux on that level as in the
#gl. Every bounded holomorphic function $f$ on
$U$ with $abs(f)<=1$ vanishing at the indicated
starts satisfies
$
                       abs(f(O))<=exp(-N/E) .
$
This follows by comparison of $-log abs(f)$
with the Green sum from those starts.

The argument imposes no condition on how close
the projected starts are to each other. In
particular (7) uses the projected area of the
*curve*. A fiber of bounded multiplicity suffices
even when the equilibria are tightly clustered.

#pagebreak()
= Area on every inner level

The same projection gives an estimate on the
*entire* surface, allowing arbitrary signs.
For $N>=1$ put $h=g/N$. Take all the coordinates
used for (1) in the #pa,
$
 Phi=(z,H,(v_i,G_i,W_i)_i), quad
     W_i=frac(q_i,v_i^3)(z-u b_i,z times b_i).
$
They have norm at most $E$ on $overline(Omega)$.
For any $s>=0$ we have
$
       integral_Omega (h-s)_+ norm(grad Phi)^2 dif A
                                            <=E e^(-2s).       quad (8)
$
Indeed by convexity it suffices to use any
single $G_Omega (P,dot)$ in place of $h$.
For regular $s>0$ its excess over $s$ is the
Green function in its superlevel. For a
coordinate $w$ of $Phi$ we have
$
         abs(w-w(P))<=2 E exp(-G_Omega (P,dot))
$
by comparison at the pole, also for a constant
coordinate. On the boundary of the superlevel
this is at most $2 E e^(-s)$. Apply Green's
formula as on page eight to $abs(w-w(P))^2$,
now on this superlevel. This gives (8) after
summing. Continuity in $s$ from above follows
by monotone convergence and gives every level.

Consequently the Dirichlet integral of $Phi$
on $h>t$ is at most
$
         E cases(1/t & quad 0<t<=1, e^(-2t) & quad t>1).
$
Use $s=0$ or $s=t-1/2$. Meanwhile (3) gives
$norm(H)<=r e^(-N t)$ there. Thus a part with
small area can still see very high precision.
At levels $t$ of order $1/N$ this estimate
alone can cost the full count.
