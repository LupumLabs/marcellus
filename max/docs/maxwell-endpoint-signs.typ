#set document(title: "What remains after grouping continuations by their endpoint signs")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let green = link("maxwell-green-corridor.typ")[Green corridor argument]
#let ang = link("maxwell-angular.typ")[angular kernel]
#let cant = link("maxwell-cantor.typ")[cluster example]
#let ii = math.upright("i")
#let disk = math.bb("D")
#let re = math.op("Re")
#let res = math.op("Res")
#let dtheta = $frac(dif theta,2 pi)$

= A cost on a straight auxiliary curve

The #green uses two components of the field of a subsystem
to define a complex curve. Continue the remaining distance
signs on this curve. We ask how much can be gained by grouping
all histories arriving at the same point with the same signs.

We give an example on a *straight line*, with just two strong
positive charges. At the launch both the strong field and
the full field vanish and have invertible derivative.
All other charges can be arbitrarily small and positive.
With polynomial geometric margins the best harmonic test of
the endpoint signs with unit budget has value
$
                    exp(-Theta(sqrt(n log n)))
$
at the launch. This is after grouping histories, allowing
signed tests and permitting a different best answer at
each boundary point. The budget uses absolute values
*after* grouping. The obstruction already applies to
subharmonic tests with nonnegative values.

The #ang shows why one should also examine the branch
points in the interior. On these examples the grouped
angular boundary term is exponentially small in the
same scale, yet the value at the launch is one.
We compute the net interior correction by residues.

*Scope.* The continuation does not impose the third
strong equation, and the curve uses no weak terms.
The example does not give a lower bound on the number
of equilibria. Unlike the #cant it addresses continuation
on a fixed auxiliary curve, with the strong charges held
constant. The proofs here are on paper.

#pagebreak()
= The sign problem on a disk

Use the third coordinate vector $e_3$, the position
$x=t e_3$, and the disk $abs(t)<R=1/8$. At weak site
$p_i$ write $u_i=p_i dot e_3$ and let $rho_i>0$ be
its distance from the axis. Its squared distance is
$
 Q_i (t)=(t-u_i)^2+rho_i^2
              =(t-b_i)(t-overline(b_i)), quad b_i=u_i+ii rho_i .
$
Assume the roots of all these quadratics are distinct
and inside $abs(t)<R/2$. Use the simultaneous cover
$
 cal(X) = {(t,r): r_i^2=Q_i (t) quad "for all weak" i,
                                        quad abs(t)<=R}.
$
This is a compact bordered Riemann surface. At a zero
of $Q_i$ the local coordinate is a square root of the
base displacement. A loop about that value flips just
one sign, giving connectedness. The boundary consists
of one circle per sign vector, since each quadratic
has two zeros. Let $P$ have $t=0$ and all radicals positive.

For continuous boundary data $f$ write $H_f$ for harmonic
extension. Use the standard Dirichlet theorem for compact
bordered Riemann surfaces with smooth boundary, or the
Green function as on the auxiliary curves of the #green.
With $sigma$ indexing the lifts of $R exp(ii theta)$,
put
$
   cal(N)(f)=integral_0^(2 pi) sum_sigma abs(f(theta,sigma))
                           #dtheta, quad
   M=sup_(cal(N)(f)<=1) abs(H_f (P)).
$
We allow complex data. Even for signed data, $cal(N)$
only charges the modulus of the final value assigned
to an endpoint.

#pagebreak()
= The estimate

For all sufficiently large $n$ and all
$log n<=L<=n$ we construct $n$ rational sites in
the unit ball of $RR^3$. Two are $plus.minus e_3$,
the rest are weak sites as on page two.
There are absolute $C,c>0$ such that
$
            exp(-C sqrt(n L)) <= M <= exp(-c sqrt(n L)).
                                                              quad (1)
$
Every four different columns among
$
               (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $exp(-C L)$.
The common denominator of the coordinates is at most
$exp(C L)$. We retain the lower bound in (1) even if
the boundary data must be nonnegative and have sum
at most one at each angle.

Write $w_(sigma)(theta)$ for the density of harmonic measure
from $P$ on the circle indexed by $sigma$, relative to
#dtheta. These densities are continuous and nonnegative.
Their sum is one by projection to the disk. Thus $M$
is the maximum of these densities, by testing against
continuous functions concentrated near a maximizing point.
The best boundary data with sum of moduli at most one
at each angle give the integral of the pointwise maximum.
For instance powers $w_sigma^j$ normalized to sum to one
approach this optimum by dominated convergence.

The upper bound therefore applies to *all* the mass
reaching a prescribed terminal sign vector, conditional
on its terminal angle. It also bounds $U(P)$ for any
bounded-above subharmonic $U$ dominated at the boundary
by real data of budget one. Bounded-above punctures at
the branch points are removable for this comparison.
These facts use no control on the number of windings.

#pagebreak()
= Rings of branch points

Choose integers
$
 m=ceil(1000 sqrt(n/L)), quad
 N=floor((n-2)/m), quad a_(N+1)=R/(10 n^2),
 quad a_j=a_(j+1)/(1+100/m) quad (1<=j<=N).
$
We have $N asymp sqrt(n L)$ uniformly for large $n$,
$m>=1000$ and $log(1/a_1)=O(L)$ since $N/m<=L$.
On each circle of radius $a_j$, $1<=j<=N$, place $m$
upper branch points, one near each of
$
                a_j exp(ii pi(l+1/2)/m), quad
                                      l=0,...,m-1 .
$
Allow errors at most $a_j/(100m)$ in the complex plane.
Add the conjugates in the lower half-plane. Each pair
belongs to a separate weak label. Place any leftover
upper points very near the positive imaginary axis at
radii between $2a_(N+1)$ and $3a_(N+1)$, with their
conjugates below. They can be separated by at least
$a_(N+1)/(10m)$ from one another.

For $abs(y)=a_j$ the nearest unperturbed point on ring
$j$ fixes a weak label $i(y)$, breaking ties in any
fixed order. The corresponding actual branch point $b$,
which may be the lower one of the pair, satisfies
$
                abs(y-b)<=2 a_j/m .
$
Its disk of radius $a_j/(4m)$ contains no other branch
point by the angular and radial spacings. Its disk of
radius $10a_j/m$ lies inside the next circle, including
the last transition to $a_(N+1)$. All constants below
are independent of the permitted movements.

#pagebreak()
= Fourier components of the exit data

For a subset $A$ of the weak labels let
$chi_A (sigma)=product_(i in A) sigma_i$, where
$sigma_i=plus.minus 1$. The sign group acts on $cal(X)$
by changes of radicals. Put $d=n-2$ and use
$
          h_A (X)=2^(-d) sum_sigma chi_A (sigma) H_f (sigma X).
$
These functions are harmonic and sum to $H_f$. A change
of signs multiplies $h_A$ by the corresponding character.
Hence $U_A=abs(h_A)$ is single-valued and subharmonic on
the disk in $t$, including at branch points by continuity.
At a branch point of a label in $A$ the harmonic function
on the surface is odd in the square-root coordinate.

Let $P_j$ denote ordinary Poisson extension from the circle
of radius $a_(j+1)$ to the one of radius $a_j$, as a
positive operator on functions of the angle. We claim
$
 U_A (y)<=
   (1-c_0 bold(1)_(i(y) in A)) P_j U_A (y), quad abs(y)=a_j ,
                                                           quad (2)
$
for an absolute $c_0>0$. The operator acts on the values
of $U_A$ on the next circle. Without the improvement
this follows from subharmonicity. With $i(y) in A$ the
improvement comes from only one nearby branch point.
No assertion of independence of the windings is needed.

On the last circle $abs(t)=a_(N+1)$ we also have
$
                 U_A (t)<=3 dot 2^(-d) cal(N)(f) .          quad (3)
$
Indeed on the outer boundary use the defining sum and
then the Poisson kernel of the disk of radius $R$,
bounded by three on its inner half in the angular
probability normalization.

#pagebreak()
= A uniform local contraction

Write $a=a_j/m$ and let $h$ be harmonic on the disk
of radius $a_(j+1)$ with boundary data $U_A$ there.
Then $h>=U_A$ and $h(y)=P_j U_A (y)$. Suppose $i(y) in A$.
We can assume $h(y)>0$. By Harnack, $h$ is between
$c h(y)$ and $C h(y)$ on $abs(t-b)<=a/4$, since the disk
of radius $10a$ about $b$ is available and $abs(b-y)<=2a$.

On this small disk use $t=b+(a/4) v^2$. In $abs(v)<1$
the harmonic function lifted from $h_A$ is zero at the
origin and has modulus at most $C h(y)$. Each other square
root extends in the small base disk, so there is no ambiguity
in this lift once the signs are chosen. The interior derivative
bound for harmonic functions gives
$
         U_A (t)<=C' sqrt(abs(t-b)/a) h(y)
                      quad (abs(t-b)<=a/16).
$
Consequently $h-U_A>=c' h(y)$ throughout
$abs(t-b)<=c_1 a$ for fixed positive $c',c_1$ with $c_1<1$.

On $c_1 a<abs(t-b)<5a$ the function $h-U_A$ is
superharmonic and nonnegative. Comparing it to
$
          c' h(y) frac(log(5a/abs(t-b)),log(5/c_1))
$
from below gives $h(y)-U_A (y)>=c_0 h(y)$ with an
absolute $c_0>0$. This proves (2), including points
inside the smallest disk by the preceding estimate.

Only the small disk of radius $a/4$ needs the one-branch
condition. Other punctures in the larger comparison
annulus cause no problem since the modulus descends.

#pagebreak()
= Summing the characters

Let $D_(j,A)$ be multiplication on ring $j$ by the factor
in parentheses in (2). With $P_0$ the mean on the first
ring, subharmonicity, (2) and (3) give
$
 abs(h_A (P))<=3 dot 2^(-d) cal(N)(f)
     P_0 D_(1,A) P_1 dots D_(N,A) P_N bold(1) .
$
Here $bold(1)$ denotes the constant function one on the
circle of radius $a_(N+1)$. The operators are positive.
The estimate has removed all dependence on the other
characters and the final data in the Poisson factors.

Take $A$ uniformly among subsets. For each fixed angle
the expected value of the multiplier is $1-c_0/2$.
Multipliers on different rings use disjoint sets of
labels, so are independent. Those on the same ring can
be highly dependent. Averaging first at the last ring
and proceeding backwards gives
$
 abs(H_f (P))<=sum_A abs(h_A (P))
         <= 3 cal(N)(f) (1-c_0/2)^N .                   quad (4)
$
In particular the triangle inequality over the Fourier
characters already proves the upper estimate of (1).
The data need not factor over the rings or the signs.

For a test of value at least one this forces an endpoint
budget at least $exp(c sqrt(n L))$. More generally one
may allow a pointwise upper bound on the sum over
terminal signs of the positive parts of real data,
by replacing negative values by zero. The same argument
applies to a family of tests whose sum is subharmonic
with those boundary bounds. No restriction to a single
strip or to a small number of candidate paths is used.

#pagebreak()
= A matching sector

Take $k=4m$ and the sector $abs(arg t)<pi/(2k)$.
There is no branch point in its closure. Indeed before
the allowed movements the closest angles to zero are
$plus.minus pi/(2m)$ and the angular perturbation is
at most $1/(20m)$. Use the sheet reached on this sector
from the positive launch. On its terminal arc give
boundary data $cos(k arg t)$, and set all other boundary
data equal to zero. These are continuous, nonnegative
and of total at most one on each fiber.

Write $H$ for harmonic extension. By comparison in the
sector with the real part of $(t/R)^k$ we obtain
$
                 H >= (abs(t)/R)^k cos(k arg t).
$
The right side is zero on the radial edges and continuous
at the vertex. To go back to the origin use the lift of
the disk of radius $a_1/2$ containing $P$. It has no branch
point and agrees with the selected sheet inside the sector.
The mean value formula, restricted to
$abs(arg t)<=pi/(4k)$, gives
$
          H(P)>=frac(1,8k) (a_1/(2R))^k .
$
The negative logarithm costs
$
        O(log m+m log n+m N log(1+100/m))
                       =O(sqrt(n L)).
$
This uses $L>=log n$ and $m<=1001 sqrt(n/L)$.
It proves the other direction of (1).

In particular the endpoint obstruction for these rings
is sharp in the exponent, up to constants. A polynomial
loss would require the negative logarithm to be
$O(log n)$, even at the smallest $L$ considered here.

#pagebreak()
= Putting the sites in general position

Realize $b_i$ by $p_i=(rho_i cos phi_i,rho_i sin phi_i,u_i)$,
with a free azimuth $phi_i$. On the first ring choose
three consecutive upper points with arguments within
$1/50$ of $pi/3$, and use azimuths $0,2pi/3,4pi/3$.
Take also an upper point within $1/50$ of $pi$ in argument
with any azimuth. Their unit directions contain the origin
strictly inside their tetrahedron. Indeed the first three
have heights in $(0.47,0.53)$ and horizontal lengths at
least $0.84$. Their horizontal triangle contains the disk
of radius $0.4$, while the fourth vector is nearly vertically
downward. Joining this last vector to the first triangle
gives the assertion. The margins persist under sufficiently
small perturbations of fixed relative size.

Allow an independent coordinate box at each weak site,
of side $c_2 a_1/m$ with a sufficiently small absolute
$c_2>0$. This respects all the specified movements and
separations, using initially well-separated radii for
leftovers. We may require every four real sites to be
affinely independent and all coordinates to have a common
integer denominator $D<=exp(C L)$. Indeed choose a common
grid fine enough that each coordinate interval contains
at least $100 n^5$ grid values. This is possible by
the bound on $a_1$.

For each quadruple the affine determinant is a nonzero
polynomial of degree at most three in the moving entries,
since it has at most two distinct fixed sites which can
be extended to an affine basis. Under independent uniform
choices from the coordinate grids its vanishing probability
is at most $3/(100n^5)$ by the polynomial root bound
in successive variables. A union bound suffices.

#pagebreak()
= Margins and the field equations

Each four-column list has a nonzero four-row minor.
With no infinity column take the affine rows. For a list
including infinity use affine independence of the other
three and the final row. Each minor has denominator dividing
$D^8$ and the column norms are bounded. This proves
the singular value bound. All weak sites have norm at
most $R/n^2$, and all sites lie in the unit ball.

With equal strong charges one and distance branches
$1-t$ and $1+t$, the first two components of the strong
field vanish at $x=t e_3$. The transverse derivative is
the scalar matrix with entry
$
          (1-t)^(-3)+(1+t)^(-3)=2(1+3t^2)/(1-t^2)^3 .
$
This is nonzero on the closed disk. Hence the line really
is a smooth component of the two transverse equations
locally throughout the disk. The third component there is
$
                   -(1-t)^(-2)+(1+t)^(-2)
                      =-4t/(1-t^2)^2 .                  quad (5)
$
In particular the strong field has derivative
$op("diag")(2,2,-4)$ at the origin.

We can give the weak labels strictly positive charges
with vanishing total weak field at zero. Positive
multiples of the four tetrahedral directions can balance
any sufficiently small vector with coefficients close
to a strictly positive choice balancing zero. First give
the other directions sufficiently small positive weights,
then balance with the four, and multiply the resulting
weights by $norm(p_i)^2$ to obtain charges.
A common further factor as small as desired preserves
this balance and makes the full derivative invertible.
This gives the claimed physical launch. No weak term
entered the construction of the curve.

#pagebreak()
= A signed angular test on the cover

For the center zero and any spanning path through the
weak sites use the #ang with $x=t e_3$. Denote its
meromorphic continuation on $cal(X)$ by
$
 K=product_(i j " on path") frac(1+c_(i j),2),
$
where, putting $l_i=norm(p_i)$, we have
$
 c_(i j)=frac(Q_i (t) l_j^2+Q_j (t) l_i^2
                      -t^2 norm(p_i-p_j)^2,
                     2 l_i l_j r_i r_j) .
$
Then $K(P)=1$. At any point on the terminal circle
there is a simultaneous choice of radicals with
$r_i/t=1+O(n^(-2))$. On this choice
$
               c_(i j)=frac(p_i dot p_j,l_i l_j)+O(n^(-2)).
$
For precision, the numerator expands to
$
 2 t^2 p_i dot p_j-2t(u_i l_j^2+u_j l_i^2)+2l_i^2 l_j^2.
$
After dividing by $2t^2 l_i l_j$ the error estimate
uses only $max_i l_i<=R/n^2$.

Choosing other signs multiplies each cosine by the
corresponding edge parity. Each list of parities on
the path arises twice. Since the leading real cosines
belong to $[-1,1]$, on the boundary we obtain
$
  sum_("fiber") abs(K)=2 product_(i j " on path")
     frac(abs(1+c_(i j))+abs(1-c_(i j)),2)
             <= 2 exp(O(1/n)).
$
Thus (1) gives $abs(H_(K|_(partial cal(X)))(P))<=exp(-c sqrt(n L))$.
The signed endpoint average is small despite unit launch value.

#pagebreak()
= The grouped interior term

Let $g$ be the positive Green function on $cal(X)$ at $P$,
with singularity $-log abs(v)$ in a local parameter $v$ at $P$,
and use the meromorphic differential $omega=-2 partial g$.
Its only pole is a simple pole at $P$ with residue one.
On the positively oriented boundary $omega/(2 pi ii)$
is harmonic measure from $P$. Indeed $g=0$ there, so
this form is $-partial_nu g$ times arclength divided by
$2pi$, using the outward normal $nu$.

Let $cal(B)$ be all interior branch points on the cover.
The only possible poles of $K$ are there, of order at
most two since the path has degree at most two at
each vertex. The residue theorem gives
$
 H_(K|_(partial cal(X)))(P)=1+sum_(X in cal(B)) res_X (K omega).
$
In particular the *sum before taking absolute values*
satisfies
$
                 sum_(X in cal(B)) res_X (K omega)
                            =-1+O(exp(-c sqrt(n L))).       quad (6)
$
It cannot be neglected in passing from the boundary
to the center. This is a signed calculation on the
two-equation curve. It says nothing directly about
cancellation on a full simultaneous zero fiber. Even
(5) alone reduces this particular strong curve to
$t=0$ when the third equation is imposed.

The example therefore distinguishes two ways of
grouping. A polynomial endpoint budget is insufficient
for subharmonic transfer here, even allowing records
with many histories. A meromorphic transfer can keep
the value at the launch, but must then account for the
interior terms. The #link("maxwell-angular-packets.typ")[weighted winding calculation]
uses the remaining equation to change the interior terms.
