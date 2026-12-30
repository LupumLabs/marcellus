#set document(title: "Wronskians and subexponential counts near a Coulomb mirror")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.0pt, lang: "en")
#set par(leading: 0.65em, spacing: 0.86em)
#show heading: set text(fill: rgb("#18494a"))
#let mm = link("maxwell-mirror-motion.typ")[mirror motion]
#let mc = link("maxwell-mirror-circles.typ")[mirror circles]
#let mo = link("maxwell-mirror-obstruction.typ")[the pointwise obstruction]
#let masks = link("maxwell-contact-masks.typ")[contact masks]
#let lg = link("maxwell-logarithmic-contacts.typ")[logarithmic contacts]
#let lp = link("maxwell-linear-precision.typ")[linear precision]
#let cc = link("maxwell-contact-curves.typ")[contact curves]
#let ann = link("maxwell-annulus.typ")[the annulus argument]
#let pp = link("maxwell-pencil.typ")[the pencil argument]
#let grad = math.nabla
#let ord = math.op("ord")
#let ii = math.upright("i")
#let av = math.op("Avg")
#let card = math.op("card")
#let re = math.op("Re")

= Subexponential counts near a mirror

Reflect $N$ sites in a plane, taking opposite charges in
each pair. The entire plane has zero potential. On it a
single scalar equation can give an equilibrium curve
of exponential degree. What happens under arbitrarily
small independent motions of the sites and charges?

We give a finite test on the *original* array. With
inverse polynomial geometric and strength margins and
polynomial precision in this test, the count of isolated
equilibria born near the rank-two part of the mirror locus
is at most
$
                       exp(O(N^(2/3) log N)).
$
On boundedly many rational carriers of bounded degree
the bound is polynomial. There is no condition on the
direction or relative scales of the motions. Previous
bounds here from #mm and #mc cost $O(N^2 2^N)$.

For rational sites of polynomial bit size with the stated
geometry the test succeeds with high probability for
independent random paired strengths of either sign. We
also give a global result. With an additional generic
condition on six pairs the same bounds hold in *all of
space*, simultaneously for every sufficiently small
perturbation of a typical paired array.

We count zeros of Wronskians on the original curve
before making a choice of motion. Their large determinants
need only be tested at complex contacts between two
squared distances. An additive comparison there uses
the sum over a whole disk. This avoids requiring a
positive lower bound from a pointwise correction as
in #mo.

The last pages allow even one random scalar to perturb
arbitrary starting strengths in the local result. They
also show how to omit exceptional contacts.

These are paper proofs. The deterministic test can fail,
and the unrestricted signed problem remains open.

#pagebreak()
= The data on a reflection plane

Use $x=(s,v)$ and a normal coordinate $u$. For $N>=3$
use $2N$ sites and nonzero real charges
$
        p_i^plus.minus=(a_i,plus.minus b_i), quad
        q_i^plus.minus=plus.minus frac(c_i,2b_i)
                         quad (1<=i<=N).
$
Write $V$ for the sum of charge divided by distance.
For $x$ real or complex use
$
 g_(i)(x)=(x-a_i) dot (x-a_i)+b_i^2, quad r_i^2=g_i,  H=sum_i frac(c_i,r_i^3), quad
 T=partial_v H partial_s-partial_s H partial_v .
$
The dot product is bilinear. On the real plane use
positive roots. There $H=partial_u V$ and $H=0$ gives
exactly the equilibria. The spatial Hessian has rank two
where $grad H!=0$ on that locus.

Take $L>=log (N+2)$ and require
$
 norm(p_i^+)<=1, quad b_i>=e^(-L), quad
 e^(-L)<=abs(c_i)<=1, quad norm(a_i-a_j)>=e^(-L)
$
for distinct labels. The two common zeros of $g_i,g_j$
will be called their contacts. At each contact $x_0$
require $abs(g_(l)(x_0))>=e^(-L)$ for all $l!=i,j$.

Use a cyclic order with at most $kappa>=1$ edges
crossing each set
$
            {i:abs(g_(i)(x))<=w}, quad x in CC^2, w>=0 .
$
Set $K=kappa L$. By #ann, page four, we can take
$kappa=O(N^(2/3))$ using the upper sites. On boundedly
many real rational curves of bounded degree in rational
parameter order it is $O(1)$, by clearing denominators
and counting sign changes in one variable. Here we
require bounded degree of the parametrizations.

#pagebreak()
= The determinant to test

Use the cover where all radicals are nonzero. Allow a
variable complex vector $A$ in place of $c$ in $H,T$.
Write $G=product_i g_i$,
$m=4(N-1)$ and $D=10(m+1)^2$. Take the $m$ functions
$
             f_(i,l)=frac(l(x),r_i^3), quad
 l in {1,s,v,s^2+v^2}, quad 1<=i<N .
$
In any fixed column order form the single polynomial
$
   Z=G^D det [ r_i^3 T^j f_(i,l) ]_
         (1<=j<=m, (i,l)) .                                 quad (1)
$
Indeed $r_i^(-3)=r_i/g_i^2$. Differentiating with
$partial_s$ or $partial_v$ increases the required
denominator exponent in $G$ by at most one, since the
logarithmic derivatives of radicals have denominator
$g_i$. Applying $T$ increases it by at most four.
Summing $2+4j$ over the rows leaves spare powers of $G$.
Degrees in the coordinates, radicals and strengths are
polynomial in $N$. All these assertions hold also for
smaller minors, including without the column factors
$r_i^3$. In (1) one can cancel these factors columnwise
against $r_i^(-3)$ first by logarithmic differentiation.

At either contact of $i<j$ take $t=r_i$, $w=r_j/t$.
Use all exterior radical choices at the contact and
each $w_0$ with $w_0^3=-c_j/c_i$. Use the analytic germ
through $x=x_0$, $w=w_0$ defined by
$
 g_i=t^2, quad g_j=t^2 w^2, quad
 c_i+c_j/w^3+t^3 sum_(l!=i,j) frac(c_l,r_l^3)=0 .            quad (2)
$
These germs are regular by the computations on pages seven and eight.
Substitute them into (1) at $A=c$.

#pagebreak()
= A deterministic local theorem

For a positive integer $P$ impose
$
           max_(0<=j<=P) abs([t^j] Z) >= e^(-P)              quad (3)
$
at the germs on page three. One can use all the germs.
We give a selection below using only $exp(O(K))$ of them.

*Theorem.* Assume (3). For every compact subset of
the rank-two mirror equilibria there is a neighborhood
of the subset and a neighborhood of the full spatial
array such that every real array in the latter has at
most
$
                     exp(C K) (1+P)                        quad (4)
$
isolated equilibria in the former. The constant $C$ is
absolute. This also bounds the local sum of isolated
complex multiplicities on physical branches. No lower
bound on the Hessian is assumed.

== Which germs are needed

Use the directed cycle and put
$
 Y=product_(i arrow.r j) frac(1+beta r_i/r_j,2), quad
 1-2/N<=beta<=1-1/N .
$
Choose $beta$ so $abs(1+beta z)>=N^(-12)$ for every
exterior edge ratio at every contact, with both signs,
and for every $w_0$ and $1/w_0$ from (2). Such a choice
exists. Each forbidden interval has length at most
$4 N^(-12)$ and there are $O(N^3)$ tests. We may take
$N$ sufficiently large throughout, using #mc for the
bounded sizes.

At a contact call an exterior choice enabled if
$
                  abs(Y_("ext")(x_0))>=exp(-C_0 K) ,               quad (5)
$
using just edges with both ends exterior and a sufficiently
large absolute $C_0$. It suffices
to require (3) for enabled choices, still with all three
$w_0$. The bias and enabled list stay fixed in the proof.

#pagebreak()
= A random and a global theorem

Take fixed $A_0,B>=1$, $L=A_0 log (N+2)$. Impose the
geometric bounds on page two, and suppose the site
coordinates are rational with numerators and denominators
of at most $N^(A_0)$ bits. Take independent $c_i$ with
densities at most $N^(A_0)$ supported in
$e^(-L)<=abs(c_i)<=1$. One may prescribe the signs.

*Random theorem.* For all sufficiently large $N$,
except with probability $<=exp(-N^B)$, (3) holds on
*all* germs for some $P<=N^C$. Here and in the random
results $C$ can depend only on $A_0,B$. The mirror
locus is then almost surely smooth and compact, possibly
empty. Thus (4) gives a bound $exp(C K)$ near the
whole real mirror locus.

*Global theorem.* For this part require also that the
vectors $(1,a_i,norm(p_i^+)^2)$ span $RR^4$, and that
for some six labels the gradients of
$
  frac(1,2 b_i) (frac(1,norm(X-p_i^+))-
                     frac(1,norm(X-p_i^-)))
$
span $RR^3$ at every real $X=(x,u)$ with $u!=0$
away from those six pairs. Both are generic conditions, as explained below.

Then with the same probability guarantee, *all* arrays
sufficiently close to the paired array have at most
$exp(C K)$ isolated real off-site equilibria in all of
space. The perturbations need not respect the plane,
pairing, heights, signs beyond local persistence, or
arithmetic restrictions. A common positive radius can
be taken over a set of paired arrays of the stated
probability at fixed $N,A_0,B$. No effective size for
that radius is claimed.

We begin with the deterministic result.

#pagebreak()
= What to count on the real curve

Take first the rank-two arcs of projected degree
greater than $10 000 N$, in the projective coordinates
$(1,s,v,s^2+v^2)$. The hypotheses of #mm hold. Two
whole pairs cannot be collinear by projected separation.
Three whole pairs on a circle would give three simultaneous
distance zeros on the plane by taking the center plus an
imaginary radius along the normal to that circle.

On these arcs the $m$ functions $T f_(i,l)$ are linearly
independent over constants. Indeed a relation gives a
constant first variation in #mm, pages five to eight,
with the last label's form zero. All forms agree, hence
are zero. Real and imaginary parts suffice for complex
coefficients. In particular (1) does not vanish
identically on any such arc by the analytic Wronskian
criterion. A nonzero tangent derivation changes an
ordinary Wronskian only by a nonvanishing factor.

By pages nine to thirteen of #mm it suffices to bound,
uniformly in a nonzero real linear combination of
$T f_(i,l)$, the sum of its real zero orders on these
arcs. Indeed the moving comparison mirror can use the
last pair. The limiting normalized variation has zero
last form and some other form nonzero. The derivative
on the real curve differs from this combination by a
local unit. One limiting direction works simultaneously
near the compact set in that argument. Its Rouché
counts include complex multiplicities. The zero
comparison error case contributes no isolated roots
near the smooth arcs.

By pages three to six of #mc every other rank-two arc
for large $N$ is a line or circle. Page nine there checks the quartet
pattern for precisely the mirror hypotheses, without
additional restrictions on triples or quintuples. Those
arcs cost a polynomial by the conic part of that proof.
The two subcollections are closed in the compact set.

#pagebreak()
= Uniform coordinates at a contact

Throughout the comparison allow
$
             1/N<=abs(A_i/c_i)<=N
$
and even a factor two extra in local estimates. Write
$E=exp(C L)$ for an upper bound, increasing the absolute
constant as needed. Use
$
 S=norm((1,s,v,s^2+v^2)), quad d=min_i abs(g_i)/S
$
with the Hermitian norm. On $H=0$ the second smallest
$abs(g_i)$ is at most $E$ times the smallest by the
triangle inequality.

When $d$ is small enough, say $d<exp(-C_1 L)$, these
two labels $i,j$ determine a unique nearby contact.
Here are the details. Translate and rotate in the real
plane so $a_i=(0,0)$, $a_j=(a,0)$, $a>=e^(-L)$, changing
$S$ by at most constant factors. The equations give
$
   s=s_0+O(E d S), quad s^2+v^2=-b_i^2+O(E d S),
   quad s_0=frac(a^2+b_j^2-b_i^2,2a) .
$
Thus $abs(v)<=E(1+d S)$ as well, so $S<=E$ by absorption.
At the contact $v_0=plus.minus ii sqrt(s_0^2+b_i^2)$.
The two values differ by at least $2 e^(-L)$, so the
distance to one of the contacts is $O(E d)$. The two
coordinates $g_i,g_j$ have independent differentials
there with inverse bounded by $E$. All exterior $abs(g_l)$
are between $1/E$ and $E$ nearby by page two.

Consequently (2), using $A$ in place of $c$, gives
three disks per exterior choice of signs at each contact.
The next page details their uniform sizes. All centers,
coefficients of bounded order in the local equations,
and inverse derivatives needed for implicit solution
are controlled even on the indicated strength annuli.

#pagebreak()
= The disks and their sizes

Use the signed exterior roots continued from $x_0$.
At $t=0$ the derivative of (2) in $(s,v,w)$ is block
diagonal with last entry $-3 A_j/w_0^4$, now using
$w_0^3=-A_j/A_i$. Its inverse is bounded by $E$.
The three cube roots have sizes and mutual distances
between $1/E$ and $E$. On neighborhoods of radius $1/E$
the equations have second derivatives bounded by $E$,
by the exterior margins and the formulas on page three.
Thus on a common disk of radius
$
                       r_0=exp(-C_2 L)
$
we have implicit solutions, holomorphic on a neighborhood
of the closed disk, with
$
      norm(x-x_0)<=E abs(t)^2, quad abs(w-w_0)<=E abs(t)^3 .
$
For example multiply the equations by the inverse base
derivative and iterate the identity minus this normalized
map on a small ball. The derivative bound is at most
one half after shrinking by $1/E$, and the center moves
by $O(E abs(t)^2)$. The last equation improves the
estimate on $w$.

Conversely for $d$ small enough the two small distances
are comparable up to $E$, so $1/E<=abs(w)<=E$.
The last equation then forces $w$ close to one of the
three cube roots by the same bound. Hence all such
lifts occur on these disks, with unique choices for
each lift. Use each unordered pair only once.

On every disk $Z$ is bounded by $exp(N^C L)$, and
the same holds for the determinants below with bounded
column coefficients. Indeed clearing denominators as
on page three uses polynomial degree. The sum of absolute
coefficients grows by a factor at most $exp(N^C)$ at
each differentiation and clearing step by the product
rule and the fixed degree distance formulas. Taking
the determinant preserves such a bound with an increased
power. The spare powers of $G$ make each cleared
determinant zero at $t=0$.

#pagebreak()
= Choosing one flag of functions

Make a real linear change of the ordered list
$A_i f_(i,l)$ by a matrix with entries of modulus at
most one, writing $psi_1,...,psi_m$ for the new list.
Use the cleared prefix Wronskians
$
 Z_k=G^D det [ T^j psi_a ]_(1<=j,a<=k),
                                     quad 1<=k<=m .           quad (6)
$
They are invariant under simultaneous sign changes
$A_i mapsto -A_i$, $r_i mapsto -r_i$, for any labels.
The column factors $A_i$ ensure this even after mixing.

Take $rho=exp(-C_3 N^2 L)$ with $C_3$ sufficiently
large, and use the original strengths for the moment.
On each enabled disk there is a point of $abs(t)=rho/2$
at which
$
                  abs(Z)>=exp(-R), quad R=(N+L)^C (1+P) ,
$
by (3) and Cauchy's inequality, since the cost in the
negative logarithm is at most $P(1+log(2/rho))$.
Only the power of $N+L$ in $R$ may increase. At that point, before mixing, the
full matrix $[T^j (c_i f_(i,l))]$ has determinant of
modulus at least $exp(-R)$ as well. Indeed multiply (1)
by $G^(-D)$ and the column factors $c_i/r_i^3$. All
these factors and the entries are bounded above by
$exp(R)$ and the factors are bounded below by $exp(-R)$.
This follows from the bounds for the two small radicals
and the exterior ones.

For every $k$ some minor in the first $k$ rows thus
has modulus at least $exp(-R)$ by Laplace expansion.
The mixed $Z_k$ evaluated there is a polynomial of
degree $k$ in the mixing entries, with a coefficient
of modulus at least $exp(-R)$. Indeed that minor times
$G^D$ occurs as a coefficient. We can make all these
values large enough at once.

#pagebreak()
= A small value estimate

We record the elementary bound used here and later.
Let a complex polynomial of degree at most $d>=1$ in
$r$ real variables have some coefficient of modulus
at least $e^(-a)$, $a>=0$. Suppose the set where its
modulus is at most $e^(-b)$ in $[-1,1]^r$ has normalized
Lebesgue measure $mu>0$. Then
$
       b<=a+C r d (r+log(d+1)+log(1/mu)).                   quad (7)
$
In one variable choose $d+1$ points of the set with
separation at least $mu/(2d+2)$ by successive deletion
of short intervals. Lagrange interpolation bounds every
coefficient by
$e^(-b)(C (d+1)/mu)^(C d)$. In more variables take
fibers of normalized length at least $mu/2$ in the last
coordinate. Their bases have measure at least $mu/2$.
Apply the one-variable bound on each such fiber to the
coefficient polynomial containing the designated term.
Repeat, halving the measure threshold at each step.
This proves (7).

Apply (7) with independent uniform mixing entries.
For one chosen evaluation and prefix the probability of
modulus below $exp(-R)$, after increasing that power,
is at most $exp(-N^2)$. There are at most
$6 N^2 2^N m$ choices. The mixing matrix can also be
required invertible since this holds almost surely.
Fix one such matrix. We have proved that on every
enabled disk for the initial strengths, for every $k$,
$
              max_(abs(t)=rho/2) abs(Z_k)>=exp(-R).          quad (8)
$
These inequalities persist with a factor of one half for
sufficiently close strengths. Here the sites stay fixed,
the exterior choices remain exactly the same, and the
three internal choices continue separately. The bias
inequalities on page four for internal ratios also
persist up to a factor of one half.

#pagebreak()
= An artificial constant at every contact

For a fixed prefix consider the system on the radical
cover
$
                 H=0, quad Z_k=eta                            quad (9)
$
with an arbitrarily small generic complex $eta!=0$.
We use generic initial $A$ arbitrarily close to $c$
and satisfying (8) up to the stated factor. Use
annuli of relative radii $1/N,N$ about these moduli,
which are covered by the enlarged local estimates.
The new constant is independent of strengths at every
contact because $Z_(k)(0)=0$ in the disk variable.
This makes the logarithmic cost the same throughout
the comparison.

The maximum number of simple solutions of (9) as
strengths vary for fixed $eta$ is at most
$
                         2^N N^C .
$
Indeed the $N$ radical equations have degree two and
the remaining two equations have polynomial degree
after clearing on the open cover. Use affine Bézout
on isolated solutions. As on page three of #ann, the
maximal simple count holds off a proper algebraic
exception by constructibility and persistence. Use a
sign invariant good set by intersecting sign translates.
On it the simple solutions are locally holomorphic,
with no further simple solutions. We only sum over
simple solutions. For generic strengths the curve
$H=0$ is smooth and a generic level of $Z_k$ on it
has only simple solutions, possibly none. For clarity,
the incidence $H=0$ is smooth by a strength derivative.
Regular values of its strength projection are generic
by Sard and constructibility. On each smooth fiber
the critical values of a regular function form a finite
set, including its constant components. Equivalently
one can apply Sard to the joint projection with $eta$.

Thus for generic $eta$ the good strength set can also
require absence of nonsimple solutions. This last
condition is useful for counting every zero on the
small disks at the initial input.

#pagebreak()
= A bounded comparison outside the disks

Here is the logarithmic argument in detail, following
#lg. For any set of retained cycle edges $I$ write $Y_I$
for the corresponding product. Uniform independent sign
changes $sigma$ give
$
 av_sigma abs(Y_I (sigma r))^2
          <= 2^(1-card I) exp(C kappa log (b_2/b_1))          quad (10)
$
if all incident squared distance moduli are in
$[b_1,b_2]$, $b_1>0$. Indeed relative signs are independent
on a path forest and conditioning on one product for
the whole cycle costs at most two. Each independent
factor has mean square at most
$max(1,abs(g_i/g_j))/2$ on an edge $i arrow.r j$.
Integrate the crossing bound against $d w/w$ between
the extreme moduli. The same estimate holds upon a
common rescaling of these moduli. In particular the
number of enabled disks over all contacts is $exp(O(K))$
by (5) and the exterior bounds.

Take $tau=exp(-C_4 L)$ sufficiently small after $r_0$
and before choosing $C_3$ in $rho$. Use the weight
$
                 U=(3K+log abs(Y))_+
$
except that on $d<tau$ set it to zero on disabled
choices. The positive part is taken as zero at $Y=0$.
This gives a continuous subharmonic weight on local
holomorphic branches. Indeed the choice is locally
constant in the inner region. On the collar
$tau/2<=d<=2tau$ exterior factors have total change
of log modulus at most one from the contact, by the
bias bound and $norm(x-x_0)<=E d$ from page seven.
There are at most four other factors. On the collar
their product is bounded by $exp(C_5 L)$.

Take $C_0>C_5+5$ in (5). Thus disabled choices already
have zero weight throughout this collar.

#pagebreak()
= Subtracting one logarithm per disk

Write $S_U$ for the sum of $U$ over a good fiber.
At $d>=tau$ use (10) and $U<=e^(6K) abs(Y)^2$.
By joint sign changes of strengths and radicals the
sign average of this outer contribution is at most
$exp(C K)$, including the algebraic count on page eleven.

On an enabled inner disk let $b$ count the directed
edges entering its two labels from outside. There is
at least one and at most two. Only these factors can
grow like $1/abs(t)$ and all other factors are bounded
by $exp(C L)$ each. Hence
$
                 U<=b log frac(r_0,abs(t))+R .
$
By Jensen's formula for $Z_k-eta$ on the disk,
$
 sum_(abs(t)<r_0, Z_k=eta) log frac(r_0,abs(t))
                 <= log frac(1,abs(eta))+R .
$
The constant coefficient is $-eta$ and the upper
bound on page eight applies on the whole circle.
Use increasing radii if necessary. All inner lifts
lie on the indicated disks and the summands are
nonnegative. Subtract
$
            J=sum_("enabled disks") b log frac(1,abs(eta)).
$
This is independent of the moving strengths, since all
three internal choices are included. The positive part
$(S_U-J)_+$ is separately subharmonic on good inputs,
bounded above by the outer contribution plus $R$ times
the number of enabled disks and enabled inner solutions.

For each inner solution at a good strength the fraction
of sign changes making it enabled is at most
$2^(-N) exp(C K)$ by (5) and (10) on its exterior
labels at the contact. Consequently
$
                  av_sigma (S_U (sigma A)-J)_+
                         <= R exp(C K) .                     quad (11)
$

#pagebreak()
= Recovering the subtraction at the start

At the chosen good initial strengths the left side
without averaging, $(S_U-J)_+$, is at most $R exp(C K)$
as well. Indeed use the annulus comparison of #lg,
page thirteen, separately for each coordinate.
On an annulus of radii $1/N,N$ a nonnegative
subharmonic function with opposite-point average
bounded by $M$ is at most $(1+4/(N+1)) M$ at one.
The finitely many deletions on a line through a good
input are harmless by boundedness. Removing averages
one at a time costs at most $e^4$ in total.

On each enabled disk at the initial strengths (8)
gives a point on $abs(t)=rho/2$ where $abs(Z_k-eta)$
is at least $exp(-R)/4$ for all sufficiently small
$eta$. The circular mean of its log modulus on
$abs(t)=rho$ is thus at least $-C R$. Indeed subtract
an upper bound $R$ making the logarithm nonpositive,
then use the submean inequality with Poisson density
at least $1/3$ from the chosen point. Jensen now gives
$
 sum_(abs(t)<rho, Z_k=eta) log frac(rho,abs(t))
                  >= log frac(1,abs(eta))-C R .
$
All these zeros correspond to distinct simple inner
lifts by the good input and the uniqueness on page eight.
Each contributes
$
                 U>=b log frac(rho,abs(t)).
$
To see this, the exterior product loses at most one in
log modulus from (5). Internal factors have a polynomial
lower bound by the bias at the initial strengths, using
the small change of $w$ from $w_0$. Leaving factors
stay above $1/4$ in modulus. Each entering factor is
at least $e^(-C L)/abs(t)$. These costs are absorbed
by the choice of $rho$.

The inner contribution is therefore at least
$J-R exp(C K)$, increasing $R$. The entire *outer*
contribution at the initial strengths is at most
$R exp(C K)$.

#pagebreak()
= Zeros on the physical curve

Return to $A=c$. On each smooth real high-degree arc
count zeros of any one $Z_k$ with their orders. All
prefixes are nonzero as functions by page six. The
bound just obtained implies that the sum of these
orders is at most $R exp(C K)$.

Indeed take any finite selection of these zeros.
For small generic $eta$ their orders are retained
as numbers of simple complex solutions of (9) nearby,
by local holomorphic parameters and Rouché. These
solutions persist at good initial strengths arbitrarily
close to $c$. They have $d>tau$ since at physical
points $d>=exp(-C L)$, by the heights on a bounded
ball and the leading quadratic outside. At positive
radicals the arithmetic-geometric mean gives
$abs(Y)>=beta^(N/2)>=e^(-2)$ for $N>=4$. Thus the nearby solutions each
have weight at least one for sufficiently large $N$.

We also need the number of singular real points of $H=0$
in the closures of these arcs. This number is at most
the same bound using $Z_1$. At each such point $T=0$
and $Z_1=0$. On a complex curve branch containing
approaching smooth points of the indicated arcs,
$Z_1$ is nonconstant. In a local normalization parameter
its zero therefore supplies at least one nearby level
point for small generic $eta$. The branch away from the
point is smooth and reduced for $H$, since $d H!=0$
on the approaching arc. Shrinking, this follows also
from isolation of zeros of a nonzero analytic function
on a branch. We can choose the level point simple and
away from other branches. Perturb strengths as before.
This works simultaneously for any finite list, even
if other components of the curve have constant $Z_1$.

All these local level comparisons use the very same
fixed mixing matrix. The smallness of $eta$ or of the
final change in strengths may depend on the selected
zeros. Neither enters their resulting count.

#pagebreak()
= From Wronskians back to motions

The number of connected components of the smooth
high-degree real locus is at most $R exp(C K)$.
Each compact component has a zero of $Z_1$ by taking
an extreme value of $psi_1$. Each other component
has an end at infinity or at a singular real point
as on page fifteen. Indeed at any finite regular limit
point there is just one local arc, which stays in the
same component. For any finite selection of components
use a large circle and small circles around the finitely
many singular limit points, crossing each selected
noncompact component. The radii can be chosen to
avoid whole arcs of $H=0$ since $H$ is algebraic and
not identically zero.

Each such circle costs polynomially many intersections.
Parametrizing rationally and adding the missing point,
$H$ becomes a sum of $N$ functions with logarithmic
derivatives rational of bounded degree and no real
poles in the finite chart. The calculation in
#pp, pages two and three, gives the bound. Equivalently,
factor the terms from their Wronskian columns. The
remaining rational determinants have polynomial degree.
Choose an independent sublist spanning the terms,
cut at its initial Wronskian zeros and apply Rolle.

On the smooth high-degree locus now cut at the real
zeros of all the $Z_k$. These cuts and their total
orders cost $R exp(C K)$. Off the cuts the Wronskians
of $T psi_1,...,T psi_m$ never vanish. Successively
divide by the first function and differentiate. The
new prefix determinants are the old ones of one
larger size divided by powers of the first function,
by the product rule. Rolle with multiplicity bounds
any nonzero combination by $m-1$ zeros per interval.
At a cut point its order is at most $m-1+ord Z_m$
by replacing one column of the full determinant by
the combination. This proves the required total
order bound. Since powers of $N+L$ are absorbed by
$exp(C K)$, page six proves (4).

#pagebreak()
= Specialization to three labels

We next prove the random theorem. We must exhibit a
coefficient of (1) in (2) with controlled order and
size as a function of the strengths. It would be costly
to use the field generated by *all* the radicals at a
contact. The column factors in (1) will avoid this.

Fix the contact of $i,j$. Keep three strengths, those
of $i,j,N$, adding any third label if $N$ was already
in the pair. Call the third label $h$. Set the other
strengths to zero. In this specialization take the
three retained ones algebraically independent over
the algebraic closure of the field of site data.

First use just these three radicals on the complement
of their distance divisors. The resulting surface is
smooth and irreducible since each $g_l$ is an irreducible
affine conic, and the three distinct divisors prove
square class independence. Its section $H=0$ is an
irreducible curve by the Bertini argument on pages
sixteen and seventeen of #cc. To check the dimension
needed there, $g_i/g_h,g_j/g_h$ are local coordinates
at either contact of $i,j$. Taking roots and powers
preserves algebraic independence. Thus the map by
the three reciprocal cubes has two-dimensional image.
In particular the generic section argument applies
to our fixed sites. The curve is smooth on this open
cover by generic smoothness, or by the strength
projection on page eleven.

At each pair contact within the three labels all
three choices of ratio in (2) occur on this one
curve. Indeed each punctured germ solves the open
equation. For each pair the projected curve therefore
approaches both contacts with all three slopes
$
                      g_j/g_i -> w_0^2 .
$
Here and on the next page the pair names can be
permuted within the core.

#pagebreak()
= Independence on the three-label curve

Suppose a form $M$ in $1,s,v,s^2+v^2$ vanishes at
both contacts of two labels. Then it lies in the span
of their $g_i,g_j$, since evaluation there has rank
two. If on the above germs it is $O(t^3)$, the three
distinct slopes force it to vanish as a form.

For the core, a sum $sum_l M_l/r_l^3$ constant on the
curve has all three $M_l$ proportional to the strengths
with a common form. Indeed subtract $(M_j/c_j) H$.
At the contact of $i,j$ this gives
$M_i-(c_i/c_j) M_j=O(t^3)$, so the assertion follows
for each pair. The constant is zero.

Each other label $a$ has a simple zero of $g_a$ on
the core curve away from the distance divisors of
*all* other labels. To verify this, restrict first to
the smooth conic $g_a=0$ with the finitely many other
distance zeros deleted and adjoin the core radicals.
The ratio $g_i/g_j$ is nonconstant, by the two distinct
sets of contacts on that conic. With just $c_i,c_j$
nonzero a general ratio of strengths thus gives a
simple zero of $H$ there, by the finite exceptional
values of a nonconstant algebraic function on a curve.
This transverse solution persists when all three
strengths vary. The condition is constructible over
the site field, so it holds at the algebraically
independent triple.

These simple zeros give independent exterior square
classes over the core curve field. On adjoining all
exterior radicals, flip their signs one at a time
in any constant relation among the $f_(i,l)$ and
the constant function. Each exterior form must vanish
on the projected curve, hence as a form by the first
paragraph. The remaining core relation is zero since
the label $N$ was omitted and is in the core.

#pagebreak()
= A polynomial order in every contact disk

The preceding independence holds on every open arc
of the lifted core curve by its irreducibility. Hence
the $T f_(i,l)$ are independent and the determinant
(1) is nonzero as a function on every contact germ.
Here $T$ is tangent and nonzero on the smooth open
curve, and we only need the punctured germs.

After specialization, (1) can be written as a polynomial
of degree at most $N^C$ in $x$ and the three core
radicals. In fact $r_i^3 T^j f_(i,l)$ is obtained by
iterating
$
              B mapsto T B-frac(3 T g_i,2g_i) B
$
starting at $l$. No radical from outside the core
appears in $T$. The denominator bound on page three
also holds in this computation.

In the five variables $(s,v,t,w,r_h)$ the four
equations
$
 g_i=t^2, quad g_j=t^2 w^2, quad r_h^2=g_h,        (c_i w^3+c_j) r_h^3+c_h t^3 w^3=0
$
are nonsingular in the four variables other than $t$
at the center. Upon adjoining the specialized polynomial
(1), with $r_i=t$, $r_j=t w$, that center is an isolated
zero. Its local multiplicity equals the order in $t$.
Affine Bézout bounds this by $N^C$ since the four
degrees are bounded by a constant.

Consequently for each contact, exterior choice and
internal cube root there is an order $d<=N^C$ for which
$[t^d] Z$ is nonzero as a function of the three retained
strengths. In particular the estimate on the order does
not use the $2^(N-3)$ choices of exterior signs in a
degree bound.

#pagebreak()
= A coefficient of controlled size

Write $c_l=z_l^3$ with $z_l$ real, and
$w_0=-omega z_j/z_i$ for a fixed cube root of unity
$omega$. Before specialization $[t^d] Z$ is a Laurent
polynomial in the $z_l$, with negative powers only for
$i,j$, and all exponent sums in absolute value bounded
by $N^C$. Here is a verification.

Use the first two polynomial equations of (2), multiply
its last equation by $w^3$, and include the exterior
equations $r_l^2=g_l$, clearing exterior denominators
in the last equation. At the center the inverse linear
system uses only Laurent monomials in $z_i,z_j$ and
constant site and radical data. Indeed the distance
rows solve successively for $x$ and the exterior
radicals. The last row then uses $3 c_i w_0^2$ times
the nonzero exterior denominator. After shifting the
center, a positive Taylor order is obtained by applying
this inverse to sums of products of earlier positive
orders. Each term with no explicit positive power of
$t$ uses at least two earlier orders. Thus a fully
expanded term at order $d$ uses $O(d)$ such steps.
One can see this as a tree. Nodes using a positive
power of $t$ number at most $d$, including all leaves.
The other nodes have at least two children. The same
degree bound follows after substitution into (1).

Now use only terms independent of all $z_l$ outside
the core. Their sum is precisely the specialization
on page nineteen, which is nonzero. Its coefficients
lie in a number field of bounded degree generated by
the contact, the one exterior core radical at it and
$omega$, since the site data are rational. No other
exterior radicals are needed by the recurrence on
page nineteen.

#pagebreak()
= Heights and probability

In this last field the nonzero specialized coefficients
have modulus at least $exp(-N^C)$. We give the size
details. The contact is determined by a rational line
and a quadratic, and adjoining the third core radical
and $omega$ costs bounded degree. In these formulas
and their fixed size inverse matrices, all denominators
can be cleared by integers at most $exp(N^C)$ to obtain
algebraic integers with all conjugates at most
$exp(N^C)$ in modulus. This follows by the quadratic
formula and the field norm for inverses. Use a joint
clearing integer, also including the polynomially many
rational site coordinates.

The specialized determinant computation uses polynomial
degree in those data. The product rule, determinant
expansion and clearing powers of $G$ produce at most
$exp(N^C)$ terms of polynomial length by the same
bounds as on page eight. In the four fixed equations
on page nineteen each node of the Taylor recurrence
has bounded degree and a bounded number of choices of
monomial. The trees on page twenty have polynomial
size, so even listing their orders and choices costs
at most $exp(N^C)$ terms. Thus an increased polynomial
power of the joint integer clears every coefficient,
with conjugates still at most $exp(N^C)$. Taking the
norm gives the claimed lower bound.

Multiply the original Laurent polynomial by a monomial
in $z_i,z_j$ clearing the negative exponents. This
does not enlarge its values on the real cube and it
has the controlled coefficient just proved. The $z_l$
have densities bounded by $3 N^(A_0)$ by change of
variable. Apply (7) on the cube, allowing the factor
$(6 N^(A_0))^N$ converting normalized volume to
probability. For sufficiently large $C=C(A_0,B)$
the probability of modulus below $exp(-N^C)$ is
at most $exp(-N^(B+2))$ per germ. Sum over fewer
than $6 N^2 2^N$ germs. This proves (3) with polynomial
$P$, with room in the failure probability.

#pagebreak()
= The real locus and the six-site condition

Almost surely $sum_i c_i!=0$. Then $H=0$ is compact
on the real plane by expansion at infinity. Its
smoothness almost surely follows by Sard applied to
the incidence as on page eleven. This proves the
local random theorem.

For the global result the rank condition on six
labels holds on a nonempty polynomial open set of
their site coordinates. Indeed fix $X=(x,u)$ with
$u!=0$ and a real unit vector $e$. The requirement
that a single paired gradient on page five be
perpendicular to $e$ has dimension at most two in
the three upper site coordinates. It is semialgebraic
and a nonidentical analytic equation on the connected
upper half-space with a possible singular site removed.
Approaching the matching site at $X$ or at its reflection
makes the component unbounded along a suitable direction.
The parameters $X,e$ have dimension five. Thus the
bad incidence of six sites has dimension at most
$5+6 dot 2<18$. Its projection is contained in a proper
algebraic set by semialgebraic dimension. The spanning
condition in four dimensions is generic as well.

For example fix six rational sites satisfying these
two generic conditions strictly inside the unit ball,
with upper projections in general position. Add
rational points
$
                  (t,t^2,1/4), quad 0<t<1/4 ,
$
keeping all projected triples noncollinear. Start
with the six projections off the parabola. Choose
successive parameters on a grid of polynomial size,
avoiding the finitely many prohibited lines, at most
$O(N^2)$ each step. Then no three of the $g_i$ have
a common zero, since three noncollinear projected
centers would give a real solution by subtraction.
The nonzero margins are inverse polynomial by bounded
degree algebraic arithmetic with polynomial heights.
Here $kappa=O(1)$.

#pagebreak()
= Confinement away from the mirror

For the global theorem we show, except with probability
$<=exp(-2N^B)$, that the base off-plane equilibria are
regular and polynomially many. In these estimates $E$
denotes a number of size $exp(N^C)$, with $C$ increasing
between uses. Radii and thresholds can use powers of two
with polynomial bit size.

First $abs(sum_i c_i)>=1/E$ except with probability
$<=exp(-N^(B+2))$ by varying one strength. The total
charge vanishes and the dipole is $(0,0,sum_i c_i)$.
Outside a ball of radius $R<=E$ with suitably increased
power there are no zeros. Indeed the gradient of the
dipole term has norm at least $abs(sum_i c_i)/norm(X)^3$
and the remainder is $O(N^C/norm(X)^4)$ by Taylor
expansion. Around the sites, balls of inverse polynomial
radius are free of zeros by the single charge term and
the separation and strength bounds.

On the planar disk $norm(x)<=R$ the coefficient matrix
of $(H,grad H)$ in $c$ has a three-column determinant
of modulus at least $1/E$. Multiply column $i$ by
$g_i^(5/2)$, obtaining
$
          (g_i,-3(s-a_(i,1)),-3(v-a_(i,2)))^top .
$
These are obtained from the spanning vectors on
page five by a three by four matrix with a constant
nonzero maximal minor and entries bounded by $E$.
Use four independent rational columns, whose inverse
is bounded by $E$ by the bit hypothesis. This proves
the determinant bound by taking minors.

At fixed $x$ the probability that all three entries
have modulus below $delta$ is at most $E delta^3$,
conditioning on all other strengths. Their spatial
derivatives are bounded by $E$. A net of mesh
$delta/E$ on the disk costs $E delta^(-2)$ points.
Thus, except with probability $<=exp(-N^(B+2))$,
their joint norm stays above $1/E$ with an increased
power, by taking $delta$ sufficiently small.

#pagebreak()
= An off-plane derivative bound

By oddness, for small nonzero $u$ the three entries
$
      partial_u V, quad u^(-1) partial_s V, quad
                            u^(-1) partial_v V
$
equal $(H,grad H)$ up to errors $O(E u^2)$ on this
disk, by the lower bounds on the heights. Thus all
off-plane equilibria are in a fixed compact region
with $norm(X)<=R$, site distances and $abs(u)$ at
least $1/E$.

On this region some triple of the six paired gradients
has determinant at least $1/E$ in modulus, increasing
the power again. To see the quantitative bound, minimize
the sum of squares of the twenty determinants. It is
enough to enlarge the domain to retain only the six
site exclusions along with the ball and normal cut.
The minimum on a nonempty region is positive by the
rank hypothesis, which includes sites of omitted labels.

This calculation uses a bounded number of variables,
even though the exclusion radii can depend on all the
data. The squared distances are quadratic and their
positive square roots are specified by equations and
strict sign conditions. The six sites, cutoffs and
outer radius are rational with polynomial bit size.

The minimum is defined by a fixed real closed field formula
with the sites and cutoffs as parameters. Quantifier
elimination once in this fixed format gives a finite
list of polynomial sign tests. This unique value
is a root of a specialized nonzero polynomial. Clearing
the rational parameters costs polynomially many bits,
giving the claimed lower bound by the elementary bound
for a nonzero root.

#pagebreak()
= Conditioning at every off-plane zero

Write $F=grad V$. Cover the compact region by the twenty
choices of a three-column matrix $D_*$ of paired gradients
with $abs(det D_*)>=1/E$. Freeze the strengths outside
the triple. On that part of the region solve $F=0$
uniquely for the remaining strengths as a function
$c_*=Phi(X)$. This is a smooth map in a neighborhood
of the part being used. At its solutions
$
                D Phi= -D_*^(-1) D_X F ,
$
where $D_X$ holds the strengths fixed.

On the subset with allowed strengths and
$sigma_"min"(D_X F)<=epsilon$ the absolute Jacobian
of $Phi$ is at most $E epsilon$, by the determinant
bound and the upper derivative bounds from the distance
cuts. By the area formula the three-dimensional volume
of the image is at most $E epsilon$, absorbing the
volume of the ball of radius $R$. This includes the
singular image. Conditioning, integrating and summing
over the triples gives probability at most $E epsilon$
that even one such zero occurs there. All bounds used
fixed regions and thresholds. Taking $epsilon=1/E$
with a further enlarged power gives failure probability
at most $exp(-N^(B+2))$.

At these off-plane equilibria
$
       sum_(i,plus.minus) frac(abs(q_i^plus.minus),
                           norm(X-p_i^plus.minus)^3)<=E .
$
Thus the relative smallest singular value of the
derivative is at least $1/E$. Page one of #lp now
bounds their number by $N^C$. This concludes the
probability estimate for the unperturbed off-plane
roots.

The strengths are randomized only once. No estimate
in this calculation restricts the directions of motion
allowed after the paired array has been chosen.

#pagebreak()
= All of space under perturbation

Each base off-plane equilibrium has a neighborhood
containing at most one equilibrium for nearby arrays
by the implicit function theorem. The mirror locus is
compact and smooth on the event just proved, so the
deterministic theorem applies to the entire locus.
The site exclusions persist after shrinking. It remains
to check infinity, since the moving total charge need
not vanish.

For any nearby spatial array with sites $p$ and charges
$q$ write $y=X/norm(X)^2$ and
$
           U(y)=sum_p frac(q_p,
               sqrt(1-2 p dot y+norm(p)^2 y dot y)).
$
The potential is $norm(y) U(y)$ and inversion is a
local diffeomorphism off zero. The gradient equation
becomes
$
                   y U + norm(y)^2 grad U=0 .
$
At the original array $U(0)=0$ and $grad U(0)$ is
the nonzero dipole. Near zero a real solution other
than zero must have $y=z grad U(y)$ with $z$ small.
Solve this implicitly for $y$ in $z$ and the data.
The remaining equation
$
                         U+z norm(grad U)^2=0
$
has derivative $2 norm(grad U(0))^2$ at the base
point. There is at most one such solution in a common
exterior neighborhood for nearby arrays. The remaining
compact set away from all chosen neighborhoods has no
zeros by continuity. This proves the global count.

The radius of perturbation can be made common at
fixed $N,A_0,B$. There are finitely many possible
rational site tuples. For each tuple the successful
strengths above contain a compact subset losing at
most $exp(-2N^B)$ additional probability, uniformly
over the allowed densities. Indeed use inner regularity
in the strength cube with the common density bound
$N^(A_0 N)$. The tests are measurable, using finite
jets, continuous extrema and semialgebraic conditions.
A finite subcover by half-sized perturbation balls
now suffices, with the same count on each fixed site
tuple. The available failure probabilities prove the
assertion on page five.

#pagebreak()
= What geometry cannot supply

The determinant test can fail even on separated rational
sites with comparable strengths. On the reflection plane
take groups of two labels, with projected positions
$(z_j,a)$ and $(z_j,-a)$ and common height $b>0$.
Take coefficients $1,-1$ in each group. For example
choose $a=b=1/4$ and equally spaced $z_j$ in $[0,1/4]$.
At a fixed sign on each group use equal radicals along
the straight line $v=0$. Then $H$ vanishes on the line
and the two corresponding $g_i$ are identical there.

There is no triple contact. For three projections with
two distinct second coordinates, noncollinearity forces
a common zero to be real, which is impossible. For three
with the same second coordinate, two different midpoints
would be required for $s$. All geometric margins are
inverse polynomial by the rational formulas. Along the
line the common quadratics $(s-z_j)^2+a^2+b^2$ have
distinct simple roots from group to group. At such a root
we have a contact germ (2) with ratio one, by uniqueness
of the implicit solution. On the punctured germ $T$ is
tangent to the line wherever $d H!=0$ and zero otherwise.
The two columns from a common group with the same
numerator are dependent there. Use a group not containing
the omitted label. Thus (1) vanishes identically.

These germs can even be enabled. Order by increasing
$z_j$, keeping groups consecutive, and take exterior
square roots with positive real part. At a contact the
exterior squares have positive real part and arguments
monotone on each side of the deleted group. Thus the
total variation of root arguments on the remaining path
is bounded, with each jump at most $pi/2$. For ratio $z$
the factor modulus is at least
$sqrt(beta abs(z)) cos(arg(z)/2)$. The cosines therefore
cost a bounded factor and the moduli telescope, losing
at most a polynomial by the margins. This gives (5)
with large $C_0$. No converse to
(3) is asserted. The proof leaves open a bound uniform
over arbitrary strengths near general mirrors. It also
leaves open the effects of escaping the geometric
margins and of approaching singular points on the
mirror itself.

#pagebreak()
= A single random parameter

Return to the geometry and bit bounds of page five.
Now take *arbitrary fixed* real strengths $c_i$ satisfying
page two, with no arithmetic assumption on them. Pick
$
       lambda_i=frac(1,4)+frac(i,4N), quad
       0<delta<=1/2, quad M=log(1/delta).
$
There is an integer $D_0<=N^C$ depending only on $N,A_0$
such that the following works. Use just one uniform
$t in [0,delta]$ and put
$
     c_(i)(t)=c_i product_(a=0)^2
                    (1+lambda_i t^(D_0^a))^(-3) .             quad (12)
$
The relative changes are $O(delta)$. The new strengths
obey page two with $L$ increased by an absolute constant.

*Theorem.* Except with probability at most $exp(-N^B)$,
the perturbed paired array obeys the deterministic local
theorem with bound
$
                          exp(C K) (1+M) .                    quad (13)
$
Thus starting with any strengths, after the one change
there is a neighborhood allowing *arbitrary further*
motions with this bound near each chosen compact
rank-two part. We do not assert that this neighborhood
reaches the initial array.

Here is the proof. To avoid conflict with (12) denote
the contact parameter in (2) by $xi$. For any germ take
the order $d$ from page nineteen. As on page twenty
write $c_i=z_i^3$ with real $z_i$. The polynomial
$
         F(z)= z_i^b z_j^b [xi^d] Z
$
obtained by clearing negative powers for some
$b<=N^C$ is homogeneous of degree $e<=N^C$. Indeed
scaling all $z_l$ together leaves (2) unchanged and
multiplies $T$ by the cube of the scaling. The
determinant uses the same list of derivative orders
in each term.

#pagebreak()
= Extracting a coefficient at three poles

Use three independent variables $u_1,u_2,u_3$ temporarily.
Set
$
  h_l=product_(a=1)^3 (1+lambda_l u_a), quad
  Q(u)= (product_l h_l^e) F((z_l/h_l)_l).
$
This polynomial has degree at most $N e$ in each
variable. It has some coefficient of modulus at least
$exp(-N^C)$, uniformly in the given $z_l$.

Indeed take the three core labels $i,j,h$ and use
the respective local coordinates
$
    y_1=1+lambda_i u_1, quad
    y_2=1+lambda_j u_2, quad y_3=1+lambda_h u_3 .
$
A monomial of $F$ of multi-index $alpha$ gives a term
with exponents in these coordinates starting at
$
                (e-alpha_i,e-alpha_j,e-alpha_h).
$
All other factors in the term are units at the new
origin. The total starting degree is at least $2 e$,
with equality exactly on the monomials supported on
the core. These have distinct starting exponents.
By page twenty-one at least one has coefficient in
$F$ of modulus at least $exp(-N^C)$. The site weights
$abs(z_l)$ are bounded below by $exp(-L/3)$ and each
nonvanishing linear factor there has modulus at least
$1/(2N)$. Thus some coefficient of degree $2 e$ in the
$y$ coordinates has modulus at least $exp(-N^C)$.
Changing the coordinates back loses at most another
$exp(N^C)$ by the binomial theorem. This proves the
claim.

Take $D_0$ greater than all the $N e$, possible by
their uniform polynomial bounds. In
$
                        Q(t,t^(D_0),t^(D_0^2))
$
all monomials keep distinct powers, by expansion of
the exponent in base $D_0$. The degree stays polynomial
and the large coefficient survives.

#pagebreak()
= The precision dependence

Rescaling $t=delta s$ in this one variable costs at
most $N^C M$ in the negative logarithm of the coefficient.
By (7), except with probability $exp(-N^(B+2))$ per
germ, the specialized polynomial has modulus at least
$
                         exp(-N^C (1+M)).
$
Here the estimate on $[0,1]$ follows directly by the
same interpolation on a set of that length. The factors
$h_l$ on this interval after rescaling are bounded above
and below by positive constants, as are all their
individual linear factors. The monomial used to clear
negative powers has modulus at most one at the changed
strength roots. We therefore get (3) with
$P<=N^C (1+M)$, increasing $C$ after taking the union
bound. Since (4) is linear in $1+P$, this proves (13).

For example even at $delta=exp(-exp(gamma N))$ the
bound has exponential rate at most $gamma$ per pair.
For $0<gamma<log 2$ this still improves on the
$O(N^2 2^N)$ mirror estimate. Subexponential growth
from (13) requires $log(1+M)=o(N)$. At double exponential
precision with a quadratic exponent the extra cost
can already exceed the whole previous bound.

The loss here can be seen at a single pole. In Jensen's
formula a constant scalar multiplier of $Z_k$ cancels
if one also rescales the level. But a rescaling chosen
because the initial disk is tiny multiplies the upper
bounds throughout the strength annuli as well. Thus the
ratio of the upper bound there to the size recovered at
the initial strengths is unchanged. A coefficient tiny
only at the initial input cannot simply be divided out
by this argument. In contrast a small number of contacts
can be omitted, as shown below.

#pagebreak()
= Seven parameters for the global count

Assume the six selected pairs of page five also supply
the four-dimensional span there, which remains a generic
condition. Under the hypotheses of page twenty-eight,
before using (12) replace $c_i$ on just these six labels
by
$
             c_i (1-delta s_i), quad 0<=s_i<=1/2 ,
$
with independent uniform $s_i$, independent also of
$t$. Then except with probability at most $exp(-N^B)$
the bound (13) applies in *all of space* under all
sufficiently small further perturbations.

To see this, condition first on the six parameters.
The one-parameter estimate on all the jets applies
uniformly after enlarging $A_0$ by a fixed amount.
For the rest of the proof condition instead on $t$.
The six moving strengths have independent densities
bounded by $N^C exp(M)$, and the remaining strengths
are fixed. On pages twenty-three to twenty-five the
only free variables needed are one of those six for
the total dipole, a triple among them at each point
of the planar net and a triple among them for the
area estimate. Now use bounds $E=exp(N^C (1+M))$.
They absorb the new densities. All the algebraic
minimizations still have fixed format and the rational
site and cutoff parameters now have at most
$N^C (1+M)$ bits. The lower bounds for nonzero roots
therefore retain this same dependence in the logarithm.
Finally #lp costs only $N^C (1+M)$ by linearity in
the log precision. The compactness and infinity argument
of page twenty-six completes the count.

For fixed size, margins, bit bounds and $delta$ one can
even take the radius common over the initial strengths
after allowing the same small extra loss of probability
as on page twenty-six. At fixed initial strengths take
a compact subset of the successful parameters. By
continuity of the final array and a finite subcover
by half-sized balls, the same parameters work throughout
a neighborhood of those initial strengths with uniform
radius. Cover their compact allowed set finitely and
use finiteness of the site list as before.

#pagebreak()
= Omitting exceptional labels

Return to the deterministic theorem. Choose $b$ labels
to omit. Skip the test (3) at every pair with both
labels omitted. At all other pairs use (3) on all
germs. Then the local bound is
$
                       2^b exp(C K) (1+P) .                   quad (14)
$
One can again use just enabled choices, now computed
with the cycle obtained by deleting the omitted labels
and a bias chosen on this new cycle. Its crossing bound
does not increase, since each crossing replaces a path
containing at least one old crossing.

To verify this, keep the full equations, Wronskians
and level perturbation. Change only the cycle weight.
We can assume at least three retained labels, since
otherwise #mc suffices. In the inner region at a pair
with both labels omitted no cycle radical is small
in the common normalized scale. Thus (10) applies to
the *entire* cycle there with modulus ratio at most
$exp(C L)$, just as in the outer region. Do not modify
the weight or subtract any logarithm there. For other
contacts use the disk argument as before. If only one
label of the pair occurs, there is one entering edge,
and the exterior test still omits at most four edges.
The number of enabled disks and the two sign-averaged
bounds on page thirteen now pay an additional factor
at most $2^b$ by (10). This proves (14).

In particular if only one pair is problematic then
it costs a factor four even when its coefficient size
is arbitrarily small. For a large disjoint collection
one can save more by using ratios. We give the details
because the two small distances can occur in either
order in those ratios.

#pagebreak()
= Exceptions forming a matching

Suppose the pairs where some (3) fails are contained
in a matching of $b$ pairs. Use the $b$ ratios of
radicals within these pairs. For the remaining
$N-2b$ labels use ratios on a simple path through
them, with no such ratios if there are fewer than two
labels left. There are
$
         l=b+max(N-2 b-1,0)
$
ratios in all, each denoted by $R_a$. Each label occurs
in at most two. Then the local count is at most
$
                    2^(N-l) exp(C l^(5/6) L) (1+P) .         quad (15)
$
For large $N$ we have $l>=N/2-1$. Even a complete matching
saves an exponential factor at the same jet budget for
$L=O(log N)$. To beat the earlier mirror estimate it
suffices also to have $log(1+P)=o(N)$.

As in #masks, use a cycle through the ratios, so
the basic factors are $(1+beta R_a/R_d)/2$. The signs
of the ratios are independent under uniform changes
of radical signs since their defining edges form a
forest. Use an order with crossing bound $O(l^(5/6))$
for ranges $abs(R_a)<=w$. Indeed each ratio is labeled
by two upper sites in six real coordinates and the
tests are of bounded polynomial degree after clearing
and squaring. The same low-crossing theorem as on page
two applies in dimension six. Use $K'=l^(5/6)L$ in
place of $K$, adjusting constants. Physical ratios are
positive, so the original lower bound still applies.

At each contact of the matching the two small radicals
occur only within their one common ratio. Their ratio
and its inverse are bounded by $exp(C L)$ throughout
the inner disk. Thus these disks can be included in
the outer sign estimate as on page thirty-two. At any
other contact only a bounded number of edges need
separate treatment, as follows.

#pagebreak()
= Orders and sign costs for ratios

At the contact of $i,j$ mark the at most four ratios
involving either label. Retain for the exterior product
just cycle edges between unmarked ratios. This removes
at most eight factors. Each ratio has the form
$
                    R_a=t^(v_a) U_(a)(t), quad
                      v_a in {-1,0,1} ,
$
on a disk (2), with $U_a$ and its inverse bounded by
$exp(C L)$. Unmarked ratios have $v_a=0$. The pole
order to use on pages thirteen and fourteen is
$
                     b_* = sum_(a arrow.r d) max(0,v_d-v_a).
$
It depends only on the labels. If it is zero, all
$v_a$ are equal and the whole cycle again admits the
outer estimate. Otherwise apply the disk comparison. For every edge with $v_a=v_d$ impose
the bias bound also on $frac(U_(a)(0),U_(d)(0))$ at the original
strengths. There are only polynomially many tests since
each uses at most four radicals and the common cube
root choice. The same bias interval and threshold work.
The unequal orders give factors bounded below by a
constant when $v_d<v_a$ and by
$exp(-C L) abs(t)^(-(v_d-v_a))$ when $v_d>v_a$ on the
tiny initial circles and inside, for $t!=0$. This gives
the claimed recovery with $b_*$ in place of $b$.

The unmarked ratios are a subforest on the exterior
labels. Thus the exterior sign estimate via (10) gives
fraction at most $2^(-l) exp(C K')$ of enabled choices.
It also bounds the enabled disk count by
$2^(N-l) exp(C K')$. The same sign cost applies to the
whole cycle in the outer region. This proves (15) by
the unchanged determinant and level argument.

These exceptions need no nonzero jet. The matching
assumption on the exceptional set is essential to
this choice of ratios. We have no general classification
of the contacts where (3) becomes small.
