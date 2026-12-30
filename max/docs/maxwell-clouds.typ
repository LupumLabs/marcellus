#set document(title: "Keeping groups of Coulomb signs together")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.45pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let Re = math.op("Re")
#let card = math.op("card")
#let conv = math.op("conv")

= Keeping groups of signs together

Consider the real equilibria of signed point charges
in three dimensions. At inverse polynomial margins
on quadruples of site columns we obtain, for some
$epsilon>0$, a bound
$
                      (2-epsilon)^n
$
for all sufficiently large $n$. Both $epsilon$ and
the threshold for $n$ can depend on the polynomial
in the margin. No lower bound on the ratios of
nonzero charge magnitudes is needed.

We use the #pa at the given charges. On the
complex curve there we start at an equilibrium
and run to a field boundary. Each radical gives
a sign choice. Once the reference site is fixed,
we group the labels using only the sites.
With probability bounded away from
zero, whole groups, together covering a fixed
positive fraction of the labels, retain agreement
of the signs. This permits a shorter list of
packets to capture part of the exit law from
every real equilibrium.

The main question in the proof is one of scale.
The initial squared distances in one group may
be small even on the scale of the differences
we can bound along the whole path. We compare
them on successive scales of a larger collection
of labels, called a cloud. A volume argument
arranges that very few labels in a cloud can
be exceptional at the beginning of any step.

These are deterministic counts on paper. Our
savings in the exponent do not give a
subexponential estimate.

#pagebreak()
= Statement

Let $n>=4$, $N=n+2$, $ell=log N$, $L>=ell$ and
$B=L/ell$. Take sites $p_i$ in the closed unit
ball of $RR^3$. Suppose any four of the columns
$
        (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $e^(-L)$.
Here the last column, with zero middle vector,
is available once. Take arbitrary nonzero real
or complex strengths $q_i$.

*Theorem.* With absolute $C>0$ sufficiently large,
the number of distinct off-site real solutions of
$
              sum_i frac(q_i (x-p_i),norm(x-p_i)^3)=0
$
is at most
$
        2^(n - n exp(-C B) + C sqrt(N) ell exp(C B^2) + C L).
                                                               quad (1)
$
In particular, if $L<=A log N$ for fixed $A>=1$,
the exponent for large $n$ is at most
$n(1-exp(-C A)/2)$. This gives the assertion
on page one. More generally the saving is at
least $n exp(-C B)/2$ in the exponent for large
$n$ if $B<=c sqrt(ell)$ with a sufficiently
small absolute $c>0$.

For instance, take $p_i=(s_i,s_i^2,s_i^3)$
with $s_i=i/(2n)$, $1<=i<=n$. For four finite
sites use the first four rows. For three and
the last column use the first three rows and the
last row. The resulting determinants are
Vandermonde products of six and three differences,
respectively, with absolute values at least
$(2n)^(-6)$. Bounded entries give the required
least singular values for $L=O(ell)$, by the
product of the singular values of each submatrix.

#pagebreak()
= The input from the polar curve

Normalize the strengths by a common factor so
$abs(q_1)=max_i abs(q_i)=1$, relabeling if needed.
With $b_i=p_i-p_1$ use the coordinates of the #pa,
with complex bilinear products and Hermitian norms,
$
   z in CC^3, quad u=z dot z, quad
   Y=(1,z,u), quad a_i=(1,-2b_i,norm(b_i)^2), \
       v_i^2=G_i=a_i dot Y!=0, quad v_1=1, \
       H=sum_i frac(q_i,v_i^3) (z-u b_i,z times b_i).
$
Use a curve there given by two rows of $H$,
on its normalization. Take a regular $1<r<2$
as there and work on $norm(H)<r$. For each real
solution choose one branch over the point
$
     z=frac(x-p_1,norm(x-p_1)^2), quad
     v_i=frac(norm(x-p_i),norm(x-p_1)).
$
This is a start in the region, with $H=0$ and
all $v_i$ positive. Different solutions give
different starts.

Run Brownian motion to the boundary in a smooth
conformal metric. Equivalently the exit law is
harmonic measure. The domains have compact closure
and smooth boundary, with no closed component.
Indeed the compactness and boundary claims are
in the #pa and a compact complex curve cannot
map nontrivially to the affine distance graph.
In particular the exit time is finite almost
surely. The functions $log(abs(G_i))$ are harmonic
and bounded on the closures, so we may use
optional stopping also at intermediate levels.
Boundedness here may depend on the strengths.

#pagebreak()
= Geometry and exit cost

A packet prescribes an open half-plane through
zero for each $v_i$. We use the following two
consequences of the #pa, writing $C$ for absolute
constants that can increase.

+ If each start has probability at least $p>0$
  to exit in a common union of $M$ packets, the
  number of starts is at most $M e^(C L)/p$.
  This is the boundary estimate on pages three
  and four there, applied to the marked branches.
+ On the closed region, for an absolute $C_0>=1$,
  $
    norm(Y)<=e^(C_0 L), quad max_i abs(G_i)<=e^(C_0 L), \
    max_(i in I) abs(G_i)>=e^(-C_0 L)
                           quad "whenever" quad card(I)>=4 .
                                                               quad (2)
  $
  Use (4) there for $z$ and the four-column
  null projection estimate on page five there
  for the last inequality. In that estimate the
  squared distances are divided by
  $max(1,norm(z),abs(u))>=1$. The upper bounds
  follow by enlarging $C_0$.

For the group construction allow all vectors
$Y$ in $CC^5$ satisfying (2), using $G_i=a_i dot Y$.
A cloud $I$ is a nonempty set of labels and its
scale is
$
                     M_(I)(Y)=max_(i in I) abs(G_i).
$
Fix the numbers
$
    a=1/80, quad m=1+ceil(2 C_0 B/a), quad
                           eta=2^(-m-3).
$
In the rest of the proof $N$ may be taken above
an absolute constant. For smaller $N$, covering
each root by four possible open half-planes and
using the exit cost directly proves (1) with
an increased constant.

#pagebreak()
= A subdivision of the labels

We will partition all the labels into at most
$
                     C ell exp(C B^2)                        quad (3)
$
clouds. Allow singleton clouds. Every other cloud
has at least four labels, and for every allowed
$Y$ satisfies
$
  card{ i in I : abs(G_i)<N^(-a) M_(I)(Y) } <= eta card(I).
                                                               quad (4)
$
The partition is independent of the start and
of the path.

To see this, start with any remaining set $I$.
If it has at least four labels and fails (4),
pass to the exceptional subset for a failing
$Y$. We show this can happen consecutively at most
$C B$ times. In real five-space put
$
     K_I=conv{plus.minus a_i:i in I}+tau cal(B),
                            quad tau=e^(-3 C_0 L),
$
where $cal(B)$ is the closed Euclidean unit ball.
These symmetric convex bodies have volumes between
$c tau^5$ and $C$.

Write $M=M_(I)(Y)$ at a failing vector. Multiply
$Y$ by a scalar of modulus one so that for some
maximizing label the real part of $a_i dot Y$ is
$M$. Use the real linear functional
$h(v)=Re(v dot Y)$ with this rotation. The
maximum $R$ of $h$ on $K_I$ is at least $M$.
For the exceptional subset $I'$,
$
   K_(I') subset K_I inter
               {v:abs(h(v))<=2N^(-a) R}.
$
Indeed the added ball contributes at most
$e^(-2C_0 L)<=N^(-a)M$ by (2).

#pagebreak()
= Volume loss and groups

The last slab occupies at most $C N^(-a)$
of the volume of $K_I$. In fact take a slice
$h=t$ of largest four-dimensional volume. The
convex hull of that slice with a point over one
of $-R,R$ is a cone of height at least
$R/norm(h)$ for one of the choices. Compare its
volume with the thickness $4N^(-a)R/norm(h)$
times the largest slice volume. This proves the
claim. Thus each passage costs a factor at most
$N^(-a/2)$ for $N$ sufficiently large, proving
the asserted limit by the lower volume bound.

We extract the final set as a cloud if it has
at least four labels. If smaller, take its labels
as singletons. Remove these labels and repeat
from the remaining set. Each extraction removes
at least a fraction $eta^(C B)>=exp(-C' B^2)$
of the remaining labels. Geometric decay now
proves (3).

Subdivide each nonsingleton cloud further into
at most $C N^(40 a)$ groups. Require in each
such group
$
   abs(G_i-G_l)<=N^(-8a) M_(I)(Y)                              quad (5)
$
for every allowed $Y$ and every two of its labels.
For this use the norm with unit ball $K_I$.
A maximal separated set of its site columns
at separation $N^(-8a)/4$ has the required size
bound by disjoint smaller balls inside twice
$K_I$. Assign each label to a nearest center.
The difference between two columns in a group
is in $(N^(-8a)/2) K_I$, and $abs(v dot Y)<=2M_(I)(Y)$
on $K_I$ by (2). This proves (5). A singleton
cloud needs just one group.

#pagebreak()
= Successive scales on a path

Consider a nonsingleton cloud and any start.
For the path stopped on the field boundary
use the initial scale $M_0=M_(I)(Y(0))$. Take
successive stopping times at the first reaches
of
$
                      N^(a l) M_0, quad 1<=l<=m
$
by the scale $M_(I)(Y)$. Stop at exit if a level
is not reached before then. Use the exit time
also for all subsequent stops. The last stop
is exit by (2) and the choice of $m$.

Begin with all labels in this cloud retained.
At the beginning of a step still to be taken,
write $M$ for the scale there. Discard labels
with $abs(G_i)<N^(-a)M$, at most $eta card(I)$
of them by (4). For each other retained label
test the whole step, up to and including the
next stop, for
$
                        abs(G_i)>N^(-6a) M .                 quad (6)
$
Discard it if this test fails. After exit, simply
keep the list in subsequent steps.

Conditionally on the past at the step's beginning,
a label tested in (6) passes with probability at
least $5/7$. Indeed stop also at first failure
for that label. The upper bound for its modulus
until the stop is $N^a M$ by continuity. On failure
it is $N^(-6a) M$ at the stop. Thus if $p'$ is the
conditional pass probability, optional stopping
gives
$
    -a log N <= p' a log N -(1-p')6a log N ,
$
using $log(abs(G_i)/M)$. This proves the claim
and uses no independence between labels.

#pagebreak()
= From retained labels to packets

With $r_l$ the expected fraction still retained
in this cloud after $l$ steps, we have
$
 r_0=1, quad r_(l+1)>= (r_l-eta)/2, quad
 r_m>=2^(-m)-eta>=p_0, quad p_0=2^(-m-1).
$
For each surviving label $i$, throughout every
step and for every $j$ in its group, (5) and
(6) give
$
                    abs(G_j/G_i-1)<=N^(-a).
$
Consequently $v_j/v_i$ remains on the root near
one, by its initial positivity and continuation.
For all large $N$ the arguments of the roots in
the group at exit lie within $pi/10$ of the
argument at $i$.

Call a group good if it has a surviving label,
including all groups of singleton clouds. Thus,
for every start, the expected fraction of all
labels in good groups is at least $p_0$. The
fraction is at least $p_0/2$ with probability at
least $p_0/2$, since it is at most one. The stops
and tests can differ across clouds, all being
performed on the same path.

We can record such exits by first choosing the
good groups, then choosing one of four open
half-planes per good group, common to its members.
Use the coordinate half-planes, one of which
contains all the directions just obtained, by
choosing its center within $pi/4$ of the central
argument. The total number of groups is at most
$C sqrt(N) ell exp(C B^2)$ by (3) and $40 a=1/2$.
The remaining labels need individual sign bits.

#pagebreak()
= Finishing the count

To use open half-planes also for the individual
bits, take $n+1$ fixed distinct unoriented lines
through zero in $CC$. At least one misses the
roots of all the remaining labels, giving the
two half-planes for each bit. Use its index
once. Thus a common list of at most
$
 (n+1) 2^(n(1-p_0/2)+C sqrt(N) ell exp(C B^2))
$
packets suffices. Take all choices with at least
the indicated number of labels in good groups.
The packets are independent of the starts, even
though the events realizing their probability
can use the individual starts.

Apply the exit cost of page four with $p=p_0/2$.
Since $p_0/2>=exp(-C B)$, increasing the constant
proves (1).

The proof uses only the common linear description,
the scale and nonvanishing estimates, and harmonic
motion up to exit for the group argument. A large
range of scales still has a cost. In particular
the test on page seven gives a lower bound on a
surviving fraction. It does not show that the
good groups can cover all but $o(n)$ *labels*
with probability $exp(-o(n))$ uniformly over
the starts. For $L=O(log n)$ such a conclusion
would give a subexponential estimate by the
same final count, since the number of groups
is then $o(n)$. The fraction of good groups
alone would miss the effect of unequal sizes.
