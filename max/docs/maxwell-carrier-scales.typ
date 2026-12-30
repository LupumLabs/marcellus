#set document(title: "A scale obstruction on the integer twisted cubic")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let tr = "maxwell-trace-obstruction.typ"
#let ann = "maxwell-annulus.typ"
#let core = "maxwell-weak-core.typ"
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let twist = pm+"Challenge/Annulus/Twisted.lean"
#let re = math.op("Re")
#let im = math.op("Im")
#let avg = math.op("Avg")
#let ii = math.upright("i")

= A scale obstruction on the integer twisted cubic

Put $p(t)=(t,t^2,t^3)$. A #link(twist)[Lean theorem] bounds
the number of isolated equilibria in all of space by a polynomial
in $n$ for sites $p(t_i)$ at distinct integers $abs(t_i)<=n$
when the ratio of largest to smallest absolute strength is
polynomially bounded. Can the *same trace method* tolerate
arbitrary ratios?

Consider the complex incidence
$
   r_i^2=(x-p_i) dot (x-p_i)!=0, quad
   sum_i a_i (x-p_i)/r_i^3=0, quad p_i=p(t_i). quad (1)
$
Use the bilinear dot product. Physical lifts have real $x$,
positive $r_i$ and the given signed strengths $a=q$.
Let $G(P)$ denote the best value at $P$ of a nonnegative
plurisubharmonic test on (1) over $1/2<abs(a_i/q_i)<2$,
normalized by a bound of one on the *total* of the test
over the complex lifts at each generic strength input.

*Theorem.* For every sufficiently large $n$ there are nonzero
integer strengths on the consecutive grid $t_i=i$, $1<=i<=n$,
with a regular physical equilibrium $P$ satisfying
$
                    G(P)<=exp(-c n^(1/4))
$
for an absolute $c>0$. Only four strengths need differ from one.
The same loss applies to all tests on larger strength boxes.
The sites have polynomial quantitative geometry.

The result concerns the method of counting by giving each
physical lift appreciable weight. We prove no superpolynomial
lower bound for real equilibria. Indeed for these particular
examples the #link(core)[small family of large charges] argument
applies once the gap is large enough. The obstruction persists
when one knows beforehand that the count itself is polynomial.

#pagebreak()
= Tests and quantitative statements

Here and throughout, simple means that the spatial derivative
of the force with the distance roots continued locally is
invertible. This is equivalent to simplicity for the whole system
by the nonzero derivatives $2r_i$. A test $U$ is plurisubharmonic
on the incidence *including the strengths*, or equivalently is
upper semicontinuous and subharmonic on every holomorphic disk.
The budget is
$
           T(a)=sum_((x,r) " over " a) U(a,x,r)<=1 . quad (2)
$
Generic means outside a proper algebraic exception. Tests initially
defined only there use their upper-limit extensions. Denote by
$G_"log"$ the supremum for the subclass with $log U$
plurisubharmonic, allowing $-infinity$ at zeros. This includes
squared moduli and sums of squared moduli of holomorphic functions.

Write $H$ for a parameter controlling the logarithmic strength
ratio. For every $H>=C log n$ the examples can use four integer
strengths of absolute values comparable to $n^3 exp(H)$, all
others one, with a regular physical lift satisfying
$
 G(P)<=exp(-c n^(1/4))+C n/H, quad (3)
$
$
 G_"log"(P)<=exp(-c n^(1/4)) quad "if" H>=C n .
$
Positive constants $c,C$ are absolute and can change between uses.
Taking $H=exp(n^(1/4))$ proves the theorem on page one.

A second version uses a subset of the integers $[-n,n]$.
For any large $N<=c sqrt(n)$ there is a choice with
$
 G(P)<=exp(-c sqrt(N))+C N/H, quad (4)
$
$
 G_"log"(P)<=exp(-c sqrt(N)) quad "if" H>=C N .
$
We still require $H>=C log n$. Thus already $N$ of order
$(log n)^3$ gives superpolynomial loss for the logarithmic
subclass at strength ratios of size $exp(O((log n)^3))$.

#pagebreak()
= The idea of the proof

We move a position in two complex variables $z_1,z_2$.
For the sites on a selected portion of the cubic its squared
distances have the form
$
         (z_1-xi_i)(z_2-xi_i) times "a holomorphic unit",
$
where $xi_i$ approximate a cosine grid on $[-1,1]$. We arrange
the motion so that for every choice of the weak distance signs
there is a nearby true lift, all at the same input strengths.
It suffices to exclude very small holes at the zeros of the
two factors. A logarithmic correction pays for these holes.

The remaining assertion is a bound for a plurisubharmonic
function on a cover with independent square-root signs, subject
to a total budget of one across a fiber. Write
$
            z_j=cosh(u_j+ii theta_j), quad u_j>=0.
$
Begin with $u_1+u_2=1$. On a holomorphic strip, the sum of the
two heights stays fixed, and on either boundary one argument
hits $[-1,1]$. Thus submean lets us reach this interval without
spending any of the total height.

From the interval, passing to a nearby square-root disk and
taking another submean makes one sign uncertain. The cost
in height is only $O(1/N)$. A new strip takes us back to an
interval. This permits at least $c N$ repetitions. The choice of which sign to randomize may depend on the
projected point, with no dependence on the signs. We show that
at least $c sqrt(N)$ different signs become uncertain, except
on an event of probability at most $exp(-c sqrt(N))$.

The two-coordinate motion is important. In one complex variable
an excursion away from the interval can reach the outer boundary
before many signs have changed. Here we can always return to
an interval while keeping the sum of the heights fixed.

This is a paper argument. We first prove the analytic estimate,
then construct the arrays and the family of actual lifts.

#pagebreak()
= The model cover

For $z in CC$ define $u(z)$ by the preceding cosh formula,
taking the nonnegative height. Equivalently solve
$w+1/w=2z$ with $abs(w)>=1$ and take $u=log abs(w)$.
Thus $u=0$ precisely on $[-1,1]$. Use the product domain
$u(z_1),u(z_2)<3$.

Take real nodes
$
  xi_i=cos(i pi/N)+O(10^(-3)/N^2), quad 0<=i<=N,
$
where we require errors at most $10^(-3)/N^2$ and exact endpoints.
Over the domain take the independent square roots
$
           b_i^2=(z_1-xi_i)(z_2-xi_i). quad (5)
$
Off the indicated divisors this is an ordinary unramified cover.
We need functions $f>=0$ plurisubharmonic there, set to zero in
a neighborhood of the divisors. We may then evaluate at any
point of the cover, including when a factor is zero. Assume
$
             sum_(b " over " z) f(z,b)<=1. quad (6)
$

*Model estimate.* At every point above $u(z_1)+u(z_2)=1$,
$
                  f(z,b)<=C exp(-c sqrt(N)). quad (7)
$
The bound has no dependence on the width of the neighborhoods
where the function vanishes. The proof uses submean only on
explicit disks and strips. Thus there is no smoothness assumption
on the boundary of a deleted neighborhood.

We use probability language for iterated integrals of harmonic
measure. All choices of representatives of an angle, intervals
or nearest grid points can be made measurably, for example by
selecting the first qualifying index. The analytic square
roots along the simply connected parameter domains are fixed
by their given initial values away from zeros.

#pagebreak()
= Returning to an interval

Suppose both heights are positive and their sum is
$lambda in [1,2]$. Keeping the sum of the angles $Theta$ fixed,
use the strip
$
  0<re w<lambda, quad
  z_1=cosh w, quad z_2=cosh(lambda+ii Theta-w).
$
It passes through the given projected point with suitable
initial angle choices. Each $b_i$ continues holomorphically
since neither argument is on the interval inside the strip.
The starting value of $f$ is bounded above by the expected value
on the two edges at exit. This follows by mapping the strip
to the disk and taking radial limits in the submean inequality,
using upper semicontinuity and reverse Fatou. At finite boundary
parameters away from the discrete branch points the lift extends
locally, and the two ends of the strip have zero harmonic measure.

Write $w_0=a+ii theta$ for the starting parameter. The exit
density on the edge $re w=0$, in coordinate $phi=im w$, is
$
 frac(1,2lambda) frac(sin(pi a/lambda),
           cosh(pi (phi-theta)/lambda)-cos(pi a/lambda)).
           quad (8)
$
Indeed $exp(ii pi w/lambda)$ maps the strip onto the upper
half-plane, and the Poisson density on the positive real ray
gives (8) by substitution. The other edge has the reflected
formula. In particular for $c_1/N<=a<=C_1/N$, with fixed
positive constants, and $abs(phi-theta)<=1$,
$
        "density" >= frac(c N,1+N^2 (phi-theta)^2).
$
The same estimate applies with either coordinate in the
first role. At exit one argument is on the interval and the
other has height $lambda$. If we start already on an edge,
no initial strip is necessary.

For any projected exit, changing an initial sign simply changes
that final sign. Indeed analytic continuation along the strip
commutes with every sign change in (5).

#pagebreak()
= A disk at one grid node

Write $rho_i$ for $0.94$ times the smallest adjacent grid
spacing at $xi_i$. For every $x in [-1,1]$ choose $i$ with
$
                   abs(x-xi_i)<=0.9 rho_i . quad (9)
$
Here are the spacing details. The unperturbed gaps are
$
     2 sin((i+1/2) pi/N) sin(pi/(2N)), quad 0<=i<N.
$
They are at least $2/N^2$. Adjacent gaps have ratio at most
three in either direction, and the larger neighbor of an
interior gap is at least $cos(pi/N)$ times that gap by the
addition formula. Thus the sum of the two endpoint minimum
spacings is at least $1.3$ times each gap for large $N$,
including end gaps where one spacing is the gap itself.
The allowed perturbations preserve this bound for large $N$.
Since $1.3 dot 0.94 dot 0.9>1$, (9) follows.

Set $theta_i= i pi/N$. Uniformly in $i$ we have
$
      rho_i asymp frac(sin theta_i+1/N,N). quad (10)
$
The angles $phi$ satisfying $abs(cos phi-xi_i)<=rho_i$ in
any interval of length $2 pi$ have total length $O(1/N)$.
For example
$
 abs(cos phi-cos theta_i)=
  2 abs(sin((phi+theta_i)/2) sin((phi-theta_i)/2)).
$
At least one factor inside the product is at least
$(sin theta_i)/2$, by the sine difference identity. When
$0<i<N$, (10) thus puts $phi$ within $C/N$ of $plus.minus theta_i$
modulo $2 pi$. For the endpoints use the double zero of
$1-cos phi$ or $1+cos phi$.

#pagebreak()
= One sign becomes uncertain

Suppose $z_1=x$ is on the interval and $z_2$ is fixed off it.
With the index in (9), take the disk
$
                    z_1=xi_i+rho_i w^2, quad abs(w)<1.
$
At the start $abs(w_0)<=sqrt(0.9)$. Choose $b_i$ proportional
to $w$ and continue all other square roots as functions of $z_1$
on the ordinary disk of radius $rho_i$, which misses their
nodes. There is no obstruction at $w=0$, where $f$ vanishes
nearby. Take the disk submean at $w_0$, using its Poisson
probability on $abs(w)=1$. The density relative to uniform
angle lies between two positive absolute constants.

Given the projected exit $z_1$, the two opposite values of $w$
produce opposite signs of $b_i$ and agree on all other roots.
Each has conditional probability between $p$ and $1-p$
for some absolute $0<p<1/2$. The distribution of the projected
exit and these probabilities for a flip relative to continuation
can be chosen independent of the incoming signs.

*Height cost.* Throughout the disk $u(z_1)<=C/N$. Indeed
writing $z_1=cosh(u+ii theta)$ gives
$
 abs(z_1-cos theta_i)=
 2 abs(sinh((u+ii(theta+theta_i))/2)
       sinh((u+ii(theta-theta_i))/2)).
$
Both factors are at least $u/2$ in modulus and at least one
has modulus at least $(sin theta_i)/2$. Use (10), treating
the endpoints with the first bound twice. Conversely on a
fixed positive fraction of exits $abs(im z_1)>=rho_i/2$,
which requires $u>=c/N$. In fact
$abs(cos theta-cos theta_i)<=C rho_i$ by the upper estimate
and $cosh u-1=O(u^2)$. Hence
$abs(sin theta)<=C(sin theta_i+1/N)$. Now use
$abs(im z_1)=sinh u abs(sin theta)$.


#pagebreak()
= How many different signs change?

After the initial strip, do $M=floor(c_0 N)$ repetitions of the
disk and the return strip. Take $c_0>0$ small enough that the
total height stays at most two by the disk estimate. Interchange
the two coordinates whenever necessary. Each return ends at
a grid node with probability zero. The starting value of $f$
is at most its final expectation by successive submean.

Suppose at most $k$ different indices have been used through the
current disk, counting its index before sampling the exit.
For $1<=k<=sqrt(N)$ the next index will be new with conditional
probability at least $c/k$. Indeed with a fixed positive probability
the disk exit has height between $c_1/N$ and $C_1/N$. In the
following strip use the edge for this same coordinate. Consider
$abs(phi-theta)<=C_2 k/N$ with $C_2$ a sufficiently large
absolute constant. The angular length covered by the $k$ used
cells is at most $C k/N$ by page six. The uncovered length is
at least $k/N$, and the density there is at least $c N/k^2$
by (8). On this event (9) must choose an unused index.

Take $k_0=floor(c_3 sqrt(N))$ for small fixed $c_3>0$. Until
$k_0$ indices have been reached, each transition has success
probability at least $c/k_0$. The probability of ending below
$k_0$ is at most $exp(-c_4 sqrt(N))$. Indeed after the threshold
count every further transition as a success. For the resulting
success count $Y$ in $M-1$ transitions,
$
  bb(E) exp(-Y) <= (1-(1-exp(-1)) c/k_0)^(M-1)
$
by conditioning one transition at a time. Multiply by $exp(k_0)$
to bound the probability of $Y<k_0$, choosing $c_3$ sufficiently
small.

#pagebreak()
= The sheet budget

Condition on the entire projected history. Each strip induces
a bijection of sign choices commuting with all coordinate sign
flips. For a disk, after fixing a choice of one of the two
preimages of the projected exit as reference, the other preimage
flips exactly the selected sign. These binary choices are
independent given the projected history. To see this, one can
sample the projected exits first, since the next projected
transition always ignores the current signs, and use fresh
independent uniform random numbers for the two-way choices
with their prescribed conditional probabilities.

For each distinct selected index keep the last of its binary
choices and condition also on all the other choices. If there
were $k$ distinct indices, every final pattern has conditional
probability at most $(1-p)^k$, by the commuting sign action.
By (6) the conditional expectation of $f$ is at most this same
quantity. Page eight now gives (7).

== A useful logarithmic variant

Suppose $f>=0$ has sheet sum at most one, and $log f$ is
plurisubharmonic away from some additional small holes.
For $t>0$ the function
$
                max(0,1+(log f)/t)
$
is plurisubharmonic there, bounded by one and at most $exp(t) f$
pointwise, with value zero at zeros. Thus we may abandon the
exact unit sheet budget and use $exp(t)$ in its place. Choosing
$t=c_5 sqrt(N)$ for small enough $c_5>0$ still makes (7)
exponentially small in $sqrt(N)$.

This explains why a logarithmic cutoff tolerates a greater
error when the holes are filled. The next pages produce these
holes from the actual Coulomb lift and bound that error.

#pagebreak()
= Choosing integer nodes

Use the four sites with parameters $1,2,3,4$ as anchors. Put
$T=floor(n/2)$, fix a sufficiently small absolute $d>0$ and put
$D=floor(d T)$, $h=D/T$. Index the selected parameters separately as
$
       t_i=T+"round"(D cos(i pi/N)), quad 0<=i<=N.
$
They use the grid $xi_i=(t_i-T)/D$ on page four. Taking
$N<=c sqrt(n)$ for a sufficiently small absolute $c$ ensures
$D>=1000 N^2$, so all grid conditions hold.

In (3) use $N=floor(c sqrt(n))$ and fill out to the consecutive
grid $1,...,n$. In (4) take the other $n-N-5$ parameters to be
$-1,-2,...,-(n-N-5)$. Call every label outside the four anchors
weak. All parameters are distinct integers of modulus at most $n$.

For completeness the quantitative geometry follows from minors.
The columns $(1,p(t),norm(p(t))^2)$ at any four sites have
a nonzero integral Vandermonde minor using the first four
coordinates. With $(0,0,0,0,1)$ replacing one column, use
the first three coordinates and the last. All entries are
polynomially bounded, hence the least singular value is at
least an inverse polynomial by the cofactor formula. This
remains so after scaling all positions into the unit ball by a
factor comparable to $n^(-3)$.

Even five finite columns are independent, since subtracting a
cubic from $t^2+t^4+t^6$ leaves a function with strictly positive
fourth derivative, hence at most four distinct real zeros. The
same integer argument gives a polynomial margin. No triangle is
right either. Secant directions are
$(1,s+t,s^2+s t+t^2)$ and $s^2+s t+t^2>=abs(s+t)$ on integers,
by the bound $3(s+t)^2/4$ and integrality. Thus two such
directions have positive dot product.

In either case the sites have a single rational parametrization
of degree three. For every complex position the modulus squared
of a squared distance along the cubic is a real polynomial of
degree twelve. Thus thresholds cut the ordered samples only a
bounded number of times.

#pagebreak()
= Two independent roots of the squared distance

Work in spatial units $T^3$, so the curve for parameter $T v$
is
$
            P(v)=(v/T^2,v^2/T,v^3).
$
For $u(z_1),u(z_2)<=3$ put $v_j=1+h z_j$ and define the
holomorphic divided difference
$
        A=frac(P(v_1)-P(v_2),v_1-v_2)
         =(T^(-2),(v_1+v_2)/T,v_1^2+v_1 v_2+v_2^2).
$
It is uniformly close to $(0,0,3)$ when $d$ is sufficiently
small and $n$ sufficiently large. Subtract the bilinear
projection onto $A$ from $(1,0,0)$ and divide by the square
root of the resulting bilinear square to get $E$. Use roots
near the positive ones throughout. Set
$
 X=frac(P(v_1)+P(v_2),2)
      +frac(ii (v_1-v_2),2) sqrt(A dot A) E .
$
All these functions extend holomorphically to a neighborhood
of the closed product domain. We have $E dot E=1$,
$E dot A=0$, and thus $Q(v)=(X-P(v)) dot (X-P(v))$ satisfies
$
      Q(v)=(v-v_1)(v-v_2) J(v).
$
Indeed both indicated values are zeros and the polynomial
division identity extends to the diagonal. The coefficients of
$J$ tend uniformly to those of $(v^2+v+1)^2$ as $d -> 0$ and
$n -> infinity$. This follows by monic division since $X$
tends uniformly to $(0,0,1)$. In particular for $-3<=v<=3$,
$J(v)$ stays bounded and bounded away from zero, with a
holomorphic square root near the positive one.

Our starting arguments are $z_1=ii sinh(1/2)$,
$z_2=-ii sinh(1/2)$, of height $1/2$ each. Here $X$ is real,
since $A,E$ are real and $P(v_1), P(v_2)$ conjugate.
Every squared distance in this construction is then positive.

#pagebreak()
= A uniformly invertible four-site field

Denote the four normalized anchor positions by
$B_i=P(i/T)$, $1<=i<=4$. Write $lambda_(i)(X)$ for the
affine barycentric coordinates of $X$ in this tetrahedron.
Let $R_i$ be the distance root near one at $X$. Use strengths
$
                    A_(i)(X)=R_i^3 lambda_(i)(X).
$
They give zero field at $X$, since the $lambda_i$ sum to one
and $sum_i lambda_i B_i=X$.

Every $lambda_(i)(X)$ has modulus comparable to $T^3$ uniformly.
Indeed before the spatial scaling the $i$-th coordinate is the
affine form whose restriction to $p(t)$ equals
$
                  product_(1<=j<=4,j!=i) frac(t-j,i-j).
$
Its coefficient of the third position coordinate is nonzero.
Consequently $lambda_(i)(X)/T^3$ is uniformly close to that
coefficient. The ratios of each $A_(i)(X)$ to its value at
the real starting position are within $1/4$ of one by taking
$d$ small and then $n$ large.

Although the strengths grow, the spatial derivatives of this
field with strengths held fixed are bounded on a fixed small
neighborhood of $X$. For the first two derivatives, expand
the kernel and its derivatives in the site variable at zero.
We have $sum_i A_(i)(X)=O(1)$ since $R_i^3$ differs from
$(X dot X)^(3/2)$ by $O(T^(-3))$. Also
$sum_i abs(A_(i)(X)) norm(B_i)=O(1)$.

More precisely let $P_Y=Y Y^top/(Y dot Y)$. The spatial
derivative at $X$ is
$
 I-3 sum_i lambda_(i)(X) P_(X-B_i)=I-3 P_X + O(T^(-3)).
$
Indeed expand the projectors to first order, obtaining the
linear correction $-D P_X [X]=0$ by homogeneity. The remainder
has size $O(T^(-3))$. Since $P_X$ is a bounded projection, the
derivative is uniformly invertible even at complex positions.


#pagebreak()
= Integer strengths and deleted holes

Set $L=ceil(exp(H))$. For the moment work with strengths divided
by $L$. Assign each weak label strength $1/L$. At the real
starting position $X_0$ on page eleven, round each $A_(i)(X_0)$
to the nearest multiple of $1/L$, with additive error $e_i$.
Use these rounded values as the given anchor strengths and
at other positions use $A_(i)(X)+e_i$. All inputs are within the
open factor-two box. Multiplying by $L$ at the end gives four
integer strengths of magnitudes comparable to $n^3 exp(H)$.

Write each weak parameter as $T+D alpha_j$ and let $I$ consist
of those weak indices with $abs(alpha_j)<=20$. This includes
the selected nodes, and in (4) consists of exactly those nodes,
since $d$ is a sufficiently small constant. In particular
$
               abs(I)<=n quad "in (3)", quad abs(I)=N+1
                     quad "in (4)".
$
Let $eta=exp(-H/100)$ and restrict to
$
        abs(z_l-alpha_j)>eta quad (l=1,2, quad j in I).
        quad (11)
$
All other factors of this kind stay away from zero since
$abs(z_l)<11$. By page eleven the squared distances at $X$
to all weak sites have modulus at least $c eta^2$.
The constant can depend on the one fixed $d$.

For each weak site independently choose either distance root at
$X$. In the spatial ball of radius $eta^5$ about $X$, each
squared distance differs from its central value by $O(eta^5)$.
Continue the chosen distance roots there using the square root
of the ratio near one. The weak contributions to the field
and its first derivative are bounded in norm by
$
          C n exp(-H) eta^(-3), quad C n exp(-H) eta^(-5),
$
respectively. The anchor rounding adds only $O(exp(-H))$ to
either bound. For $H>=C log n$ these are $o(eta^5)$ uniformly.

#pagebreak()
= A common input across every weak sign

Use the fixed inverse of the unrounded anchor derivative at $X$
from page twelve. Subtract this inverse applied to the full
field from the spatial variable. On the closed ball of radius
$eta^5$ the resulting map has derivative of norm $o(1)$ by
the uniform anchor second derivative bound and page thirteen.
It moves the center by $o(eta^5)$. Thus it has a unique fixed
point in the ball, giving a simple zero of the full force for
the chosen signs, with the required distance roots.

These continuations are holomorphic locally in the projected
variables and the chosen radicals, by uniqueness and the
implicit function theorem. They give distinct lifts for every
choice of weak signs. Indeed even if two continued positions
coincide, the radical at any differing weak label is opposite
there by the continuation formula. The input strengths are
*identical* for all these choices. At $X_0$ with positive weak
roots we obtain the regular physical lift $P$, by real uniqueness
and positivity of the continued radicals.

The #link(tr)[trace argument on page twelve] gives a bound
of one on the sum of the test over all these branches, including
at exceptional input strengths. Its assumptions hold since
the anchors affinely span space. Briefly, the test extends across
the exceptional inverse image by upper limits using boundedness.
Any finite list of simple branches continues at a common input,
and a submean on a generic line gives the same bound as at
generic inputs. The argument applies also to the extension
of $log U$ when that condition is imposed, using its local
upper bound.

Finally both the spatial scaling and the common strength scaling
are harmless. Scaling positions and distance roots by $T^3$
and strengths by $L$ is a biholomorphic change of variables in
(1), preserving simplicity, the relative strength box and the
test budget. We may pull back any test for the integer data
to the units used here.

#pagebreak()
= Keeping just the selected coordinates

For a selected node $xi_i$ its weak distance root at $X$
is exactly
$
                   h sqrt(J(1+h xi_i)) b_i
$
using (5) and the fixed square root on page eleven. At each
point of the model cover satisfying (11), evaluate the original
test at the true nearby lifts on page fourteen. Keep the
selected signs specified by $b$ and sum over *all* signs of
the other weak distance roots. Denote the result by $f(z,b)$.

Locally this is a sum of plurisubharmonic functions, and on
overlaps the extra signs are merely permuted. It is nonnegative
and has sheet sum at most one by the common input. At the
starting point one term is the weight of $P$, with the
appropriate choice of $b$. For the logarithmic subclass,
$log f$ is also plurisubharmonic. This follows from convexity
and coordinatewise monotonicity of the real log-sum-exp
function applied to the logarithms of the summands, first
cutting the latter off below and then decreasing to the limit.

On (11) put
$
      B(z)=sum_(l=1)^2 sum_(j in I)
             log frac(100,abs(z_l-alpha_j)).
$
This is positive and pluriharmonic. At the starting point it
is at most $C abs(I)$ since the imaginary parts have fixed
nonzero modulus. At the edge of every hole it is at least
$H/100$.

Take $F=max(0,f-200 B/H)$ on (11), and set it to zero on
the omitted region. Since $f<=1$, it is already zero on a
neighborhood of the holes within the domain. The extension
therefore meets all the model hypotheses, including (6).
Applying (7) at the starting point gives
$
                 U(P)<= C exp(-c sqrt(N)) + C abs(I)/H .
$
This proves the general estimates in (3) and (4), absorbing
the fixed prefactors by reducing $c$ for large $N$.

#pagebreak()
= The logarithmic subclass

If $log U$ is plurisubharmonic use
$
       F=max(0,1+(log f)/t-200 B/H), quad t=c_5 sqrt(N)
$
instead, with zero extension again. As on page nine its sheet
sum is at most $exp(t)$. Thus for $c_5>0$ sufficiently small its
starting value is $o(1)$ uniformly. For $H>=C abs(I)$ we have
$200 B/H<=1/4$ there, so $log f<=-t/2$ for large $N$. This
proves the remaining estimates.

== A comparison with sign tests

Suppose the test is given on the larger box
$1/n<abs(a_i/q_i)<n$. Even a normalization only after averaging
the trace over strength signs works. If
$
             avg_s T(s a)<=1
$
on a sign-invariant generic open set, $T$ is plurisubharmonic
there by continuation of the entire generic fiber. The bound
$T<=2^n$ gives the upper-limit extension and the same average
bound by submean on generic lines, as on #link(tr)[page sixteen
of the trace proof]. The #link(ann)[half-annulus comparison]
in each variable now gives $T(a)<=exp(8)$ throughout the generic part
of the factor-two box. Indeed apply the comparison centered at
$a$, with radius $n/2$, costing at most $(1+4/(n/2+1))^n$.
The extended tests used at exceptional inputs satisfy the
same comparison on all finite lists of simple lifts.

In particular suppose one takes the pointwise budget
$
               sum_s U(s a,x,s r)<=1
$
at every generic lift, with $s$ running over independent signs.
Changing both strengths and distance signs preserves (1).
Summing this inequality across one generic fiber and dividing
by $2^n$ bounds the sign-averaged trace by $C n^3$, since the
complex degree is at most $C n^3 2^n$. One may use the
#link(pm+"Annulus/Degree.lean")[Lean degree bound] here.
Consequently all our upper estimates apply with at most this
additional polynomial factor and the absolute comparison cost.

#pagebreak()
= Scope and scales

For illustration take $H=exp(n^(1/4))$ in (3).
Even allowing a different test for each physical lift, no
inverse-polynomial lower bound for its normalized weight is
possible throughout the consecutive integer grids with arbitrary
strengths. The same conclusion holds for a polynomial list of
tests with a polynomial total budget. At $H$ a sufficiently
large multiple of $n$ the logarithmic subclass already meets
this obstruction. With negative filler parameters (4) lowers
its required logarithmic scale further.

If only an additive superpolynomial loss is sought, take for
example $H=exp((log n)^2)$ in (3). Then $n/H$ decays faster
than every inverse polynomial. The general and logarithmic
estimates have different strength costs. The argument does
not assert an optimal threshold for either class.

The proof uses all of space for the complex comparison and
only one physical equilibrium. It is consistent with a uniform
polynomial count for moment-curve sites. One possible route
would distinguish configurations where almost all strengths
are very small before applying the sign test, as in the
#link(core)[weak-core argument]. Another could exploit a bound
on a whole set of difficult physical roots without requiring
a given weight at each root individually.

Here the four anchors have comparable absolute strengths,
and their alternating signs produce a bounded invertible
derivative after the cancellations on page twelve. This explains
why the obstruction applies even at a regular equilibrium
without relying on a singular root. We make no assertion about
the best trace weights at every equilibrium of these arrays,
or at an array attaining the maximum count for its size.

The only previous quantitative inputs used for the comparison
with sign tests are the generic complex degree bound and the
annulus maximum principle. The joint two-variable estimate
and the construction on the cubic are paper proofs.
