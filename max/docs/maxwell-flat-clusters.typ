#set document(title: "Many simple Coulomb roots below every low jet threshold")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let jt = link("maxwell-jet-tiers.typ")[low jet count]
#let ti = link("maxwell-tiers.typ")[tier argument]
#let ji = link("maxwell-jet-invariant.typ")[harmonic jet test]
#let df = link("maxwell-diffuse.typ")[averaged denominator criterion]
#let dl = link("maxwell-doubling-limits.typ")[quadratic growth examples]
#let sl = link("maxwell-strength-lines.typ")[strength lines]
#let grad = math.nabla
#let tr = math.op("tr")
#let deg = math.op("deg")

= Simple roots below low jet thresholds

Take $n$ sites $p_i$ in the real unit ball in three
dimensions and nonzero signed real charges $q_i$. Use
$
  max_i abs(q_i)=1, quad
  F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3) .
$
Suppose every matrix of four distinct columns among
$
                    (1,p_i,norm(p_i)^2), quad (0,0,1)
$
has least singular value at least $n^(-35)$.

The #jt gives a subexponential estimate where
some derivative of low order is large enough. How many
orders can we need, even at a cluster of simple roots?

*Result.* At a linear number of simple real roots
simultaneously, *all* derivatives through an order
linear in $n$ can be arbitrarily small. The roots can
be arbitrarily close to one another and stay at least
$n^(-3)$ from every site. The matrices $D F$ there
can be prescribed up to a common positive factor,
subject to symmetry, zero trace and invertibility.

The conclusion allows a positive fraction of
comparable charges and two further groups of arbitrarily
small charges. All partial sums containing the
comparable charges have exponentially small low jets
throughout a fixed complex ball, with only a distance
exclusion at one of the small groups.

These examples test the coverage of the hypotheses.
The exhibited number of roots is compatible with a
linear upper bound. The arguments are on paper.

#pagebreak()
= The arrays

For all sufficiently large $n$ put
$
 N=floor(n/2), quad b=floor(n/4), quad m=floor(n/64), \
 D=floor(n/8), quad h=floor(D/2), quad K=floor(n/32).
$
Use the following sites parameterized by $u>0$,
and the indicated numbers of labels.
$
 w(u)=(u,u^2,1), quad s(u)=1+u^2+u^4, quad p(u)=w(u)/s(u), \
 abs(A)=N, quad abs(B)=b, quad
          abs(C)=n-N-b .
$
Use $u in [1,2]$ on $A,B$ and $u in [n,2n]$ on $C$.
The sites can be fixed once
for all scales below and satisfy the margin on page one.

*Theorem.* Before the final common normalization
prescribe arbitrary nonzero signed charges with
$
        abs(q_i)<=e^(-n) quad (i in B), quad
        abs(q_i)<=n^(-20n) quad (i in C) .                    quad (1)
$
The labels in $B$ are interspersed among those in $A$.
Take any distinct $t_j in [1,2]$, $1<=j<=m$, and any
real symmetric trace-free invertible matrices $H_j$ of
size three. For every sufficiently small $rho>0$ one
can choose the charges in $A$ such that
$
  1/20<=abs(q_i)<=1 quad (i in A), \
  F(x_j)=0, quad D F(x_j)=tau H_j, quad x_j=rho t_j e_3,        quad (2)
$
with the same $tau>0$ for all $j$. We use $e_3=(0,0,1)$.
The field vanishes to order at least $h$ at zero.
Thus at each $x_j$, all Taylor coefficients of $F$
through degree $K$ tend to zero with $rho$. The
common normalization costs at most a factor twenty,
and the lower bound in (2) persists.

#pagebreak()
= A ball and all the cuts

Use the normalized charges from now on except during
the construction. For $T$ a subset of the labels write
$F_T$ for its field. On complex balls we use the bilinear
dot product inside the squared distances and Hermitian
norms for sizes. Allow local choices of square roots.

*Uniform estimate.* At every $x$ with
$
       norm(x)<=e^(-40), quad
       abs((x-p_i) dot (x-p_i))>=n^(-8) quad (i in C)         quad (3)
$
we have, simultaneously for all $T$ containing $A$,
$
   max_(abs(alpha)<=K)
       norm([y^alpha] F_T (x+y)) <= e^(-n/2) .                 quad (4)
$
Use the branches continued from positive distances at
zero for $A$. Every sign choice is allowed on $B,C$.
For $T$ disjoint from $C$, the distance exclusions in (3)
can be dropped. In particular the estimates hold near
the cluster even at complex points. The ball of
radius $n^(-4)$ about zero meets
none of the exclusions in (3).

The #dl also place a linear number of simple roots on
a short axis segment, with control of determinant signs.
There the two large Hessian directions stay large. Here
we prescribe the *whole* derivative matrix up to scale,
including independent choices of determinant signs,
at the same time as the high order at zero.

We give the proof, then apply (4) to the core scores
of the #jt. At the end we test the stability of the
cluster under changes of several strengths, including
arbitrary prescribed lists of additive directions.

#pagebreak()
= The rows to interpolate

Work before normalization and set $a_i=q_i sqrt(s(u_i))$.
The potential is
$
 V(X)=sum_i a_i R(u_i,X)^(-1/2), quad F=-grad V, \
 R(u,X)=1-2 w(u) dot X+s(u) X dot X .
$
The degree-$j$ Taylor coefficients in $X$ of the kernel
at zero are polynomials of degree at most $2j$ in $u$.
This follows by binomial expansion, using the two
degrees of the terms after the constant. Therefore impose
$
                  sum_i a_i u_i^l=0 quad (0<=l<=D) .         quad (5)
$
This makes the potential vanish through degree $h$
and the field through degree $h-1$.

For $X=z e_3$ write
$
     R_z=1-2z+z^2 s, quad d_z=w-z s e_3 .
$
The derivatives of the kernel giving the field and
its spatial derivative there are
$
         -frac(d_z,R_z^(3/2)), quad
         frac(s I,R_z^(3/2))-frac(3 d_z d_z^top,R_z^(5/2)) .
$
Since $d_z dot d_z=s R_z$, the matrix has trace zero.
For each of the $m$ values $z=rho t_j$, add to
$1,u,...,u^D$ the following eight scalar functions of $u$,
$
             frac(d_z,R_z^(3/2)), quad
             frac(d_z^top U d_z,R_z^(5/2)) .                  quad (6)
$
The first supplies three functions. In the second
take $U$ in a fixed basis of the five-dimensional
space of symmetric trace-free matrices. Prescribing
the sums against $a_i$ for these rows is equivalent
to prescribing the field and its trace-free derivative,
by the nondegenerate trace pairing.

#pagebreak()
= Independence on the carrier

For all sufficiently small $rho>0$ these functions
together with the polynomial rows are linearly independent.
Indeed each quartic
$
             R_z=(1-z)^2+z^2 (u^2+u^4)
$
has four distinct simple complex roots, by solving for
$u^2$. Different positive $z$ below $1/4$ have disjoint
root sets by strict monotonicity of $(1-z)/z$. Continue
a putative relation around a single root of one quartic.
It flips just that group of radicals. Thus each group
must vanish separately, leaving the polynomial part
zero as well.

An internal relation would have
$
                  d_z^top U d_z=R_z L(d_z)                    quad (7)
$
with $tr U=0$ and $L$ linear. At the four roots,
$d_z=(u,u^2,c)$ with $c=(1-z)/z$. On these vectors
the five independent quadratic monomials giving
$1,u,u^2,u^3,u^4$ up to nonzero constants show that
evaluation of quadratics has rank four. Its kernel
has dimension two and contains the independent forms
$
        X dot X, quad X_1^2-X_2 X_3/c .
$
Hence the trace-free candidates are multiples of the
second form minus one third of the first. On $d_z$ this
last form divided by $R_z$ is
$
                        frac(u^2,1-z)-s/3 ,
$
since $c-(d_z)_3=R_z/z$. This polynomial is outside
the span of $u,u^2,1-z s$ by independence of
$1,u,u^2,s$. Thus $U=0$ and then $L=0$, proving
the claim.

The argument so far concerns functions of $u$. We
still need independence on a finite set of nodes
and control of the charges as the centers coalesce.

#pagebreak()
= The limiting row space

We keep $n$ and the list $t_j$ fixed as $rho$ tends
to zero. Write $cal(V)_rho$ for the real span of
the rows (5), (6), viewed as functions on $[1,2n]$.
We show that there is a linear map $f mapsto P$ on
this space into polynomials of degree at most
$
                            D+12m+3                          quad (8)
$
such that, for some $eta_rho -> 0$,
$
       max_(1<=u<=2n) abs(f(u)-P(u))
                   <= eta_rho max_(1<=u<=2) abs(P(u)).        quad (9)
$
In particular the map is injective. There is no
restriction on the sizes of the coefficients of $f$
in the original rows.

Every polynomial in $u$ has a unique expression
$
                   sum_(r=0)^3 u^r P_r (s(u)).
$
Indeed $u^r s^l$ has degree $4l+r$ and is monic.
Put $d=floor(D/4)$, $beta_j=z_j^2/(1-2z_j)$,
$z_j=rho t_j$. In (6) a common denominator
$R_(z_j)^(5/2)$ leaves polynomial numerators of degree
at most eight. It follows that $f$ is a sum of four
functions $u^r f_r (s)$, with
$
  f_r (s) = A_r (s)+sum_(j=1)^m
                        B_(r j)(s) (1+beta_j s)^(-5/2), \
               deg A_r<=d, quad deg B_(r j)<=2 .
$
We use the Taylor series at $s=0$. They converge for
$abs(s)<=s(2n)$ for small $rho$. Truncate each at
order $d+3m$ to obtain $P$ as in (8).

#pagebreak()
= A recurrence after truncation

For one of the four functions let $a_l$ be its
Taylor coefficients in $s$. For $l>d$ put
$
       b_l=frac((l+3/2)(l+1/2) a_l,binom(-5/2,l)).
$
The binomial is the generalized binomial coefficient.
For large $n$ we have $d>=2$. Each $b_l$ is a sum
of terms $beta_j^l$ times polynomials in $l$ of degree
at most two. Indeed relative to $binom(-5/2,l)$ the two
preceding binomial coefficients have ratios
$
                 -frac(l,l+3/2), quad
                 frac(l(l-1),(l+3/2)(l+1/2)).
$
The factors $beta_j^(-1), beta_j^(-2)$ are constants
in this calculation.

Thus the sequence obeys the order-$3m$ monic recurrence
with characteristic polynomial $product_j (T-beta_j)^3$.
The difference operator with parameter $beta_j$ lowers
the polynomial degree by one on its group. The coefficient
at distance $v$ below the leading term is
$O_(n)(rho^(2v))$, $1<=v<=3m$.

More explicitly set $p=d+3m$,
$M=max_(d<l<=p) abs(b_l)$ and choose $C_n$ large.
With $theta=C_n rho^2<1$, the recurrence gives
$
               abs(b_(p+j))<=M theta^j quad (j>=1) .
$
Indeed take the sum of the coefficient bounds divided by
$theta^v$ to be at most one. Induct from $j=1$, using
also $abs(b_(p+j))<=M theta^j$ on the initial block
$j<=0$ where $p+j>d$. The normalized binomial factors
recovering $a_l$ from $b_l$ are bounded, by their
successive ratios or the binomial product formula.

#pagebreak()
= Approximation on all the nodes

The coefficients of the truncations in the basis
$u^r s^l$ are bounded by $O_(n)(1)$ times the maximum
of $abs(P)$ on $[1,2]$, by equivalence of norms on
a fixed finite dimensional space. This bounds each $M$
on the preceding page by the same type of estimate.
For $theta s(2n)<1/2$ the tail bound now gives (9)
by a geometric series.

We choose the $N$ sites in $A$ initially at
$
     v_j=3/2+frac(1,2) cos frac(pi j,N-1), quad 0<=j<N .
$
Put $omega_j=1$ except for $omega_0=omega_(N-1)=1/2$.
For every polynomial $P$ of degree at most $N-2$,
$
            sum_(j=0)^(N-1) (-1)^j omega_j P(v_j)=0 .        quad (10)
$
Indeed expand in the basis $T_l (2u-3)$ where
$T_l (cos t)=cos(l t)$. The cosines of orders $0$
through $N-1$ are orthogonal in the weighted sample
with squared norms at least $(N-1)/2$. This follows
by reflecting the grid to the full circle with
$2(N-1)$ points and summing the exponentials.
The last cosine gives (10).

The expansion coefficients are therefore bounded by
twice the maximum of $abs(P)$ on the grid. Consequently
$
  max_([1,2]) abs(P) &<= 2N max_j abs(P(v_j)), \
  max_([1,2n]) abs(P) &<= n^(2n) max_([1,2]) abs(P).
$
For the second bound use the Chebyshev recurrence
$T_(l+1)(x)=2x T_l (x)-T_(l-1)(x)$, giving
$abs(T_l (2u-3))<=(10n)^l$ on the larger interval.
The degree in (8) is at most $N-2$ for large $n$.

#pagebreak()
= Choosing the sites

We permit independent small changes of all the grid
points, retaining $u_j in [1,2]$ for $j in A$.
For a fixed $n$ we can use nonempty open intervals
about interior choices so close to the $v_j$ that
$
        abs(P(u_j)-P(v_j))<=
                  frac(1,1000 N^2) max_([1,2]) abs(P)
$
for every polynomial of degree through $N-2$. This
is continuity on the unit ball of that polynomial
space. Shrink the intervals to keep all gaps at
least $c n^(-2)$, using the cosine grid spacing.
Place the $b$ parameters of $B$ near the midpoints
of separate gaps, retaining this spacing with a smaller
$c$, and those of $C$ spaced at least one apart in
$[n,2n]$, still with small independent open choices.

For four finite labels, use the rows with entries
$1,p_1,p_2,p_3$ of their columns, writing $p_j$
here for coordinates of one site. Multiply the columns
by their respective $s$ to get rows $s,u,u^2,1$.
The determinant has modulus
$
                  (sum_i u_i) product_(i<j) abs(u_i-u_j)
$
on these four labels. Reduce $u^4$ by the monic
polynomial with the four given roots to obtain
this Vandermonde formula. With infinity use the
last four rows of the lifted columns. After scaling
the three finite columns, expansion in the infinity
column gives an ordinary three-point Vandermonde.

All $s$ are at most $20n^4$. The minors before
multiplication thus have modulus at least
$c' n^(-28)$, and the column norms are bounded.
This gives the claimed least singular value.
The distances to zero are $1/sqrt(s)$, between
$1/(5n^2)$ and $1/sqrt(3)$. This proves the site
and clearance assertions for small $rho$, including
the ball of radius $n^(-4)$ by the triangle inequality
applied to the change in the squared distance.

#pagebreak()
= Solving the equations

Let $M_f=max_(j in A) abs(f(u_j))$. For all sufficiently
small $rho$, (9) and the estimates on the last two
pages imply
$
       max_([1,2]) abs(P)<=4N M_f, quad
       max_([1,2n]) abs(f)<= n^(3n) M_f .
$
Indeed take $eta_rho<=1/(1000 N^2)$ and absorb the
errors in the grid estimate. In particular evaluation
on $A$ is injective on $cal(V)_rho$. By (10) and the
same errors we have
$
      abs(sum_(j in A) (-1)^j omega_j f(u_j))<=M_f/100 .
$
Here we index $A$ from zero as on the grid.
The prescribed terms in $B,C$ have total contribution
in absolute value at most $M_f/100$, by (1), since
$abs(a_i)=abs(q_i) sqrt(s(u_i))$ and on $[1,2]$
we have $abs(f)<=5N M_f$.

Take first the equations giving zero on all rows.
With $a_j=(-1)^j omega_j$ on $A$ the residual is a
linear functional on the evaluated rows with norm at
most $1/50$ for the maximum norm. Extend its negative
with the same bound to $RR^N$ by Hahn–Banach. Its
coefficients give a correction on $A$ with sum of
absolute values at most $1/50$.

By the independence on page five and injectivity on
$A$, we can now attain the data of (2), keeping
(5) and the field values zero. First solve on $A$
with unit scale for the matrix data, then take a
positive multiple so small that each further change
in $a_j$ is at most $1/8$. Thus
$1/4<=abs(a_j)<=5/4$ for $j in A$, giving (2)
since $3<=s<=21$ there. This proves the interpolation
assertions. It requires no uniform inverse bound for
the last change.

#pagebreak()
= Smallness from the moments

Write $M_(T)(j)$ for the largest norm of the Taylor
coefficients of degree $j$ of $F_T$ at zero.
First take positive branches at zero. For fixed $n$
the field on a fixed small ball about zero is uniformly
bounded as $rho$ decreases. The sites are fixed off
this ball and the strengths are bounded. Since (5)
annihilates the coefficients below degree $h$,
for $l<h$ we have
$
   max_(norm(x)<=3rho, abs(alpha)=l)
        norm([y^alpha] F(x+y))=O_n (rho^(h-l)).               quad (11)
$
For instance take Taylor bounds from the fixed ball,
then Cauchy estimates on polydisks of radius $rho$
about the new points. This proves the assertion of
arbitrary smallness at the prescribed simple roots.

For estimates independent of $n$ we separately
bound the two small groups. Put $R=10^(-3)$.
In the polydisk of radius $2R$ about zero, every
site of $A,B$ has squared distance of modulus
at least $1/40$. Indeed its squared distance at
zero is at least $1/21$, and the change has
modulus at most $2 norm(x) norm(p_i)+norm(x)^2$.
The fields for subsets of $B$ are bounded there
by $O(n e^(-n))$ even after normalization and with
all choices of signs. Thus at centers as in (3)
their Taylor coefficients of degree $j$ are bounded by
$
                          O(n e^(-n)) R^(-j) .                quad (12)
$
We also have $M_(A)(j)<=O(n) R^(-j)$ for all $j$.

At any point of (3) all the distances for $C$
continue on the polydisk of radius $n^(-9)$ with
their squares still of modulus at least $n^(-8)/2$.
Hence for every subset of $C$ the corresponding
coefficient bound on any signs is
$
                           O(n^13) n^(-20n+9j) .              quad (13)
$

#pagebreak()
= Translating the core estimate

By the exact cancellations at zero and (12), (13),
$
               M_(A)(j)<=e^(-9n/10) R^(-j)
                                 quad (0<=j<h)
$
for sufficiently large $n$. Here (13) at zero
applies since $s<=20n^4$. Consider now $F_A$ on
the polydisk about zero of radius $r=2e^(-40)$.
The sum of terms through degree $h-1$ is bounded
in norm by
$
      e^(-9n/10) sum_(j>=0) binom(j+2,2) (r/R)^j .
$
For the remaining terms the bound is
$
       O(n) sum_(j>=h) binom(j+2,2) (r/R)^j .
$
We have $r/R<=e^(-32)$ and $h>=n/16-2$.
For the tail take Cauchy bounds on a polydisk
of radius $e^(-40)$ at the center in (3). This
gives coefficient bounds
$
           O(n^3) e^(-32h+40K)<= e^(-3n/5)
$
through order $K$. For the lower-degree polynomial
use the first estimate instead with $r=R/2$, still
giving $O(e^(-9n/10))$. At the same centers the
available radius $R/4$ gives Taylor coefficient bounds
$
      O(e^(-9n/10)) (4/R)^K <= e^(-3n/5)
$
through order $K$. Adding the bounds and (12), (13)
gives (4). No choice of the subset of the two small
groups is required before constructing the field.

Smallness away from zero here has a prescribed rate
in $n$, whereas (11) at the cluster can meet any
prescribed positive tolerance, even one depending
on $n$ and the small charges.

#pagebreak()
= What the jet tests see

In the notation of the #jt use
$
   d(x)=min(1,min_i norm(x-p_i)), \
   cal(J)_k (x)= max_(1<=abs(alpha)<=k)
      d(x)^(abs(alpha)-1) norm([y^alpha] F(x+y)) .
$
Since $d<=1$, for every $k<=K$ the tests at all $m$
simple roots are simultaneously arbitrarily small.
In particular varying the tested order anywhere
up to $K$ does not guarantee that any of them
reach even a threshold specified after seeing the
parameters in (1).

Here is what happens if one tries the internal
core scores directly. Take $k=n^(o(1))$, any fixed
$delta>0$ and
$
       35 log n <= J <= n^(1-delta) .
$
Use label one from the largest normalized strengths.
It belongs to $A$. In ordinary coordinates the core
jets at real points in (3) are those of $r_1 F_T$
with $r_1=norm(x-p_1)$ held constant when taking
derivatives. This is page four of the #jt on
the physical branches.

For any core cut at log depth at least $J$ we have
$T supset.eq A$, by (2). Thus all coefficients
through the order of the #ji are at most $2e^(-n/2)$,
since that order is polynomial in $k$. In particular
at every such core the vector $I$ of that test satisfies
$
                         norm(I)<= e^(-n/3) .                 quad (14)
$
Indeed its first tensor factor consists of minors
of positive degree in the jet, while the second
is a polynomial. More directly the whole vector
vanishes at the zero jet. Apply the upper bound (3)
of the #ji on the complex unit disk multiplying a
jet of coefficient maximum one. The bound is
$exp((k+2)^C)$ for some absolute $C$. The Schwarz
lemma on each unit linear functional proves (14).

#pagebreak()
= Scores and strength profiles

For instance take the cores $T_j$ at depths
$R_j=a^j J$ with $2<=a<=(k+2)^C$, $1<=j<=N_0$,
$N_0>=1$. For every choice of components $sigma_j$ in
the score on page five of the #jt, at every
prescribed root,
$
  frac(log(1/r_1^2),J)+sum_(j=1)^(N_0) frac(log abs(sigma_j),R_j)
       <= O(1/J)-frac(n,3 a J) .
$
Here $r_1$ is bounded above and below by positive
constants. Even the first summand from the cores
therefore forces a loss exceeding every fixed
polynomial in $k$. This covers any list of levels
in these ranges, without asserting that a lower
bound on this particular score is necessary for
other arguments.

The first cut of the #ti cannot use $o(n)$ large
charges. Its threshold on the depth after the first
$l$ charges is at least a positive constant times
$(l+1) log n$, and here $N$ charges have bounded
depth. The strengths in (1) can in particular use
several different depths of order $n log n$ on $C$,
along with depths of order $n$ on $B$. There is
no need for a gap larger than every polynomial.

The #df also fails in this normalization. In its
notation take the real null test $(1,0,0)$. The
clipped depths are $O(1)$ for $A,B$ and at least
$4 log n$ for $C$, since $norm(p_i)^2=1/s(u_i)$.
Every weight list with $max_i w_i log(1/abs(q_i))=
o(log n)$ puts $o(1)$ total weight on $C$ by (1).
Thus the unweighted average exceeds the weighted
average by at least $c log n$, violating the real
test. This verifies failure of the stated criterion,
without excluding changes of coordinates or a
different choice of analytic test.

#pagebreak()
= Varying a few strengths

The scale of the cluster also matters in moving the
strengths. Here is a simultaneous statement for
prescribed additive perturbations. Before choosing
the sites, specify any finite or countable list of
linear subspaces $E$ of $CC^n$ of dimensions
$
                     1<=l=dim E<=m .
$
For example take every coordinate subspace in
these dimensions. We can choose sites as on page
nine so that the following holds for each fixed
$E$ and all sufficiently small $rho$.

Start at the normalized charges and add any vector
$b' in E$. Suppose the new field has a zero in each
of at least $l$ distinct balls
$
                        B(x_j,rho^(2m)) .                     quad (15)
$
Complex points are allowed, using the branches
continued from positive distances at zero. Then
$
                    norm(b')<=C_E rho^(h-2l+2) .             quad (16)
$
The constant can depend on $n$, the sites, $E$
and the $t_j$. The scale threshold may also depend
on these data. No uniformity over the list of
subspaces is claimed for these constants.

For one direction this forces an arbitrarily short
interval on a real parameter line if even *one*
of the indicated balls must retain a root. Compare
the estimate for #sl, which controls exceptional
intervals in parameter space without excluding
the original parameter. Our conclusion does not
control roots that have moved outside all the balls.
It concerns transfer through the original neighborhoods.

#pagebreak()
= The choice of sites for the variations

For each $E$ we require that the $l$ linear functionals
$
      b' mapsto sum_i b'_i u_i sqrt(s_i) s_i^r ,
               quad 0<=r<l, quad s_i=s(u_i)                  quad (17)
$
be independent on $E$. Select a matrix with $l$
columns forming a basis of $E$. The determinant
of the matrix of (17) on this basis expands over
the $l$-element label sets $I$. For each $I$ the
corresponding minor of the basis matrix multiplies
$
       product_(i in I) (u_i sqrt(s_i))
                    product_(i<j " in " I) (s_j-s_i) .
$
Use increasing label order for the minors. The
functions in this expansion are real analytic on
all real lists $u_i$, with complex coefficients
allowed. They have distinct parities in those
variables, since each $s_i$ is even. A nonzero
minor exists and its factor is not identically
zero. By sign averaging, the sum cannot vanish
identically. Thus its zero set has empty interior
in every product of open intervals on page nine.

By the Baire category theorem we can impose all
the nonvanishings at once within that open set.
For coordinate subspaces this step is unnecessary,
since the factors are already nonzero for distinct
positive nodes.

For multiplicative changes confined to $l$ labels
one may use (16) on the corresponding coordinate
subspace. It controls the actual additive changes
in the charges. An estimate of the relative changes
would also depend on the original magnitudes of
the charges. Arbitrary directions chosen *after*
seeing the array need not obey (16), as shown by
common rescaling.

#pagebreak()
= Measuring the perturbation at the cluster

Fix $l$ distinct indices of the prescribed roots.
On the axis at $z=rho t_j$ the first field component
of the perturbation, multiplied by $-(1-2z)^(3/2)$,
is
$
               sum_i b'_i u_i sqrt(s_i)
                            (1+beta_j s_i)^(-3/2).
$
Here $beta_j=z^2/(1-2z)$. Through the powers
$0,...,l-1$ of $beta_j$, the vector of these $l$
readings is the map (17) followed by the diagonal
matrix of generalized binomials $binom(-3/2,r)$ and
the Vandermonde matrix with entries $beta_j^r$.
Its inverse norm is at most $C_E rho^(-2l+2)$.
Indeed extract $rho^(2r)$ in each column of the
Vandermonde matrix. The remaining matrix tends to
an invertible matrix on the distinct $t_j^2$.

The omitted tails have operator norm $O_(n)(rho^(2l))$
on the space of perturbations. Moving each argument
within (15) adds an error of norm $O_(n)(rho^(2m))$,
by the fixed distances from the sites for fixed $n$
as $rho$ decreases. Keep the same central scaling
factors in the readings. These errors can be absorbed
in the inverse bound, since $m>=l$. At the new
zeros the readings must cancel those of the old
field. By (11) the latter are $O_(n)(rho^h)$, also
after normalization. This proves (16), taking the
maximum over the finite choices of indices.

For any fixed $n,rho$ the prescribed roots are simple
and so persist under sufficiently small arbitrary
changes of the data. The jet bounds at those roots
with any strict slack persist as well. The example
does not require all roots of the array to be regular.
Neither the loss in (16) nor the failure of the jet
tests here gives a lower bound of superlinear size
for the number of equilibria.
