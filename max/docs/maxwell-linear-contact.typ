#set document(title: "Linear radial order on an enabled parabolic contact")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pj = link("maxwell-pencil-jets.typ")[pencil estimate]
#let og = link("maxwell-opposite-grid.typ")[opposite-pair estimate]
#let grid = link("maxwell-symmetric-grid.typ")[grid estimate]
#let ord = math.op("ord")
#let ii = math.upright("i")
#let one = $bold(1)$

= Linear radial order on one disk

Take sites $(T,T^2,0)$ on a parabola, in opposite
pairs of parameters with opposite charges. We use the
complex equations for the Coulomb field off the site
plane. At a circle through four sites one can often
obtain a count using just the first few coefficients
of a scalar equation $R$ on a contact disk.

*Result.* There are absolute constants $c>0,C_*>0$
such that for every sufficiently large even $n$ one
can choose $n$ such sites and nonzero real charges
with
$
    abs(T_i)<=1, quad abs(T_i-T_l)>=n^(-3) quad (i!=l), \
                    n^(-4)<=abs(q_i)<=1 .
$
There is an exact nonreflected four-site contact and
a choice of signs and cube roots there for which
$
          k=floor(c n), quad ord_0 R=2k+5, \
                        abs([t^(2k+5)]R)=e^(-C_* k) .          quad (1)
$
The disk is enabled in the #og with any sufficiently
large fixed cutoff exponent. The construction works
even with a nonzero initial exterior force. It lies
exactly on a null line in the #pj. We can also
realize a linear number of distinct simple complex
equilibria arbitrarily close to this contact, by small
changes of the exterior charges within opposite pairs.

This is a lower bound on how many orders a uniform
test for a nonzero radial jet can require. We give no
matching upper bound on that order. The examples are
on complex sheets. They give no such lower bound on
the number of physical equilibria at these positions.
All constants below are absolute after fixed choices.

#pagebreak()
= Quartics and the radial graph

Use $v(T)=(1,T,T^2)^top$ and a monic quartic
$
          P(T)=T^4+A T^2+B T+D .
$
Take the equations
$
           r_i^2=P(T_i)!=0, quad
           sum_i frac(q_i v(T_i),r_i^3)=0 .                  quad (2)
$
In spatial coordinates $X=-B/2,Y=(1-A)/2$ and
$Z^2=D-X^2-Y^2$. Thus at $Z!=0$ the three rows
are equivalent to the zero-field equations, using
the chosen radicals.

Let $I$ consist of four nodes with sum zero and
distinct absolute values. Write
$
 Q=product_(i in I)(T-T_i), quad
      C_i=frac(Q'(T_j),Q'(T_i)) quad (i in I)
$
with a fixed $j in I$, and use $q_i=frac(1,Q'(T_i))$
on $I$ before a final common scaling. Then
$sum_(i in I) C_i v(T_i)=0$ by interpolation. The
quartic $Q$ is a contact center, giving a circle
through the four sites since they give four zeros
of the squared-distance polynomial there. In fact
$Z^2$ is the negative squared radius of the circle.

Write $J=I without {j}$, $M=(v(T_i))_(i in J)$
with the vectors as columns, and use $P[y]$ for
the monic quartic as above with values $y_i$ on
$J$. Thus
$
   P[0]=Q, quad P[y](T_j)=-sum_(i in J) C_i y_i .
$
Fix any signs of the exterior radicals at $y=0$
and use them by analytic continuation nearby. Let
$
   G_i (y)=frac(1,q_j C_i)
    (M^(-1) sum_(l in.not I) frac(q_l v(T_l),P[y](T_l)^(3/2)))_i
                  quad (i in J).
$

#pagebreak()
= Which coefficients can be prescribed?

Use $t=r_j$, $u=t^2$, with $r_i/t$ initially one
on $J$. In this disk (16) of the #pj becomes
$
   z=G(y), quad y_i=u (1-t^3 z_i)^(-2/3), \
   R(t)=P[y](T_j)-u=-sum_(i in J) C_i (y_i-u).               quad (3)
$
Indeed $M^(-1)v(T_j)=-(C_i)_(i in J)$, giving
$q_i (t/r_i)^3=q_j C_i (1-t^3 z_i)$. Use powers
near one. The first line has a unique holomorphic
solution near zero by the implicit function theorem.
The second gives the remaining equation. All exterior
signs in the construction are fixed in advance.

Use the bilinear form and linear functional
$
     [z,w]=sum_(i in J) C_i z_i w_i, quad
           l(z)=[#one,z], quad #one=(1,1,1)^top .
$
Since $[#one,#one]=-1$ the plane $l=0$ is
nondegenerate. Choose a fixed unit vector $e$ on
one of its two complex null lines.

*Stronger form of (1).* Put $delta=e^(-C_* k)$.
For any two lists $f_m,b_m in CC$ with moduli
at most one for $1<=m<=k$ we can choose charges
meeting the bounds of page one so that
$
   G(0)=delta e, quad [t^5]R=[t^6]R=[t^8]R=0, \
   [t^(2m+5)] R=-delta f_m, quad
                [t^(2m+8)] R=-delta^2 b_m .                 quad (4)
$
The orders below five vanish as well. This gives
(1) by taking just $f_k=1$ and the rest zero.
The $t^5$ displacement of $y$ from $u #one$ is
$(2/3)delta e$, nonzero and transverse to the line
by $l(e)=0$.

We first describe the positions and a linear
interpolation of moments, then prove (4).

#pagebreak()
= Four roots and twelve sampling centers

Take $a=1/4$, $b=2/3$ and put
$
               Q(T)=(T^2-a^2)(T^2-b^2)+B T
$
with a sufficiently small *fixed* $B>0$. Its four
simple real roots give $I$. They lie strictly inside
$(-1,1)$, have sum zero and no two are opposite.
For each $i in I$, consider
$
                  Q(T)=Q(-T_i)=-2 B T_i .                   quad (5)
$
It has four simple real solutions in $(-1,1)$ since
the right side tends to zero with $B$. Besides
$-T_i$ denote them by $S_(i r)$, $1<=r<=3$.
Thus each mirror of an internal node shares its
value of $Q$ with three other parameters. This lets
us replace the mirror's column by interpolation.

The twelve numbers $eta_(i r)=abs(S_(i r))$
are distinct and different from the $abs(T_l)$,
$l in I$. Indeed equal solutions force equal right
sides. A solution and its negative for indices $i,l$
would force the first to equal $T_l-T_i$ by
subtracting (5). In the limit $B->0$ no difference
of two of $plus.minus a,plus.minus b$ is itself one
of those four numbers. This excludes the coincidence
for all sufficiently small $B$. No $S_(i r)$ can
equal $plus.minus T_l$ by (5) and the deletion of
$-T_i$.

Choose disjoint fixed closed intervals
$[eta-r_0,eta+r_0]$ in $(0,1)$ about these twelve
centers, with a common $r_0>0$, avoiding all four
$abs(T_l)$. On these intervals and their negatives
$abs(Q)$ has fixed positive upper and lower bounds.
Each interval is used as two half intervals with
common endpoint $eta$. All the choices up to here
are independent of $n$.

#pagebreak()
= Samples and signs

Start with $I$ and its four mirrors, giving each
mirror the opposite charge. Split $(n-8)/2$ as
evenly as possible into 24 positive integers $N$,
one for each half interval $D$. If $D$ has center
$x_0$ and half-length $d$, take the $N$ nodes
$
     T=x_0+d cos frac((h-1/2)pi,N), quad 1<=h<=N .
$
For each include $-T$ too. The gaps between
adjacent samples and from the endpoints within
each interval are bounded below by $c_0/n^2$,
using the difference of cosines. Hence the gap
condition holds for large $n$.

For nonzero real $x$ use $sqrt(x)>0$ for $x>0$
and $ii sqrt(abs(x))$ for $x<0$ as initial
conventions. Take the corresponding radicals of
$Q(T_l)$ on the four mirrors. In a new pair use
these conventions on $T>0$ and take this radical
on $-T$ multiplied by $sigma$, where $sigma=1$ for
a left half interval and $-1$ for a right half.
Charges will be $q,-q$ in this order on each new
pair. In particular among the exterior radicals
the convention is changed only a bounded number
of times in increasing order of parameter.

== The enabled test

In the directed cycle in increasing order, including
the closing edge, take the center product on edges
whose ends are both exterior,
$
       Y_"out"=product_(i arrow.r l)
                         frac(1+beta r_i/r_l,2).
$
Use $1-2/n<=beta<=1-1/n$ chosen as on pages five
and six of the #grid, in particular giving modulus
at least $n^(-12)$ on each such factor. This is
possible simultaneously for both signs and all
listed centers by avoiding the indicated intervals
of biases. We use the same lower bound for any
such choice of bias.

#pagebreak()
= The cutoff and the moment columns

Each of the 48 signed half intervals gives a string
of exterior radicals on a fixed ray. The product
of the moduli of the factors within such a string
is bounded below by a positive absolute constant.
Indeed on those edges use
$
             frac(1+beta r_i/r_l,2)>=sqrt(beta r_i/r_l)
$
and telescope, using the fixed upper and lower
bounds and $beta^(n/2)>=e^(-2)$ for large $n$.
All other exterior edges are among a bounded number
of string ends and singleton mirrors. Thus
$abs(Y_"out")>=n^(-C_1)$ with an absolute constant.
In the #og the quartet is listed since its defect
is zero and its linear coefficient is nonzero.
The enabled test of page six of the #grid is
$abs(Y_"out")>=exp(-C_2 E)$, $E>=log(n+2)$.
Our tuple passes for every fixed $C_2$ sufficiently
large. This concerns the original center, and also
persists under sufficiently small changes with slack.

For $K=k+2$ and $0<=h<K$, write
$
   F_h (T)=frac(v(T),Q(T)^(3/2+h)), quad
   F(T)=(F_h (T))_(0<=h<K)
$
using the initial conventions without sign changes.
Treat the range as a real vector space of dimension
$6K$, with real and imaginary parts separate.
A free pair sampled at $T>0$ gives the column
$
                   A_T=F(T)-sigma F(-T) .
$
The four fixed mirrors contribute
$
              b_*=-sum_(i in I) frac(F(-T_i),Q'(T_i)).
$
The $K$ coefficients of $G(u #one)$ starting at
order zero are obtained from
$b_*+sum_T q_T A_T$ by fixed invertible row maps
and factors $binom(-3/2,h)$. Indeed $P[u #one]=Q+u$.

#pagebreak()
= An interval estimate

On one half interval $D$ let $L$ be any real
functional on the moment space. Write
$
          H(T)=L(F(T)-sigma F(-T)), quad T in D .
$
There are real polynomials $U,V$ of degree at most
$4K$ such that
$
      H(T)=frac(U(T),abs(Q(T))^(K+1/2))
                  +frac(V(T),abs(Q(-T))^(K+1/2)).             quad (6)
$
Indeed factor out the common denominator in each
term. Up to signs the polynomial $U$ is
$
        sum_(h=0)^(K-1) p_h (T) Q(T)^(K-1-h),
                   quad op("deg") p_h<=2 .
$
The coefficients of $p_h$ are those of $L$ on
the real parts if $Q(T)>0$ and on the imaginary
parts otherwise, up to signs. The same description
applies to $V$ using $Q(-T)$ and replacing $T$ by
$-T$ in the quadratic polynomials.

We claim for the maximum coefficient norms
$
    max(norm(U),norm(V)) <= e^(C_3 K) sup_D abs(H).           quad (7)
$
Normalize the left side to one when nonzero.
Regard the absolute values on the right of (6)
as the polynomials with the sign chosen positive
on the interval. On a fixed complex neighborhood
of $D$ the expression extends holomorphically with
modulus at most $exp(C K)$ by the coefficient bound.
Continue along a fixed loop from an interior point
around just one simple zero of $Q(T)$, avoiding the
zeros of both quartics. They have no common root.
Along a finite chain of disks about this loop the
same upper estimate holds, since the distance to
the roots stays bounded below. On returning to the
initial disk the first summand alone changes sign.

#pagebreak()
= Recovering both summands

Let $M_0=exp(C K)$ dominate the above upper bounds
and write $s=sup_D abs(H)/M_0$. Then initially and
on returning, on a smaller fixed disk we have
$
                 abs(H)<=M_0 s^theta
$
for a fixed $theta>0$. For example to start from
a segment $[x-r,x+r]$ inside $D$, pull back by
$T=x+r(z+1/z)/2$ in $1/2<=abs(z)<=2$, choosing
$r$ small. The circle of radius one gives the
segment. The three-circles theorem gives the claim
in a smaller annulus and hence a disk about $x$.
Continue by the same theorem on overlapping disks,
taking a bounded number of short steps in the fixed
chain. For $s=0$ use analytic continuation directly.

Taking sums and differences and removing denominators
on this disk yields upper bounds $e^(C K) s^theta$
for $U,V$. Their coefficients obey the same estimate
after increasing $C$ by Cauchy's formula and translation
of the center. The normalization proves (7).

Now set $T=x_0+d(z+1/z)/2$ for the entire interval
$D$. For some fixed $R>1$ the image of
$R^(-1)<=abs(z)<=R$ lies in its holomorphic
neighborhood. By (7) the composition has modulus at
most $e^(C K) sup_D abs(H)$ there, with the loss
absent on the unit circle. Apply three circles
again. On
$
                    abs(log abs(z))<=c_1/K
$
for a fixed sufficiently small $c_1>0$ the bound is
at most $C sup_D abs(H)$. Thus in the angular variable
$z=e^(ii phi)$ the derivative on the real axis is at
most $C K sup_D abs(H)$ by the Cauchy estimate. All
intervals are fixed and we use common constants.

#pagebreak()
= Sampling with a deletion

Take $c$ sufficiently small in $k=floor(c n)$.
Then each $N$ on page five is a sufficiently large
fixed multiple of $K$ or larger. Every angle in
$[0,pi]$ is within $2pi/N$ of a sampled angle even
after deleting one sample. The last derivative bound
therefore gives
$
           sup_D abs(H)<=2 max_(T " retained in " D)
                                             abs(L(A_T)).    quad (8)
$
Let $M_L$ be the maximum on the right without the
two, over all retained samples in all half intervals.

We record two different consequences. First, for
every sampling center the two versions of (8)
bound both $L(F(eta))$ and $L(F(-eta))$ by $2M_L$
using the opposite signs. For each $i in I$,
interpolate the quadratic vector $v$ at the three
$S_(i r)$ to get $v(-T_i)$. By (5) all the denominators
and their sign conventions agree at these four
arguments. The fixed interpolation coefficients
therefore give
$
                           abs(L(b_*))<=C M_L .               quad (9)
$

Second, for the maximum norm of the real coefficients,
$
                           norm(L)<=e^(C K) M_L .             quad (10)
$
Indeed on each interval, (7) bounds the polynomial
coefficients by $e^(C K) M_L$. The coefficients of
the quadratic polynomials in the representation of
$U$ have the same bound after enlarging $C$. To
check this, on a fixed small complex disk about
zero in the variable $w$, take three holomorphic
distinct roots of $Q(T)=w$ starting at three of
the simple roots. Their Vandermonde matrix has
bounded inverse. The three evaluations of $U$ give
bounds $e^(C K) M_L$ on the three polynomials in
$w$ collecting the coefficients of $1,T,T^2$ in
the representation. Apply Cauchy's estimate through
order $K-1$. The argument applies to $V$ as well.

#pagebreak()
= Real charges and a right inverse

To see that (10) includes both parts of $L$, each
$S_(i r)$ is one of $plus.minus eta$. Thus the
first or second polynomial recovers the coefficients
for the sign of $Q(-T_i)$. Both signs occur since
the four roots have both signs and $B>0$.

Let $A$ denote the real linear map with columns
$A_T$, now with no deletions. We write $abs(x)_1$
for the sum of absolute values of real coefficients.
By (9) there is $x^0$ with
$
                     A x^0=-b_*, quad abs(x^0)_1<=C .
$
This is finite-dimensional convex separation applied
to the symmetric convex hull of the columns.
By (8) upon deleting the sample $T$, the removed
column belongs to twice the symmetric convex hull
of the others. Thus there is $d^T in ker A$ with
$(d^T)_T=1$ and $abs(d^T)_1<=3$.
Add to $x^0$ the vector
$
                  1/n sum_T theta_T d^T
$
for independent real uniform $theta_T$ on $[-1,1]$.
The new vector still has bounded sum norm. In any
one coordinate the probability of modulus below
$n^(-3)$ is at most $n^(-2)$ by conditioning on all
the other variables. Fix a choice avoiding all such
events. These are our base free charges. Their
exterior force on the straight line vanishes through
order $K-1$.

Finally (10) and the same separation argument realize
each real coordinate vector with sum norm at most
$exp(C K)$. Combining these preimages with the inverse
row transformations on page six gives a real linear
right inverse for the changes in the first $K$
Taylor coefficients of $G(u #one)$. Its norm from
the maximum norm to the sum norm is at most $e^(C K)$,
since the binomial factors have modulus at least one.

#pagebreak()
= Two uses of the moments

For the base charges and for changes of sum norm
at most one the functions $G(y)$ are bounded by
a fixed constant on a common fixed polydisk. Indeed
the exterior evaluations at the center are bounded
away from zero by the fixed choices, and the
perturbations from $y$ are given by fixed quadratic
interpolation. On a smaller polydisk the first
several derivatives have the same bounds. The
coefficient of order $h$ in $G(u #one)$ is thus
bounded by $C^(h+1)$.

As a first example one may keep those coefficients
zero up to order $k-1$ and set the coefficient at
$k$ equal to $delta v$ for a fixed vector with
$l(v)=3/2$. This costs $e^(O(k)) delta$ in the sum
norm of the charges. For $delta=e^(-C_* k)$
with $C_*$ large enough this preserves the lower
charge bound with a factor two of slack in $n^(-3)$.
In (3) we have
$
 z=G(u #one)+O(t^5 norm(z)) .
$
Therefore $R=-delta t^(2k+5)+O(t^(2k+7))$, which
already gives (1) after a common rescaling of the
charges. Here and in order statements the data can
be fixed before $t$ tends to zero.

To prove (4) we use instead the prescription
$
 G(u #one)=delta h(u)+O(u^(k+2)), quad
 h(u)=e+sum_(m=1)^k h_m u^m .                                quad (11)
$
Apply the same right inverse to $delta$ times this
list with last coefficient zero. We use the same
fixed base and right inverse for all choices of $h$.
In particular at $delta=0$ the resulting function
$G=G_0$ is independent of $h$. We take $C_*$ large
after all other constants.

#pagebreak()
= A regular graph as the scale tends to zero

Write
$
   y=u #one+delta t^5 a, quad z=delta Z_0, \
   A(u)=partial_y G(u #one), quad
   G(y)=G(u #one)+delta t^5 A(u) a+delta^2 t^10 B(t,a).
$
Here $B(t,a)$ denotes a vector Taylor remainder
after extracting the displayed factors. Its value
at $delta=0$ is quadratic in $a$ with coefficients
depending holomorphically on $u$. This notation
for a function is separate from the fixed linear
coefficient of the quartic.

For the finite coefficient calculation substitute
$delta h$ for $G(u #one)$ only in this expansion.
Writing $(1-s)^(-2/3)=1+(2/3)s+s^2 psi(s)$, so
$psi(0)=5/9$, solve the modified equations
$
 Z_0=h+t^5 A(u) a+delta t^10 B(t,a), \
 a_i=2/3 (Z_0)_i+delta t^3 (Z_0)_i^2 psi(delta t^3 (Z_0)_i). quad (12)
$
For $delta!=0$ the actual equation after division
by $delta$ differs by $O(t^(2k+4))$. Consequently
the jets of $a$ through order $2k+3$ agree, since
at zero the implicit Jacobian is invertible. Thus
through those orders
$
                 frac(R(t),-delta t^5)=l(a).
$

Use the symmetry (17) of the #pj. It follows by
differentiating $G$, since
$partial_(y_i) P[y](T_l)=(M^(-1) v(T_l))_i$.
Consequently
$
  l(A(u) a)=[A(u) #one,a]
           =delta [h'(u),a]+O(u^(k+1)).
$
This uses the extra zero coefficient at $k+1$
in (11).

#pagebreak()
= The two regularized lists

Define the analytic function from (12)
$
 W(t)=& sum_i C_i (Z_0)_i^2 psi(delta t^3 (Z_0)_i) \
         &+2/3 u [h'(u),a]+2/3 t^7 l(B(t,a)).
$
The last identity on page twelve gives, through
order $2k+3$ in $t$,
$
                     l(a)=2/3 l(h)+delta t^3 W(t).            quad (13)
$
The factor $delta$ on the right is essential for
the odd powers of $t$. Define two outputs for
$1<=m<=k$ by
$
  F_m=[t^(2m)](2/3 l(h)+delta t^3 W(t)), \
                          H_m=[t^(2m)] W(t) .               quad (14)
$
The unlisted initial terms are accounted for by
$l(e)=0$ and $W(0)=(5/9)[e,e]=0$.
Thus $F_m=f_m,H_m=b_m$ give (4).

We show solvability by a uniform contraction.
Choose a fixed two-dimensional complex subspace
$V$ on which $v mapsto (l(v),[e,v])$ is invertible.
Such a subspace exists since $e,#one$ are independent
and the form is nondegenerate. Restrict all $h_m$
for $m>=1$ to $V$. Use a small fixed $r>0$ and
the following input and output norms
$
  norm(h-e)_r=sum_(m=1)^k r^m norm(h_m), \
  norm((F,H))_r=sum_(m=1)^k r^m
                (abs(F_m)+frac(abs(H_m),1+m)).
$
On vectors of length three use a fixed Euclidean
norm. All maps between these two normed spaces
can be considered over the reals. The dependence
of $G$ on the assigned moments is real linear
apart from the fixed base term.

#pagebreak()
= The map at zero scale

At $delta=0$ the solution of (12) is given by
$
   Z_0=D(t)h, quad a=2/3 D(t) h, \
   D(t)=(I-2/3 t^5 partial_y G_0 (u #one))^(-1) .
$
The matrix is uniformly bounded and holomorphic on
a fixed disk, and $D(0)=I$. Here $I$ denotes the
identity matrix. Substitute in $W$. Its even part
has the form
$
     5/9 [h,h]+4/9 u [h',h] \
        +h^top N_1 (u) h+u (h')^top N_2 (u) h .              quad (15)
$
Both matrices are bounded and holomorphic on a fixed
disk in $u$ and vanish at zero. Indeed take the
even parts in $t$ of the matrix coefficients.
The $B$ term has the additional factor $t^7$ and
is quadratic at this scale. This proves (15)
without using estimates on $h$.

Use the linear map $L$ with outputs
$
       2/3 l(h_m), quad frac(10+4m,9) [e,h_m] .
$
Its inverse norm is bounded by a fixed constant
independent of $k,r$ by the choice of $V$. At zero
scale write the outputs (14) as
$
                      L(h-e)+E_0 (h).
$
On $norm(h-e)_r<=epsilon<=1$, for $r$ sufficiently
small, the remainder satisfies
$
      norm(E_0 (e))_r<=C r, \
       norm(E_0 (h)-E_0 (g))_r<=C(r+epsilon) norm(h-g)_r .
$
Indeed the first two terms in (15) produce exactly
the second component of $L$ at linear order about
$e$, plus terms quadratic in $h-e$. The matrices
have sum norms of their Taylor series with weights
$r^m$ at most $C r$ by Cauchy.

#pagebreak()
= Uniform estimates after division

To justify the last bounds, weighted sums without
the divisor $1+m$ are submultiplicative by convolution.
In a product involving $u h'$ each multiplied index
is at most the output index $m$. The divisor $1+m$
therefore absorbs the derivative, even after taking
a difference of products.

Now keep $r,epsilon$ fixed. Let $E_delta (h)$ denote
the outputs (14) minus $L(h-e)$ on the same ball at
$delta>0$. For a constant $C'$ fixed before $C_*$
we claim the uniform estimates
$
         norm(E_delta-E_0)_"sup"
              +op("Lip")(E_delta-E_0)<=delta e^(C' k) .       quad (16)
$
Here the norms on input differences and on outputs
are those of page thirteen. Take $delta e^(C' k)$
sufficiently small.

In detail, the Taylor coefficients of $h$ and
of a unit input direction are bounded by $2 r^(-k)$
after increasing the fixed factor if needed.
Thus the change from $G_0$ and its derivative in
any such input direction have size at most
$delta e^(C' k)$ on a fixed polydisk, by page ten.
This also bounds the change of any fixed number of
spatial derivatives on a smaller polydisk. Here
the constant $C'$ is allowed a fixed number of
increases. In particular the total change in the
free charges in sum norm has the same bound.

On $abs(t)<=sqrt(r)/2$ both $h(u)$ and $u h'(u)$
are bounded by a fixed constant, as are their input
directional derivatives, by their weighted norms.
On a smaller fixed disk the system (12) has bounded
solutions holomorphic in $t$ uniformly in this ball.
Indeed substitute its second line into the first.
On a sufficiently large fixed ball in $Z_0$ this
is a contraction into itself with constant at most
$1/2$ for sufficiently small disk and $delta$,
by the powers $t^5$ and $t^10$ and the indicated
bounds for $G$.

#pagebreak()
= Completing the prescription

The contractions and their first derivatives in
$Z_0$ and the input directions differ from their
values at zero scale by at most $delta e^(C' k)$.
This follows from the bounds just given, using
the second order integral remainder defining $B$.
The fixed points have the same difference bound
by contraction. Their derivatives do too, by
differentiating the fixed point equation and using
the inverse bound two and the uniform bounds on
second derivatives in $Z_0$, including mixed ones.
It follows that $W$ and its input derivatives obey
the same difference bounds. Cauchy's estimate on
the fixed disk through order $2k+3$ now costs only
another factor $e^(O(k))$. This proves (16).

Choose $epsilon$ sufficiently small, then $r$
sufficiently small. The target $(f,b)$ has norm
at most $2r/(1-r)$. By page fourteen and (16),
after choosing $C_*$ large and putting
$delta=e^(-C_* k)$ the map
$
        h mapsto e+L^(-1) ((f,b)-E_delta (h))
$
has Lipschitz constant at most $1/2$ and moves
$e$ by at most $epsilon/2$. Thus it has a fixed
point in the closed ball, proving (4). This point
depends continuously on the two lists, by the same
contraction bound. All estimates are uniform in $n$
for sufficiently large $n$.

Finally the change of free charges from the base
in sum norm is below $n^(-3)/2$ by increasing $C_*$
if needed. The fixed charges are nonzero constants,
so after a fixed common rescaling the bounds of
page one hold. The equations (3) and the function
$G$ are invariant under this rescaling.
This completes (1), as well as (4).

#pagebreak()
= Consequences for the disk

First consider the dominant coefficient test
(13) and (14) of the #pj. In (4) the constant
exterior coefficient is $delta e$ of norm
comparable to $delta$. Every coefficient of order
$h>=1$ is bounded by $C^(h+1)$ by page eleven.
Thus for $U=n^b$, $b>=2$, at every $x>=100U$
the constant coefficient dominates each higher one
after weighting by $e^(-h x)$ by more than
$e^(4U)$, for all sufficiently large $n$. Its
two tested values vanish exactly since
$l(e)=[e,e]=0$. This gives an example of the
null-line exception even at a contact of finite
order with a nonzero bend.

Second, fix $n$ in the allowed range with $k>=2$.
Take $b_m=0$ and just
$
                         f_k=1, quad f_1=-lambda
$
nonzero with $lambda>0$ tending to zero. By (4)
$
    R(t)=-delta t^7
            (t^(2k-2)-lambda+O(t^(2k-1))) .
$
The constant in the error can depend on $n$ but is
uniform in small $lambda$, by holomorphy on a common
disk with bounded coefficients and charges. With
$t=lambda^(1/(2k-2)) s$, the parenthesis divided by
$lambda$ tends to $s^(2k-2)-1$ on compact subsets.
Rouché gives $2k-2$ simple nonzero roots tending to
zero. Each gives a simple equilibrium of (2) by
the implicit graph and nonzero exterior evaluations.
The quartic has $Z!=0$ and $X!=0$ nearby.

These are distinct lifted equilibria. They also give
distinct projected positions. If two project to the
same quartic they have equal $t^2$, hence opposite
$t$. Then all four internal radicals are reversed by
their limiting ratios one, while the exterior signs
agree. Subtracting and adding the rows forces the
exterior force to vanish. This is impossible near
the center by $G(0)=delta e!=0$ and continuity in
$lambda$. The changes in charges tend to zero.
