#set document(title: "All pair amplitudes on cyclic grids of Coulomb levels")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let pt = link("maxwell-parabolic-triples.typ")[triples of levels]
#let dr = link("maxwell-dense-reversals.typ")[dense reversals]
#let pr = link("maxwell-pivot-precision.typ")[largest minors at exponential precision]
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let ii = math.upright("i")
#let lg = math.op("log")

= Cyclic grids of reflected levels

Here is a subexponential estimate on a
single grid, without groups of unusually
close levels. Put
$
 N=40k, quad h=pi/N, quad r=17k, quad
 m=2r+1, quad n=2m .
$
Use the $m$ levels indexed by $-r<=l<=r$,
$
 theta_l=l h, quad u_l=c+alpha tan theta_l, \
      0.49<=c<=0.51, quad alpha=10^(-3) .
$
Place the sites at $(T,T^2,0)$ with both
$T=plus.minus sqrt(u_l)$ on each level.
Write the strengths as
$
       q_(l,plus.minus)=d_l plus.minus b_l, quad
 A_l=sqrt(u_l)b_l=frac(a epsilon_l,cos^3 theta_l), quad
                   epsilon_l in {plus.minus 1} .
$
Use positive $a$ and the following signs,
also allowing simultaneous negation.
$
   epsilon_0=1, quad epsilon_(-l)=-epsilon_l quad (l>0), \
          epsilon_l=1 quad (theta_l>=pi/3).
$
Thus all the positive angles below $pi/3$
allow independent choices of odd sign.

With the size and quartet assumptions on
page two the number of isolated real
off-site Coulomb equilibria is at most
$
                   exp(O(frac(n log log n,log n))) .           quad (1)
$
The $d_l$ are arbitrary within the size
bounds, including zero or arbitrarily small
nonzero entries. The estimate allows all
of them to be nonzero simultaneously.

#pagebreak()
= Statement

Fix $A,L>=1$ and require
$
       n^(-A)<=a<=1, quad n^(-A)<=abs(q_T)<=1 .
$
At every quartet of distinct parameters
except two complete levels require
$
                     abs(sum_T T)>n^(-L) .                    quad (2)
$
We will see that $L=60$ is attainable by
choice of $c$ and that the sign condition
is consistent with physical equilibria on
the plane of reflection off the site plane.

*Theorem.* For sufficiently large $n$
depending only on $A,L$, (1) holds as
stated for the equilibrium equation
$
        sum_T q_T frac(x-p_T,norm(x-p_T)^3)=0, quad
                             p_T=(T,T^2,0) .
$
If some $d_l!=0$ this counts all real solutions,
including local complex multiplicities on
positive lifts off the plane of the sites.

We give a more general sign test and allow
small errors on page three. The argument
is on paper.

All pairs of levels may have simultaneous
cancellation of their even parts. For a
real limiting ratio of two radicals we
use a single linear form for all pairs of
the same index sum *modulo* $N$. The list
of forms is then short enough for the gain
of order $5/2$ in #dr. We must keep every
form under control at physical positions.
We do this using one equation there. For
the two nonreal limiting ratios a different
argument uses just the first neighbors of
the two active levels and a tail estimate.

#pagebreak()
= A sign test and an extension

For any signs $epsilon_l$ define
$
  f(t,z)=sum_l frac(epsilon_l,
         (1+t cos(2theta_l)+z sin(2theta_l))^(3/2)) .
$
We use the real box
$
           0.999<=t<=1, quad abs(z)<=0.01 .
$
All bases for the powers in the denominator
are bounded away from zero by
$cos(2theta_l)>=cos(17pi/20)>-0.9$.

*Sign test.* In place of the signs on page
one, it suffices to have
$
                    abs(f(t,z))>=exp(-n)                       quad (3)
$
in this box whenever
$
                  arg(t+ii z) in h ZZ .
$
There is no condition on the even parts
in this test.

*Small changes.* We also allow each actual
$u_l,A_l$ to differ from its prescribed
value on page one by at most $exp(-n^2)$.
Use the actual values to impose the charge
bounds and (2), and use the prescribed signs
and grid in (3). There is still no further
condition on the actual $d_l$. Throughout
the proof let $P$ denote polynomial bounds
in $n$ with powers depending only on $A,L$.
The actual levels are in $[0.48,0.52]$ and
the least level gap is at least an absolute
constant times $1/n$ for large $n$, by the
derivative of the tangent. The same order
of separation holds for the signed nodes.

In formulas on the exact grid we use the
notation of page one. We will identify
the estimates needed when the small changes
are present.

#pagebreak()
= Checking the signs

Use the signs of page one, before any
simultaneous negation. Throughout the box
$
            0.35<f(t,0)=(1+t)^(-3/2)<0.36 .
$
We claim for large $n$ that
$
              7 < -h partial_z f(t,z) < 70 .                 quad (4)
$
For each positive index the pair of terms
in the derivative with the minus sign gives
$
 frac(3,2) epsilon_l sin(2theta_l)
  sum_(s in {plus.minus 1})
    (1+t cos(2theta_l)+s z sin(2theta_l))^(-5/2) .
$
Its absolute value is between $0.7$ and
$1.5$ times the value in modulus at $(1,0)$,
since the relative change of the base is
at most $0.11$.

For the latter values the Riemann sums with
step $h$ converge on either side of $pi/3$
to integrals of
$
       3 sin(2theta) (1+cos(2theta))^(-5/2)
         = frac(dif,dif theta) (1+cos(2theta))^(-3/2) .
$
The integral from zero to $pi/3$ is less
than three, and that from $pi/3$ to $17pi/40$
is greater than twenty, using
$-0.9<cos(17pi/20)<-0.88$. The total is less
than 32. Thus even subtracting every
contribution in the first part gives (4)
for sufficiently large $n$.

By (4), $abs(f(t,z))<=0.01$ implies
$
              h/300<z<h/10, quad
          h/500<arg(t+ii z)<h/5 .
$
This proves (3).

#pagebreak()
= The quartet condition

Here we check (2) on the exact grid for
$L=60$. Cancel any complete pairs in an
unintended quartet. Its sum has the form
$
    g(c)=sum_(j=1)^s eta_j sqrt(c+w_j), quad
       w_j=alpha tan theta_(l_j), quad eta_j in {plus.minus 1}
$
for $s=2$ or four distinct shifts. At every
$c$ of page one at least one derivative of
$g$ of order zero through $s-1$ is at least
$c_0 n^(-6)$ in modulus for an absolute
$c_0>0$. Indeed the matrix of derivatives
of these functions has a factor $sqrt(c+w_j)$
in each column and nonzero absolute constants
in the rows. The remaining matrix is
Vandermonde in $1/(c+w_j)$, with determinant
bounded below in modulus by a constant
times $n^(-6)$ by the gaps and with entries
bounded. Apply the inverse to the derivatives.

Split the interval for $c$ into $O(n^7)$
pieces of length at most $n^(-7)$. On each
piece some such derivative has modulus at
least $c_0 n^(-6)/2$ throughout, by bounded
derivatives through order four. Thus
$abs(g(c))<=n^(-60)$ occupies length at most
$O(n^(-18))$ there. For order zero it is
empty. For order $p>=1$ take $p+1$ points
in the sublevel set with mutual gaps at
least a fixed multiple of its measure if
positive, possible by deleting short intervals.
The divided difference is at most a constant
times $n^(-60)$ divided by that measure to
power $p$, but equals $g^((p))/p!$ somewhere.

There are at most $n^4$ quartets. The union
of bad sets has length $O(n^(-7))$, proving
the claim.

#pagebreak()
= The projective factors

For the independent position coordinates
$X,Y,D$ put
$
   R(v)=v^2+(1-2Y)v+D, quad Q(T)=R(T^2)-2X T , \
                        S=max(1,abs(X),abs(Y),abs(D)).
$
Physical positions have $D=X^2+Y^2+Z^2$.
For the exact grid use
$
     R(u_l)cos^2 theta_l
        =U+B cos(2theta_l)+C sin(2theta_l), \
 U=frac(R(c)+alpha^2,2), quad
 B=frac(R(c)-alpha^2,2), quad C=frac(alpha R'(c),2) .
$
These are linear forms on quadratics, with
$alpha^2$ multiplied by the leading coefficient
for any nonmonic evaluation. Use the $N$
forms
$
               F_s=C cos(s h)-B sin(s h),
                        quad s=0,...,N-1.
$
When $i<j$, subtract the two evaluations to
get
$
 R(u_j)cos^2 theta_j -R(u_i)cos^2 theta_i
      =plus.minus 2 sin(theta_j-theta_i) F_s (R),             quad (5)
$
where $s=i+j mod N$. The sign is fixed by
the choice of representative. The sine is
at least a constant times $1/n$ since
$0<theta_j-theta_i<=17pi/20$. Also
$
    beta_l=abs(A_l)^(2/3)=frac(a^(2/3),cos^2 theta_l).
$
Thus $F_s$ is proportional to
$R(u_j)-(beta_j/beta_i) R(u_i)$. In particular
the whole class has the same form at the
exact input. We will pay for only $N$ forms
for the $binom(m,2)$ pairs.

#pagebreak()
= Control at real positions

At physical positions
$
 R(c)=c+(Y-c)^2+X^2+Z^2, quad abs(R'(c))<=5 R(c).
$
Indeed $abs(R'(c))<=2+(Y-c)^2$. Thus $U$ is
comparable to $S$ by absolute constants, and
$
               t=B/U in [0.999,1], quad abs(z)=abs(C/U)<=0.005 .
$
Consider any physical solution off the site
plane with $abs(X)/S<=exp(-4n)$. Then
$
                          abs(f(t,z))<=exp(-3n)               quad (6)
$
for large $n$. The three rows at such a
position are
$
               sum_T frac(q_T,Q(T)^(3/2))(1,T,T^2)=0
$
with positive roots, by using the nonzero
height. In the middle row replace each
$Q(T)$ by $R(u_l)$, with error $O(S exp(-4n))$
in each evaluation. All these moduli are
comparable to $S$. The new row at the exact
input is $2 a U^(-3/2) f(t,z)$, and the small
changes of page three cost at most
$P S^(-3/2) exp(-n^2)$. This proves (6)
since $1/a<=n^A$.

For $phi=arg(t+ii z)$, we conclude
$
                      min_(j in ZZ) abs(phi-j h)>=exp(-2n).
$
Otherwise hold $t$ fixed and use
$z'=t tan(j h)$ within $O(exp(-2n))$ of
$z$ and still inside the box of page three.
The derivative $partial_z f$ is $O(n)$ on the
box. This would contradict the sign test.
The reasoning works even if (4) does not
hold.

#pagebreak()
= The total logarithm

At the physical positions just considered
we now have
$
                 sum_(s=0)^(N-1) lg^+ frac(S,abs(F_s (R)))=O(n),   quad (7)
$
where $lg^+$ denotes positive part. Indeed
$
          abs(F_s (R))=U sqrt(t^2+z^2) abs(sin(phi-s h)).
$
The closest index modulo $pi$ costs $O(n)$
by page seven. The others have sine moduli,
in increasing order, at least constant times
$j/N$ for $j=1,...,N-1$ by the spacing. Use
$sum_(j=1)^N log(N/j)<=N$. Likewise the
level gaps give
$
                   max_i sum_(l!=i) lg^+ frac(1,abs(u_l-u_i))=O(n)
$
since they are at least a constant times
$abs(l-i)/n$ also under the small changes.

Each form $F_s$ can be arbitrarily small on
some quadratics, and the estimate for the
nearest form in (7) requires a hypothesis.
For example $F_0$ vanishes at $Y=c+1/2$ even
on the physical locus. At such a position
the odd row of the exact grid at $X=0$
indeed vanishes if one omits the center
and uses antisymmetric signs on the rest.
With the center in place that symmetry gives
the nonzero residual on page four.

The number $N$ is chosen so that
$
                  frac(4 N,n)<frac(40,17)<frac(5,2).
$
Thus the gain of order $5/2$ from a single
one of the factors at a contact can absorb
the denominator cost of all of them. We
will use (7) only at $abs(X)/S<=exp(-4n)$.

#pagebreak()
= Real examples on the reflection plane

To check that the signs on page one allow
actual solutions in this range, use the exact
grid. Take $a=10^(-4)$, $X=0$, $Z=1$ and
vary $Y$ from $c+1/2$ to $c+1/4$. Then
$z=C/U$ moves continuously from zero to a
positive value bounded below independently
of $n$, since $R'(c)=1+2c-2Y$ and $R(c)$
is bounded. Throughout, $t,z$ stay in the
box. By (4), $f(t,z)$ at the last point
is negative for large $n$, whereas it starts
positive. Use a zero on this path. This
sets the odd row on page seven to zero.

For any three distinct levels $i,j,l$ in
cyclic order give those levels the even parts
$
                d_i=lambda R(u_i)^(3/2) (u_j-u_l)
$
and its cyclic substitutions, with the other
even parts zero. Both remaining rows vanish
by cancellation. For sufficiently small
nonzero real $lambda$ all charge margins
hold for large $n$, since all $abs(b_l)$
are between $10^(-4)$ and $0.02$ by the
formula on page one. All three rows give
the physical equilibrium since the height
is nonzero.

In fact one can take all $d_l$ nonzero.
The two linear conditions on them define a
space contained in no coordinate hyperplane
by the three-level examples. A finite union
of proper subspaces cannot cover that space,
and we may scale a chosen vector arbitrarily
small. This supplies examples for any allowed
$c$ and, by page five, in particular for
arrays satisfying the quartet condition.

#pagebreak()
= The other two ratios

We now verify a bound at the nonreal
limiting ratios. It is independent of the
sign test and uses no even strengths. Use
the exact grid first, with $i<j$. Put
$
 I=theta_i, quad J=theta_j, quad Delta=J-I, quad d=j-i .
$
Choose either nonreal cube root of one
$omega$. In the notation for (20) on page
twenty-eight of #pt set
$
 c_*=omega frac(beta_j,beta_i)=omega frac(cos^2 I, cos^2 J), \
 s_l^2=(u_l-u_i)(u_l-u_j), quad
 lambda_l=frac(1,u_j-u_i) (
                 -frac(1,u_l-u_i)+frac(c_*,u_l-u_j)) ,
$
for all $l!=i,j$, taking every choice of
square roots separately. Here $c_*$ is the
square of a nonreal cube root of $-A_j/A_i$.
The two choices of $omega$ cover both
possibilities.

*Moment bound.* There is a fixed $P$ with
$
       max_(0<=p<=3) abs(sum_(l!=i,j)
                         frac(A_l,s_l^3) lambda_l^p)>=1/P .    quad (8)
$
It suffices to prove this on the exact grid.
At changed inputs use $beta_l=abs(A_l)^(2/3)$
at those inputs, and use the same defining
formulas for $c_*,s_l,lambda_l$ in terms of
the changed levels and strengths. Every term
of (8) changes by at most $P exp(-n^2)$, by
the inverse polynomial margins on the
levels, odd parts and gaps, matching the
choices of roots by continuity. Thus (8)
persists with increased $P$.

#pagebreak()
= Reduction to lattice sums

Write $v=l-i$. For $-r-i<=v<=r-i$ other
than $0,d$ put
$
 q_v=frac(h sin Delta,abs(sin(v h) sin((v-d)h))), \
 z_v=h(-cot(v h)+omega cot((v-d)h)) .
$
For these pages $q_v$ denotes a size factor
unrelated to a site strength. Then
$
 lambda_l=frac(cos^2 I,alpha (u_j-u_i))
       (frac(z_v,h)+tan I-omega tan J).
$
Indeed $alpha/(u_l-u_i)=cos^2 I (cot(v h)-tan I)$,
and similarly at $j$. Also
$
 frac(A_l,s_l^3)=frac(a,alpha^3)
        (frac(cos I cos J,h sin Delta))^(3/2) e_v q_v^(3/2)
$
where $e_v$ is an arbitrary sign times
$ii$ for $0<v<d$ and an arbitrary real sign
otherwise. This follows by writing the two
tangent differences in $s_l^2$ as sines
over cosines. All common factors and the
linear coefficient in the affine variable
change, with their inverses, cost at most
$P$. By expansion (8) therefore follows if
for all large $n$
$
         max_(p in {2,3}) abs(sum_v e_v q_v^(3/2) z_v^p)>=1/100.  quad (9)
$
We prove (9) by limits, establishing strict
absolute margins in every limiting problem.

Let $b=min(abs(v),abs(v-d))$. We always have
$q_v,abs(z_v)<=C/b$ for an absolute constant.
For $q_v$ use
$
       sin Delta<=abs(sin(v h))+abs(sin((v-d)h)),
$
and $abs(sin x)>=c_0 abs(x)$ in
$abs(x)<=17pi/20$ with $c_0>0$. The same
sine bound works for $z_v$.

#pagebreak()
= Limits of the two sums

Suppose (9) fails on a sequence $n$ tending
to infinity. Pass to a subsequence with
$omega$ fixed. At most four terms occur at
each distance $b$ on page eleven, and the
moduli in (9) are at most $C' b^(-7/2)$.
Thus tails at unbounded distances go to
zero uniformly. We may pass to subsequences
fixing all signs and availability of terms
at each bounded distance, labeling them by
offset from $i$ or $j$ with ties assigned
to $i$.

If $d$ stays bounded, take it fixed. For
each integer $v$ present the limits are
$
         q_v^0=frac(d,abs(v(v-d))), quad
                      z_v^0=-frac(1,v)+frac(omega,v-d).       quad (10)
$
All integers between $0,d$ are present,
and at least one of the two exterior neighbors
$-1,d+1$ is present for large $n$. The
available exterior ranges can have arbitrary
lengths in these estimates.

If $d$ tends to infinity, at bounded nonzero
offset $w$ from $i$ the limits are
$1/abs(w),-1/w$ and at offset $w$ from $j$
they are $1/abs(w),omega/w$. In fact
$frac(h,sin Delta)=O(1/d)$ in this case, and shifting
$Delta$ by a bounded multiple of $h$ changes
its sine by $O(h)$. Both interior neighbors
are present and either exterior neighbor
can be missing.

It suffices to treat the latter limiting
expressions and the sums (10). We first
compare the expressions for $d>=200$ in
(10) with those at infinite separation.

#pagebreak()
= Widely separated neighbors

For infinite separation denote the two real
signs of the exterior neighbors by $A,B$
in order, using zero for a missing term.
Write $ii C, ii D$ for the interior neighbor
weights $e_v$ at $1,d-1$. The part at distance
one for powers three and two, respectively,
is
$
            A+B-ii(C+D), quad
               A+ii C+omega^2 (B+ii D) .
$
If the first expression is nonzero it has
modulus at least one. Else the second has
modulus at least $abs(1-omega^2)=sqrt(3)$
since $abs(C)=1$.

In (10) with $d>=200$, at distance one the
errors of $q_v^0$ and $z_v^0$ from these
limiting nodes are at most $1/(d-1)$.
Consequently the error in the sum on these
neighbors for either power is at most
$
              4 ((200/199)^(9/2)-1)<0.1 .
$
Indeed apply the product difference bound
to a modulus factor raised to $3/2$ and the
$p$ complex factors with limiting modulus
one. For the first factor use
$(1+x)^(3/2)-1>=1-(1-x)^(3/2)$.

At distance $b>=2$ both $q_v^0,abs(z_v^0)$
are at most $b^(-1)(1-b/d)^(-1)$ for $b<=d/2$.
On exterior indices they are at most $2/b$
also for $b>d/2$. This gives a tail at most
$
 4 (20/19)^(9/2) sum_(b=2)^10 b^(-7/2)
              +4 dot 2^(9/2) integral_10^infinity x^(-7/2) dif x
                                        < 0.8 .
$
The same bound works at infinite separation.
Thus (9) cannot fail along such a subsequence.

#pagebreak()
= Bounded lattice gaps

For $1<=d<=199$ the following finite check
includes all the nearest sign possibilities.
Use (10). Write $B_d$ for the indices
$v=-1,...,d+1$ of distance $b=1$, counted
once each. This includes just one interior
index at $d=2$, none at $d=1$. Put
$
 Z_v=frac(1,v^2)+frac(1,(v-d)^2)+frac(1,v(v-d))
                 =abs(z_v^0)^2 .
$
Use $K=10^7$ and $R(x)=floor(K sqrt(x))/K$
for this calculation. For $p=2,3$ define
$
 U_p=frac(1,10000)+sum_(v=-200, b>=2)^(d+200)
         (R((q_v^0)^3 Z_v^p)+1/K).
$
This bounds the entire tail over $b>=2$
including possible omitted exterior terms.
Indeed for exterior distance $b>200$ use
$q_v^0<=1/b$, $abs(z_v^0)<=2/b$. The integral
bound
$
            2 dot 2^p frac(200^(-p-1/2),p+1/2)<1/10000
$
covers both omitted infinite tails.

In the nearest terms replace $omega$ by
$
                      omega' =(-1+ii R(3))/2 .
$
It suffices to use the positive imaginary
choice by conjugation and flipping the
imaginary signs. Define
$
 S_p=sum_(v in B_d) e_v R((q_v^0)^3)
                              (-1/v+omega'/(v-d))^p .
$
Use every allowed nearest sign, with either
exterior sign also allowed to be zero, but
exclude simultaneous exterior zeros.

#pagebreak()
= Exact comparisons

For all 6,328 cases one has
$
                abs(S_p)^2>(U_p+2/3)^2                        quad (11)
$
for at least one of $p=2,3$. Here is a full
algorithm to reproduce the check with rational
pairs for complex numbers. For $R(x)$ with
$x=a/b>=0$ use the integer square root of
$floor(K^2 a/b)$ divided by $K$.

#set text(size: 12.5pt)
#raw(block: true, "count = failures = 0
for d = 1,...,199
  for v = -200,...,d+200 except 0,d
    b[v] = min(abs(v),abs(v-d))
    form q[v], Z[v] by (10) and page 14
  for p in [2,3]
    U[p] = 1/10000
    for v with b[v] >= 2
      U[p] += R(q[v]^3 Z[v]^p) + 1/K
    for v with b[v] = 1
      W[v,p] = R(q[v]^3) (-1/v + omega'/(v-d))^p
  for A,B in {-1,0,1} with (A,B) != (0,0)
    for all signs at v with 0 < v < d and b[v] = 1
      count += 1
      for p in [2,3]
        S[p] = A W[-1,p] + B W[d+1,p]
        for each such interior v with sign e
          S[p] += (0,e) W[v,p]
      if (11) fails at both powers
        failures += 1
return count, failures                   # 6328, 0")
#set text(size: 13.55pt)

Rounding in $S_p$ costs below $0.001$
in modulus. Each of up to four terms uses
a real factor at most three with error
$1/K$ and up to three factors of modulus
at most two with errors at most $1/K$.
Thus (11) contradicts a limiting failure
of (9), completing (8).

#pagebreak()
= Contact charts

We apply pages ten through twenty of #dr
with no local interpolation factor. We
give the changes and in particular verify
the scalar estimates needed there.

The site plane and the all-opposite case
are covered as on page sixteen of #pt since
the gaps and quartet margins hold here.
In the other cases take
$
   sigma=max_l abs(d_l)>0, quad
             q'_T=q_T (1+z_l)+sigma y_T
$
on independent parameter disks of radius
$exp(-n^2)$ about zero, using $l$ at level
$T^2$. Use the lifts
$
   r_T^2=Q(T)!=0, quad sum_T frac(q'_T,r_T^3)(1,T,T^2)=0 .
$
Write $D_*=min_T abs(Q(T))/S$ and $u=abs(X)/S$.
Use the thresholds on page ten of #dr with
its parameter $N$ replaced by
$
                 N_*=ceil(frac(C_0 n,log n))
$
for a sufficiently large fixed constant
$C_0$. In particular $tau_c=n^(-F_c N_*)$,
$eta=n^(-G N_*)$. On $u<=2eta$, $D_*>=tau_c/2$
use lifts with radical agreement at every
level as there.

By pages seventeen through nineteen of #pt,
at a small quartet with $D_*<=2tau$ there
are two active levels $i<j$. Large active
even parts exclude the collar at $tau$. For
$abs(d_i),abs(d_j)<=n^(-K_0)$ with sufficiently
large fixed $K_0$, the odd equation gives
three separated limiting ratios, one real.
These chart estimates need polynomial gaps
and the lower bounds on the active odd
strengths. They do not use triples.

#pagebreak()
= The real ratio

At this ratio we have
$
             R(u_j)-frac(beta_j,beta_i) R(u_i)=O(P D_*^(5/2))
$
using the fixed weights of the actual array.
This is (7) on page eleven of #dr, with $D_*$
in place of the distance there. The change
in the ratio due to the varying parameters
is at most $P exp(-n^2)$, absorbed since
$D_*>=tau_c/2$. The same bound applies in
returning to the prescribed levels and
weights on page one in this formula, since
$S<=P$ at a small quartet. Hence by (5) for
$s=i+j mod N$,
$
                        abs(F_s (R))<=P D_*^(5/2).
$

Use the product
$
         W=product_(s=0)^(N-1) frac(abs(F_s (R)),R_0), quad
                 R_0=(product_T abs(Q(T)))^(1/n).
$
At physical lifts in the selection we have
$W>=exp(-O(n))$ by (7), since $2eta<=exp(-4n)$
for the indicated large powers. At all
selected lifts,
$
              R_0/S >= c_0 min(1,D_*^(4/n))
$
for an absolute $c_0>0$ by the logarithmic
spacing bound on page eight and the factor
argument on page thirteen of #dr.
All numerators are $O(S)$. Hence
$
    W &<=exp(O(n)) D_*^(-4N/n), \
    W &<=exp(O(n)) D_*^(5/2-4N/n) quad "at this real ratio" .
$
These bounds are independent of $F_c,G$ for
all sufficiently large $n$. In particular
$5/2-4N/n>5/34$.

#pagebreak()
= The nonreal scalar

For either nonreal limiting ratio use the
graph (16) of #pt, page twenty-five. The
two solved equations are the odd row and
the even row isolating level $j$, multiplied
by the cube of the local parameter. They
determine the displacement and ratio on a
fixed inverse polynomial disk about zero.
This uses the nonzero active odd strengths
and the exterior gaps. The remaining scaled
scalar $cal(R)$ includes division by $sigma$
and is bounded by $P$ even for arbitrarily
small $sigma$, as shown there using agreement.
At the original input it satisfies
$
                        sup abs(cal(R))>=exp(-P)              quad (12)
$
on any sufficiently small disk about zero
of fixed inverse polynomial radius.

To justify this last use of #pt, its pages
twenty-six through twenty-eight show that
a violation with a sufficiently large power
would imply
$
        max_(0<=p<=3) abs(sum_(l!=i,j) frac(A_l,s_l^3)
                                      lambda_l^p)<=P exp(-n) .
$
The nonreal ratio first makes both active
even parts negligible compared with $sigma$,
so setting them to zero retains the small
scalar with a polynomial loss and leaves
an exterior $abs(d_l)=sigma$. The stationary
identity (19) there and the low order
estimate on page fourteen of #pp then give
the displayed implication. They apply to
all choices of exterior radicals and need no
near neighbors. The reciprocal square of
the ratio in that calculation is $c_*$
of page ten. Its $lambda_l$ agrees by
partial fractions. Thus (8) gives (12)
without the subsequent triple argument.

No power here depends on $sigma$. This is
the step allowing the even parts to vary
over the stated full range.

#pagebreak()
= From the products to the count

Use
$
          B_2=n^(C_2 N_*) W^100
$
for the multiplier on page fourteen of #dr.
By page seventeen it is at least one at
physical lifts in the selection for large
$C_2$. At a real ratio contact the product
with the increasing cycle
$
             Y_0=product_(T arrow.r T') abs((1+r_T/r_(T'))/2)
$
is bounded by $n^(O(N_*)) D_*^(500/34-2)$
since $Y_0<=P D_*^(-2)$. The exponent is
positive, so we have the cutoff at $tau_c$.
There are no omitted levels. At large
active even parts use the absent collar on
page sixteen, and at nonreal ratios use the
smooth cutoff from #dr with (12).

Thus the inner test on page fifteen of
#dr applies. In particular above the cuts
$B_2<=n^(O(N_*))$ by page seventeen here,
and $log B_2$ is subharmonic along disks of
selected lifts. Apply the purely reflected
outer test and gluing on pages sixteen and
seventeen there, with $delta=1$. The resulting
weight is continuous and at least $1/4$ at
physical solutions. It is bounded above by
$
        C' n^3 bold(1)_(D_*>=exp(-C'n), Y_0>=exp(-C'n)) .
$
Its only possible negative Laplacian on
solution disks comes from the nonreal bands.

Pages eighteen through twenty of #dr now
apply. For clarity, (12) excludes a solution
curve meeting a nonreal chart used in the
cutoff at the original input. On every
solution curve the test is then subharmonic
and vanishes by compactification since a
ratio of quartic values varies and forces
$D_*$ to approach zero. The physical lifts
in question are therefore complex isolated.

#pagebreak()
= Precision and limitations

At most (1) charts can contribute negative
Laplacian over the parameter disks by the
exterior sign estimate of #dr. Each costs
a polynomial in the trace submean estimate
by (12) on the small disk, used at close
good centers. The mean over the smaller
disks of radius $exp(-n^2)/4$ costs at most
(1) by (2) and (7) of #pr with $H=2n^2$ and
both threshold logarithms $O(n)$. The
columns of page sixteen use at most two
radicals, and the individual additive columns
have rank three since $sigma>0$. The estimate
is independent of how small this common
scale is. Conservation of number and the
multiplicity and plane arguments of #dr
complete the proof.

The explicit check on page fifteen concerns
only integer gaps on the limiting lattice.
Uniformity for the finite grids uses the
tail bound of page eleven and passage to
subsequences. No effective value of the
threshold on $k$ is asserted.

The moment estimate for nonreal ratios
does not address a failure of the sign test.
That test controls the physical value of
the same product used to suppress real
ratio contacts. The ordinary arithmetic
progression has no reduction of its sums
modulo $N$ in (5). The present argument
does not supply the same estimate on that
progression or for general weights in place
of the prescribed odd magnitudes.
