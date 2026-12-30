#set document(title: "Dense families of reversed Coulomb triples")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let pt = link("maxwell-parabolic-triples.typ")[triples of levels]
#let rt = link("maxwell-reversed-triples.typ")[projective test]
#let sr = link("maxwell-sparse-reversals.typ")[sparse reversals]
#let cl = link("maxwell-folded-clusters.typ")[clusters of contacts]
#let pr = link("maxwell-pivot-precision.typ")[largest minors at exponential precision]
#let am = link("maxwell-folded-amplitudes.typ")[outer estimates]
#let lg = math.op("log")

= Dense families of reversed triples

Place $n=6m$ real charges at $(T,T^2,0)$
on reflected levels $u=T^2$, with both
signs of $T$ present. Here are two examples
of the bound in this paper. Use *inverse*
levels and centers
$
  1/u=C_g+rho (1-v), quad C_g=c+g/m, quad
       v in {0,v_g,1}, quad g=1,...,m ,
$
where $2<=c<=5/2$ and $rho=n^(-B)$.
Write
$
      q_(l,plus.minus)=d_l plus.minus b_l
$
for the two charges at any level $l$,
and use either example below.

+ Take $m$ even with $v_g=1/3$ in the first
  half of the groups and $v_g=2/3$ in the
  second half. Allow arbitrary charges.
+ Take $v_g=1/2$ in all groups. On just
  the middle level of each group take
  $abs(b_l)=u_l^(5/2)$, with arbitrary sign.
  Allow all other odd parts and *all* even
  parts to be arbitrary.

Impose the size and quartet conditions on
page two. The number of isolated real
off-site Coulomb equilibria is
$
                       exp(O(frac(n log log n,log n))) .
$
This includes examples in which every group
matches every group of the other half, or
even all other groups, in the exact sense
of the #rt. The first example can have opposite
odd signs at every reversed corner between
the halves.

#pagebreak()
= Hypotheses for the examples

Fix $A>=3$. Require
$
                   n^(-A)<=abs(q_T)<=1
$
for every label. Use $B$ sufficiently large
after $A$. For fixed $L>=B$ suppose every
four distinct parameters have sum of modulus
greater than $n^(-L)$ unless they form two
complete levels. This last condition can
be met with the arithmetic centers on page
one, as shown below.

*Theorem 1.* For either example the stated
bound holds for sufficiently large $n$, with
constants depending only on $A,B,L$. Here
we count isolated real solutions of
$
          sum_T q_T frac(x-p_T,norm(x-p_T)^3)=0,
                           quad p_T=(T,T^2,0) .
$
Unless all the even parts vanish we count
all real solutions, including local complex
multiplicities on the positive lifts off the
plane of the sites.

The proof uses linear forms on quadratics.
One form can serve linearly many pairs of
groups. Its order at a contact is at least
one if it vanishes at the contact point,
and at least $5/2$ with a further condition
on the direction. It is important to realize
this second gain for all the contacts on
one line *simultaneously*, even while
averaging over inputs. For this purpose
we use #pr.

We first give a general statement with
quantitative tests. It also allows approximate
incidences, with a much smaller tolerance
than the inverse polynomial used for the
initial graph. The argument is on paper.

#pagebreak()
= The graph

Use the array on page two of #sr with fixed
$A>=1$, $A_1,D_0>=A$. Here are the assumptions
in detail. There are $n$ actual labels
$T=plus.minus sqrt(u_l)$, at least one per
level and at most one of each sign. Use the
charge bounds on page two and
$n^(-A)<=u_l<=1$. Fill absent charges by zero.

Group some levels in disjoint triples
$
 u_(g i)=c_g+rho e_g v_(g i), quad
              (v_(g 0),v_(g 1),v_(g 2))=(0,t_g,1), \
 n^(-L)<=rho<=n^(-B_0), quad t_g,1-t_g,e_g,1/e_g>=n^(-A).
$
Require level gaps at least $n^(-A)$ except
within a triple. Write $E$ for the complete
levels outside the triples. A level is
complete when both signs are present.

Test a group if all its levels are complete
and $abs(d_l)<n^(-D_0)$ throughout. There
$
    beta_l=abs(sqrt(u_l)b_l)^(2/3), quad
                   alpha_(g i)=beta_(g i)/e_g .
$
All these weights and their reciprocals have
polynomial bounds since $abs(b_l)>=n^(-A)$.

For two tested groups $g<h$ use an edge when
$
  max(abs(1-t_g-t_h),
        max_(0<=i<=2) abs(frac(alpha_(h,2-i),alpha_(g i))-1))
                                  < n^(-A_1) .                 quad (1)
$
Its three reverse corners are the pairs of
levels $l=(g,i)$, $r=(h,2-i)$.
There are no other edges.

#pagebreak()
= A list of forms

Fix an integer $J>=1$ and a slack
$0<epsilon<=1$. Take a list $cal(L)$ of
at most $J n$ linear forms on the coefficient
space of quadratics, with coefficients of
modulus at most one. Repetitions are allowed.
At a reverse corner of an edge put
$
    R_(l r)(v)=(v-u_l)(v-u_r), \
    H_(l r)(v)=1+frac(beta_r/beta_l-1,u_r-u_l)(v-u_l) .
$
Here and below a form on a linear polynomial
uses quadratic coefficient zero.

Assign up to $J$ distinct list entries to
the corner. An entry $F$ must satisfy
$
                   abs(F(R_(l r)))<=exp(-n^2) .
$
Credit it with one, or with $5/2$ if also
$
                   abs(F(H_(l r)))<=exp(-n^2) .
$
A list entry may be assigned to arbitrarily
many different corners. Write $g_(l r)$ for
the sum of the credits, zero at any pair
with no assignment. With
$
                     a=frac(4 abs(cal(L)),n)
$
require for each edge
$
                        sum_"reverse" g_(l r)>=3a+epsilon .   quad (2)
$
There is no condition on credits at other
pairs of grouped levels. The factor four
is due to four small evaluations at a
contact.

A single factor with exact directional
incidence is often obtained by observing that
it is proportional to
$
                     R(u_r)-frac(beta_r,beta_l) R(u_l)
$
as a function of the quadratic $R$.

#pagebreak()
= The general estimate

Take an integer $frac(n,log n)<=N<=n delta$.
Require $abs(E)<=N$ and the logarithmic bounds
$
  max_l sum_(r!=l) lg^+ frac(1,abs(u_l-u_r))<=N log n, \
              sum_(F in cal(L)) lg^+ frac(S,abs(F(R)))<=N log n .  quad (3)
$
Here $lg^+$ is positive part. The second line
is required at the physical positions to
be counted with
$
  D=X^2+Y^2+Z^2, quad R(v)=v^2+(1-2Y)v+D, \
                  S=max(1,abs(X),abs(Y),abs(D)) .
$
One may require it at all physical positions.

For every quartet of actual labels $I$ with
$abs(sum_(T in I) T)<=n^(-L)$ require two
complete levels or
$
      min_(sigma in {plus.minus 1}^I)
          abs(sum_(T in I) sigma_T sqrt(1-T^2))>=delta .
$
Use $delta=1$ if only the first alternative
occurs. Otherwise require $C h_* log n<=delta<=1$,
where $h_*$ is the largest gap of $arccos T$
including the endpoints $0,pi$.

*Theorem 2.* Under these assumptions and
$abs(E)<=c_* n$, the count of Theorem 1 is
at most
$
            exp(O(frac(N,delta) log frac(e n delta,N))) .      quad (4)
$
This is subexponential when $N=o(n delta)$.
Take $B_0$ sufficiently large after $A,A_1,J,epsilon$,
then $L>=B_0$ fixed and $C$ sufficiently large
after all fixed data. Take $c_*>0$ sufficiently
small after $J,epsilon$ as given below.
The bound and the threshold on $n$ use only
the fixed data, including $D_0,L$.

#pagebreak()
= Inverse levels

To deduce Theorem 1 write $x_l=1/u_l$.
The increasing order of levels in a group
is the indicated order of $v$ on page one.
In the notation of page three,
$
 c_g=frac(1,C_g+rho), quad e_g=frac(1,C_g (C_g+rho)), \
                    t_g=frac(v_g C_g,C_g+rho (1-v_g)) .
$
The gaps between groups are at least a
constant times the difference of their
indices divided by $m$. Thus the margins
hold for large $n$. The first bound of
(3) has left side $O(n)$ by
$
                 sum_(j=1)^m log(m/j)<=m
$
and the two gaps in the group cost just
$O(log n)$.

At each sum
$
                 s=C_g+C_h+rho
$
used below take the form
$
       F_s (R)=(B'+s D)/10, quad R(v)=zeta v^2+B'v+D .
$
Indeed $4<=s<=8$ for large $n$. At physical
positions
$
        10 F_s (R)=1-2Y+s D >= 1/2+2D
$
since $2Y<=1/2+2D$. This gives the second
line of (3) with left side $O(n)$ even at
arbitrarily distant positions.

For every pair $l,r$ with $x_l+x_r=s$ we have
$
  10 F_s (R)=frac(x_r^2 R(u_r)-x_l^2 R(u_l),x_r-x_l) .         quad (5)
$
Thus this one form has credit one at all
these reverse corners and credit $5/2$ when
$
                   beta_l/u_l^2=beta_r/u_r^2 .
$

#pagebreak()
= Two dense examples

Use $J=1$, $epsilon=1/4$, $D_0=A_1=A$ in
Theorem 2. In the first example all edges
are between halves because $t_g=v_g+O(rho)$.
There are at most $m-1$ distinct sums $s$
between halves since $g+h$ takes at most that
many values. Take one form per such sum.
All three reversed pairs have $x_l+x_r=s$.
Thus $a<=2/3$ and the three credits, each
at least one, suffice in (2).

In the second example all pairs of groups
are permitted and the number of sums is
at most $2m-3$. Again all three reversed
pairs have the indicated sum. Now $a<=4/3$.
The middle two levels have
$beta_l=u_l^2$, so the total credit on any
edge is at least $1+5/2+1=9/2$. This proves
(2). In either case $E$ is empty and we may
take $N=ceil(frac(C' n,log n))$ with fixed large
$C'$, giving Theorem 1.

For exact matches in either example take
$abs(b_l)=u_l^(5/2)$ on *all* levels, with
$abs(d_l)<n^(-A)$ throughout. Every indicated
pair of groups passes (1) for large $B$,
since $u_(g i)^2/e_g=1+O(rho)$. The involution
of page three of #rt is $1/u mapsto s-1/u$,
by its three exchanged levels, with derivative
$-u_r^2/u_l^2$ in $u$. This gives exactly the
required normalized slopes by (5) and the
width ratios. Hence the discrepancy there
is zero. In the first example give all $b_l$
in one half one sign and those in the other
half the opposite sign. No edge can be marked
as in #sr, and summing its allocation inequality
over the regular graph is impossible.

#pagebreak()
= Attaining the quartet gap

For either example take $B$ a sufficiently
large integer. The shifts
$
                  w_l=x_l-c
$
are distinct rationals. After canceling
complete pairs in an unintended quartet we
have a signed sum of two or four quantities
$(c+w_l)^(-1/2)$ at distinct shifts.

Take all sign choices at those shifts and
multiply the sums after multiplication of
each by $product_l sqrt(c+w_l)$ over the
remaining shifts. The result is a polynomial
in $c$ of degree at most 32. Indeed the product
is unchanged by any sign change of one
square root, hence uses only squares. No
factor vanishes identically. For example
the first coefficients in the expansion at
positive infinity give the Vandermonde matrix
in the distinct shifts, with nonzero binomial
multipliers.

Choose $c$ in the grid
$
                2+frac(j,2 n^6), quad 1<=j<=n^6 .
$
There are at most $32 n^4$ forbidden choices
by these polynomials. At a remaining choice
write $c+w_l=p_l/q_l'$ in positive integers
of size at most $n^(B+12)$ by the defining
formulas. For any unintended quartet set
$H=product_l p_l$ over its remaining shifts.
The signed sum times $H$ is an integer linear
combination of $sqrt(p_l q_l')$ since
$
            (c+w_l)^(-1/2)=sqrt(p_l q_l')/p_l .
$
The product of all these scaled sums over
the signs is a nonzero integer, and each
factor is at most $4H$ in modulus. Thus
the original sum has modulus at least
$4^(-15)H^(-16)$. In particular
$L=100(B+20)$ suffices.

#pagebreak()
= The interpolation orders

For Theorem 2 take
$
   t_0=ceil(4/epsilon), quad J_0=5J t_0, quad
   k=10^6 (1+J_0), quad s=5 k .
$
For any pair of distinct grouped levels set
$
         c_(l r)=floor(t_0 (g_(l r)-a)), quad
                      k_(l r)=k+1-10c_(l r) .
$
Then $abs(c_(l r))<=J_0$ and by (2)
$
                     sum_"reverse" c_(l r)>=1
$
on every edge. We use the rational function
$cal(B)$ of #sr with these orders. We spell
out why the interpolation there applies even
though no sparse allocation has been assumed.

Use the true $beta_l$ on grouped levels that
are complete with $abs(d_l)<n^(-D_0)$. At other
grouped levels choose the normalized weights
$alpha$ freely in $[1,2]$, separated from
all the prescribed ones and each other by
$n^(-3)$, and put $beta_l=e_g alpha_l$.
This is possible by the total length of
forbidden intervals. Write $P_0$ for polynomial
bounds in $n$ using $A,A_1,J,epsilon$, and
$P$ for such bounds also using $L,D_0$.

Use the maps of pages six through eight
of #sr with $J_0$ in the norm and degree
estimates. They prescribe arbitrary jets
through weight $20 k_(l r)$, weights two
and five, in degrees $3s-1$ in the plane
and $(3s-1,3s-1)$ on the product. The proof
uses the integer data only through the size
bound and the sum over the three reverse
corners in the exceptional case. The latter
condition holds on every edge here. Off the
graph, the reverse discrepancy is at least
$1/P_0$ by (1) or a free choice. This gives
the same $P_0$ right inverses there too.

#pagebreak()
= On solution lifts

By page sixteen of #pt, the site plane and
the case of complete opposite pairs are
already covered with the given conventions.
Hence take
$
   sigma=max_l abs(d_l)>0, quad q'_T=q_T (1+z_l)+sigma y_T
$
at actual sites, with independent complex
disk variables about zero. Use radii
$exp(-n^2)$, much smaller than needed for the
local charts. There is no lower bound on
$sigma$. As in #pt use the system
$
  Q(T)=R(T^2)-2X T, quad r_T^2=Q(T)!=0, \
            sum_T frac(q'_T,r_T^3)(1,T,T^2)=0                 quad (6)
$
with $X,Y,D$ now independent complex variables,
$R,S$ as on page five. Put
$
       d=min_T abs(Q(T))/S, quad u=abs(X)/S .
$
Use the thresholds of page seventeen of #pt,
$
   tau=n^(-F), quad r_*=n^(-F_*), quad tau_-=n^(-F'), \
        tau_c=n^(-F_c N), quad eta=n^(-G N) .
$
Take these fixed powers sufficiently large
in order as detailed below. Select lifts with
$
     u<=2eta, quad d>=tau_c/2, quad
             abs(r_(l,+)/r_(l,-)-1)<1/2
$
where agreement is imposed at every complete
level. This selection of signs has no boundary
on that range, since the ratios of squares
are within $O(eta/tau_c)$ of one.

By pages seventeen through nineteen of #pt,
at $d<=2tau$ on selected lifts there is a
unique quartet of two complete levels, say
$l,r$. There $S<=P$, $R=R_(l r)+O(P d)$ in
coefficients, and all four active moduli of
$Q$ are between $S d$ and $P S d$. No physical
solution has such small $d$.

#pagebreak()
= Contact orders

First consider a small quartet with both
levels grouped. Fix $K>D_0$ sufficiently large
for the scalar estimate of #pt. If either
$abs(d_l)$ or $abs(d_r)$ exceeds $n^(-K)$,
no selected lifts with that quartet occur
near $d=tau$, as there. In fact the even
row isolating that level, multiplied by its
radical cubed, gives twice the deformed even
part up to $O(P(eta/tau+tau^(3/2)))$.

Otherwise the limiting cube root of the odd
row on page nineteen of #pt is locally fixed.
For its real choice one has
$
         abs(R(u_r)-frac(beta_r,beta_l)R(u_l))<=P d^(5/2).     quad (7)
$
The estimate there uses the varying ratio
of weights, obtained by multiplying the
initial one by the $2/3$ power of the
relative change in $b_r/b_l$. Here it also
holds with the original ratio. Indeed its
change is at most $P exp(-n^2)$, absorbed
since $N<=n$ and $d>=tau_c/2$.

Thus in the real case an assigned form $F_0$
of credit $h$ satisfies
$
                          abs(F_0 (R))<=P S d^h .              quad (8)
$
For credit one use the proximity to $R_(l r)$
on page ten and the first incidence bound.
For credit $5/2$ use
$
      R=R_(l r)+ R(u_l) H_(l r)+O(P d^(5/2)) .
$
Indeed the residual has degree at most one,
is zero at $u_l$, and has value bounded by
(7) at $u_r$. Divide by the gap to get the
coefficient estimate. Either incidence
tolerance on page four is absorbed by
$d^(5/2)$ for large $n$.

#pagebreak()
= The local and global factors

With the original weights form $cal(B)$
as on pages nine and ten of #sr. There is
no need to move them because of (7).
The simultaneous inversion uses the exact
second coordinate for
$
                   R(u_r)=frac(beta_r,beta_l)R(u_l)
$
at each contact. After normalization its
change from the limiting linear coordinate
between groups is $O(P_0 rho)$ in the fixed
jets. Terms from other groups have at least
one inactive root variable, likewise costing
$O(P_0 rho)$ in the cleared jets. Thus the
argument there using page nine here works
for $B_0$ sufficiently large independently
of $L,D_0$.

The estimates are
$
     abs(cal(B)) &>= 1/2 quad "at physical positions", \
     abs(cal(B)) &<= P d^(-2s) quad "on selected lifts", \
     abs(cal(B)) &<= P d^(10+1/2-100 c_(l r))
                                  quad "in (7)".              quad (9)
$
For the last bound the local coordinates
are $O(P d)$ and $O(P d^(5/2))$ by page ten
and (7). The jets of weight through
$20 k_(l r)$ vanish after clearing, costing
$d^(-2s)$ up to polynomial factors when the
denominator is restored. The local Taylor
bound is therefore the one on page ten
of #sr. The estimates apply with $F$ large
after all these fixed powers.

Use the geometric mean and product
$
     R_0=(product_T abs(Q(T)))^(1/n), quad
                        W=product_(F_0 in cal(L)) frac(abs(F_0 (R)),R_0) .
$
On the physical lifts to be counted,
$W>=n^(-O(N))$ by (3) and $R_0<=O(S)$,
using $n<=N log n$.

#pagebreak()
= Loss from the geometric mean

On selected lifts we have
$
    frac(R_0,S)>=exp(-O(frac(N log n,n))) min(1,d^(4/n)).       quad (10)
$
Indeed $R/S$ has coefficient norm bounded
above and below by absolute positive constants
since $u$ is small. Factor it into two linear
forms of coefficient norm one and a scalar
bounded above and below in modulus, by
compactness. A form with small linear
coefficient stays away from zero. For a form
with appreciable linear coefficient, select
the level closest to its zero. All other
moduli on the list are bounded below by a
constant times the distances to the selected
level by the triangle inequality.

By (3) the total negative logarithm off at
most two levels is then $O(n+N log n)$,
also counting both actual labels when present.
The moduli of $R(u_l)$ and $Q(T)$ are comparable
by selection. Use $d$ on the at most four
remaining labels to obtain (10), as on
page sixteen of #cl.

At every selected lift the numerators in
$W$ are bounded by $O(S)$. At (7) use (8)
also, once for each assigned list entry at
that contact, at most $J$ entries. This gives
$
            W &<= n^(O(N)) d^(-a) quad "in general", \
            W &<= n^(O(N)) d^(g_(l r)-a) quad "in (7)" .
$
Here $d$ itself has an absolute upper bound.
The constants in the exponents of $n$ are
independent of $F_c,G$. Using $g_(l r)$ is
legitimate even though the same entries
can also give credit elsewhere. Only one
quartet is small at any given lift.

#pagebreak()
= Combining the estimates

Put
$
        Z_0=abs(cal(B)) W^(100 t_0), quad
                   B_1=2s+400 J t_0 .
$
By pages twelve and thirteen
$
  Z_0 &>=n^(-O(N)) quad "at the specified physical lifts", \
  Z_0 &<=n^(O(N)) d^(-B_1) quad "on selected lifts", \
  Z_0 &<=n^(O(N)) d^(10+1/2) quad "in (7)" .
$
Indeed $t_0 (g_(l r)-a)>=c_(l r)$ by construction.
Set
$
          b=10 B_1, quad c_*=1/(100 b), \
          B_2=n^(C_2 N) Z_0
                     product_(l in E) abs(Q(sqrt(u_l))/R_0)^b .
$
Take $C_2$ sufficiently large before $F_c,G$
for $B_2>=1$ at the specified physical lifts
in the selection by the fixed polynomial
distance bound and $abs(E)<=N$. The logarithm
of $B_2$ is subharmonic on holomorphic disks
of selected lifts. All denominators are
nonzero, and $log R_0$ is harmonic.

Use
$
                 Y_0=product_(T arrow.r T') abs((1+r_T/r_(T'))/2)
$
on the increasing cycle with its return edge.
By page thirty-two of #pt, $Y_0<=P d^(-2)$
on solutions and $Y_0>=1$ at positive lifts.
At a quartet meeting $E$ we have
$
                 B_2 Y_0<=n^(O(N)) d^(b-B_1-2-1/2),
$
and in (7) the exponent is instead
$10+1/2-2-1/2$. The loss $1/2$ suffices
since $4b abs(E)/n<=4/100$ by the choice of
$c_*$ and we can use (10).

#pagebreak()
= The inner test

Apply pages thirty-three and thirty-four of
#pt with $B_2$ as multiplier. In detail, on
selected lifts take
$
                      (log(B_2 Y_0)+1/4)_+
$
with zero value at zero product. At $d<=2tau$
use the following rules.

+ At a quartet meeting $E$ or a real ratio
  in (7) cut at $tau_c$, taking zero below.
  Take $F_c$ large for both estimates on
  page fourteen to give zero near $tau_c$.
+ At either large active even part cut at
  $tau$ using the absent collar on page
  eleven. This and the next rule apply only
  when neither level is in $E$.
+ In the remaining case of nonreal limiting
  ratio, use the graph (16) of #pt down to
  $tau_-$. Subtract
  $
                       C_3 N(log n) chi(abs(t)/r_*)
  $
  inside the positive part, then take zero
  below the cut. Here $chi$ is smooth and
  nonnegative, one up to one and zero above
  two, and $t$ is the agreeing square root
  at one active level in that chart.

The last rule uses $d/P<=abs(t)^2<=P d$.
Choose $F_*$ large after $F$, then $F'$ large,
for $chi$ to vanish near $2tau$ and equal
one near $tau_-$. Use $F_c$ large also after
$F'$, then $G$ sufficiently large for all
selection and local estimates. The upper
bound on all multipliers is
$
                        B_2<=n^(O(N))
$
above these cuts by $d>=tau_c/2$. Take $C_3$
large for zero test near $tau_-$. Extend
by zero outside selection in $u<=2eta$.
This gives a continuous inner weight.

#pagebreak()
= The outer test

Use the logarithmic outer tests of pages
twenty and twenty-one of #cl with $N$ in
place of its parameter $L$. They concern
the actual signed nodes. The estimates use
the quartic, gaps and quartet assumptions,
without any need for completeness of levels.
We recall the gluing conditions.

In the purely reflected case take
$
        (log(n^(M_1 N) (abs(X)/R_0)^4 Y_0))_+
$
down to $d=n^(-F_3 N)$, zero below. Take
$M_1$ large after $G$ and the upper bound
on page fifteen. This dominates the inner
test near $u=eta$ since $R_0<=O(S)$, and
is at least one at physical solutions with
$u>=eta$. Take $F_3$ sufficiently large after
$M_1$ so this cutoff lies below $tau_c/4$.
At the cutoff $u<=P d$ by quartet reflection
and $R_0/S>=d^(4/n)/P$ by the four small
evaluations. Hence the product inside the
logarithm is at most
$
                     n^(M_1 N) P d^(2-16/n),
$
giving zero in a collar.

With the angular alternative use this test
only for $u<=2eta_0$, $eta_0$ a sufficiently
small fixed inverse polynomial. Here all
sufficiently small quartets are reflected
by page seventeen of #pt. Near $u=eta_0$
the distance $d$ has a fixed polynomial
lower bound since at reflected quartets
$u<=P d$. Use also the logarithmic angular
test of #cl on the entire range of $u$,
above its fixed cutoff $d=n^(-F_1)$. Take
the maximum with the first test up to $eta_0$.

#pagebreak()
= Gluing and the sign bound

In this angular test use page twenty-two
of the #am, with the positive part of the
logarithm of its product, and
$
             ell=max(N,ceil(F_1)), quad
               p=ceil(frac(K_1 ell log n,delta)) .
$
The degree $p<=n^3$ for large $n$ since
$N<=n delta$. The comparison with the first
test near $eta_0$ uses the fixed lower bound
on $d$ there. The two upper bounds on the
product at its own cutoff are
$
 n^((M_2+C') ell+2F_1-K_1 ell/16),
 quad n^((M_2+C''+2K_1-F_1) ell+2F_1)
$
at angular and reflected quartets respectively.
Thus choose $M_2$ large after $M_1,eta_0$'s
power, then $K_1$, then $F_1$ sufficiently
large and finally the mesh constant on page
five. As in #cl the logarithm with positive
part preserves subharmonicity along solution
disks in both tests.

Take the maximum with the inner weight up
to $u=eta$. The resulting continuous weight
$V$ is at least $1/4$ at the specified physical
lifts and has the parameter independent
majorant
$
       C' n^3 bold(1)_(d>=n^(-C' N), Y_0>=n^(-C' N/delta)) .    quad (11)
$
Indeed this follows from page fifteen and
the product bounds on pages twenty and
twenty-one of #cl. The variation bound for
$log abs(Q)$ on the distance range in (11)
gives $Y_0<=n^(O(N))$.

By (7) on page twelve of #pr, the sum over
principal sign lists of the separate suprema
of (11) is at most (4). Use range and
threshold logarithms $O(N log n)$ and
$O((N/delta) log n)$ there, respectively.

#pagebreak()
= The nonreal charts

For the last inference put $b_0=N/delta$.
We used
$
           sum_(j<=C' b_0) binom(n,j)
                  <=exp(O(b_0 log(e n/b_0))) ,
$
by the binomial theorem or the full sign
count if $C' b_0>=n$. The prefactor in that
estimate is absorbed since $b_0>=n/(log n)$.

At the original input, no algebraic curve
of solutions meets the graph region of the
last rule on page fifteen. Indeed (17) on
page twenty-five of #pt gives, for its
remaining scalar $cal(R)$, the estimate
$
                  sup_(abs(t)<=r_* /2) abs(cal(R))>=exp(-P).
$
It applies unchanged. The proof on pages
twenty-six through thirty-one there uses the
near levels within triples and the reality
of the strengths for a nonreal ratio, with
no comparison of reversed shapes or weights.
Extra levels have the required exterior
gaps. The two solved rows determine the
graph uniquely, so a curve in this region
would force identical vanishing of the scalar.

Consequently on any solution curve at that
input $V$ is subharmonic. By boundedness it
extends across omissions on the compact
normalization and must be constant. As on
page thirty-six of #pt some ratio of quartic
evaluations varies, since five values recover
the monic polynomial projectively. A zero
or pole forces $d$ to approach zero and
$V$ to vanish by (11). Thus no specified
physical lift lies on a curve. This proves
complex isolation there.

On solution disks at varying inputs the
negative part of the Laplacian of $V$ is
bounded by
$
          C' N (log n) abs(dif t)^2 / r_*^2
$
on the nonreal bands $r_*<=abs(t)<=2r_*$
where $Y_0>=n^(-C' N)$, and zero elsewhere,
by the cutoff argument on page thirty-seven
of #pt.

#pagebreak()
= Uniform chart count

Only a number of charts bounded by (4)
can meet these bands across the input disks.
Here are details also for incomplete levels.
Fix the active quartet and cube root. Delete
the four active labels and their incident
edges from the cycle. At these distances
$d>=tau_-$ every partial product of cycle
factors is at most $P$ by modulus variation
over a fixed polynomial range.

On the remaining paths discard factors
below $1/n$, at most $O(N)$ of them since
$Y_0>=n^(-C' N)$. There are at most (4)
choices for the discarded edges. The
retained product is at least $n^(-O(N))$.
In it replace all the radicals by their
center values, square roots of
$
                        R_(l r)(T^2)
$
at the exterior nodes, with their indicated
signs. Each factor changes by at most
$n^(-3)$ by the gap bounds and the estimate
on page ten, taking $F$ sufficiently large.
The retained product at the center is still
at least $n^(-O(N))$.

Apply the argument of page twelve of #pr
at this one position, using all exterior
nodes. The quartic there has moduli and
reciprocals bounded by $P$ on these nodes.
Outside $O(sqrt(n) log n)$ edges, one sign
choice gives a factor $O(1/sqrt(n))$.
At most $O(N)$ such choices are possible on
the retained paths by the product threshold
and variation bound. The missing edges add
$O(1+N)$ initial signs for paths including
isolated vertices. Thus (4) bounds the
number of sign lists. Imposing agreement
can only lower this bound. Summing over
the quartet and ratio choices costs a
polynomial, absorbed in (4).

#pagebreak()
= Averaging the trace

Use good inputs as on page thirty-eight
of #pt, with a full list of simple solutions
on a nonempty Zariski open set since the
$y_T$ columns have rank three and $sigma>0$.
Take good centers arbitrarily near the
original input with the scalar lower bounds
on page eighteen preserved with increased
$P$. This uses only continuity and finitely
many charts.

On any input line from such a center with
the doubled unit disk in the input polydisk,
sum the weight over good solutions. The
integral of the negative Laplacian bound
against $log(2/abs(z))$ on the unit disk
in the line parameter $z$ is at most (4).
Indeed per chart it costs a polynomial as
on page thirty-eight there. At fixed $t$
Jensen bounds the sum of the logarithms over
zeros by
$
                 log frac(P,abs(cal(R)(t,0)))
$
using the uniform upper bound on the doubled
disk. Changing area from $z$ to $t$ and using
the scalar lower bound and Poisson inequality
on circles in the band gives the claim. The
factor $r_*^(-2)$ is canceled by area there.
No inverse of an input radius occurs.

Thus the submean argument on page thirty-nine
of #pt bounds the trace at the center by
(4) plus the circle mean. Average over
independent uniform area directions of radii
$exp(-n^2)/4$, using sufficiently close centers.
By rotation invariance, the circle term is
bounded by the expectation at those input
disks. Apply (2) of #pr with (11) and
$H=2n^2$. The inputs are $1+z_l,y_T$ in (6),
each column uses at most two radicals and
the weight bound was verified on page
seventeen. This gives (4) also for the mean.

Conservation of number and continuity pass
the estimate to the original lifts with
multiplicities. Allowing both heights and
including the cases on page ten proves
Theorem 2.

#pagebreak()
= Limits

The condition on directions in the second
example is used at just one of the three
reversed pairs. It may be replaced by any
choice giving the same total credit,
including approximate incidences within
the tolerance on page four. At larger errors
the incidence tests must be rechecked. In
particular a polynomially small error in
a direction need not be absorbed by the
estimate on page eleven.

There is a numerical limitation to using
the same factors directly on inverse
levels without grouping. Suppose one has
$m$ complete levels in an arithmetic
progression in $1/u$ and no other sites.
Take $beta_l/u_l^2$ constant and all pairs
to be treated. Then the distinct sums in
(5) number $2m-3$, and $n=2m$. Their loss
$a$ tends to four. Even credit $5/2$ at
each pair would be insufficient in the
direct product estimate on page thirteen.
The grouping removes all but three corners
per pair of triples from the required
credit tests.

The proof gives no general bound of type
(4) for arbitrary patterns of matches or
for arbitrary concentrations of the levels.
Neither the numerical limitation nor failure
of the graph test is a lower bound on the
physical count.
