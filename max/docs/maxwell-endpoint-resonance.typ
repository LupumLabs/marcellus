#set document(title: "Parabolic endpoint contacts and reflected charges")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let sa = link("maxwell-single-anchor.typ")[single-site estimate]
#let lg = link("maxwell-logarithmic-contacts.typ")[logarithmic correction]
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let pc = link("maxwell-plane-chart.typ")[in-plane estimate]
#let dh = link("maxwell-distance-hull.typ")[distance hull argument]
#let av = math.op("Avg")

= Contacts at a parabolic endpoint

Place $n>=5$ signed strengths $q_i$ at
$(t_i,t_i^2,0)$ in increasing parameter order,
$abs(t_i)<=1$. We count physical equilibria away
from the sites. The following examples allow exact
four-site circles through *every* site, including
both endpoints. Interior strengths need no tests at
quartets avoiding the endpoints.

*Example.* Take gaps comparable to $1/n$, with endpoint
parameters of opposite signs and absolute values
bounded below by a positive constant. Take all strength
magnitudes equal to one, with arbitrary signs in
the interior. Suppose the endpoint parameters are
opposites and the two endpoint charges have the
same sign. Then the number of equilibria is at most
$
                  exp(O(n^(3/4) (log n)^(9/4))) .             quad (1)
$
For instance take the whole grid $l/N$, $-N<=l<=N$.
Each endpoint lies on order $n^2$ four-site circles,
by choosing two distinct parameters in $[-.45,-.35]$
and taking the fourth to make the sum zero for
the right endpoint, and by symmetry at the other.

If neither endpoint has a partner within $n^(-A)$
of its negative, for fixed $A>=1$, the bound improves to
$
                   exp(O_A (sqrt(n) (log n)^(3/2)))            quad (2)
$
without a restriction on any sign. These are paper
arguments. The bounds allow arbitrary potential,
including zero, and count local complex multiplicities
off the plane. The #pc gives the in-plane count.

#pagebreak()
= The test through one endpoint

Let $j=n$, $d=t_j>0$, and assume
$
 H>=log(n+2), quad t_l-t_i>=e^(-H) quad (l>i),
                 quad e^(-H)<=abs(q_i)<=1 .
$
Use a block $L$ of $k>=1$ immediate predecessors
of $j$ with $t_i>=e^(-H)$ on $L$. Put
$
       B=sum_(i in L) log(d/t_i), quad A=max(1,H/B).
$
There are two versions.

+ In the ordinary version put $D_0=1$.
+ In the paired version require $t_1=-d$ and $q_1=q_j$.
  Put $M=100 sqrt(d/(d-t_(j-k)))$ and $D_0=M H$.

For any quartet $I$ containing $j$, write
$
   Q_I (T)=product_(l in I)(T-t_l), quad
       C_i=frac(Q'_I (d),Q'_I (t_i)), \
   Delta_I=Q'_I (d) sum_(i in I) t_i .
$
In particular $C_j=1$. In the paired version *omit*
all quartets containing label one from the test below.
In both versions no quartet avoiding $j$ is tested.

Take $U>=H$. When $abs(Delta_I)<=exp(-U)$ require
$
     abs(1+sum_(i in I,i!=j) C_i w_i^2)>=exp(-U)
       quad "for all" quad w_i^3=frac(q_i,q_j C_i).           quad (3)
$
The 27 choices concern only the given strengths and
parameters. They are the initial contact tests of the
#lg in these coordinates. Much smaller values can be
allowed by increasing $U$.

#pagebreak()
= Count and use of the test

*Theorem.* Under the preceding hypotheses all off-plane
equilibria $(X,Y,Z)$ with $X<=0$ are isolated on their
complex lifts with positive radicals. Their number
with multiplicities is at most
$
        (1+U) exp(C cal(L)), quad cal(L)= A k D_0 H .         quad (4)
$
The constant $C$ is absolute. Reflect the array for a
bound on $X>=0$ from the left endpoint. In the paired
version both bounds use the same pair of fixed charges.

We first check the examples. The test (3) holds with
$U=C H$ for unit magnitudes if every tested quartet
has $abs(d+t_i)>=e^(-H)$ for $i!=j$. This includes
the paired version, by omitting label one and using
the gap assumption. The proof is on page four. Thus
with $H=O(log n)$ and $k=ceil(sqrt(n H))$ for large $n$,
as on page twelve of the #sa, $B>=c k^2/n>=c H$.
For the paired version $M<=C sqrt(n/k)$. This gives
(1) and (2).

== Plan

We keep the derivative test from the #sa. At a
contact containing $j$ it can have a pole of order
comparable to the whole block size. We pay for this
pole by subtracting the center defect in Jensen's
formula as in the #lg. For the paired version a contact
containing both endpoints may have zero defect and
exact resonance simultaneously. There we keep both
endpoint strengths fixed, put $s=r_1/r_j$ for the
ratio of the radicals, and use the small value of
$1+s^3$. A polynomial of degree $O(M H)$ exploits
this factor while keeping the test effective at all
other contacts and at all physical targets.

#pagebreak()
= Unit magnitudes

Use $P$ for a bound $exp(C H)$, increasing the
constant as needed. Write the ordered quartet as
$a<b<c<d$ in parameter values, and the reciprocals
of $Q'_I$ there as $-a_0,b_0,-c_0,d_0$. Each magnitude
lies between $1/P$ and $P$, and
$a_0+c_0=b_0+d_0=W$ by interpolation. The product
formulas give
$
 b_0-a_0>=1/P, quad abs(a_0-d_0)>=abs(d+a-b-c)/P .
$
For the first inequality compare $(c-a)(d-a)$ with
$(c-b)(d-b)$. For the second use
$
   (d-b)(d-c)-(b-a)(c-a)=(d-a)(d+a-b-c).
$
If $abs(Delta_I)<=e^(-C H)$ with $C$ large, then
$abs(a+b+c+d)<=e^(-H)/2$, so the second difference
too has an inverse bound by $abs(d+a)>=e^(-H)$.

Set $f(x)=x^(1/3)+(W-x)^(1/3)$. By symmetry about
$W/2$ and $f''<=-1/P$ on $(0,W)$,
$
     abs(f(a_0)-f(b_0))>=frac(abs((a_0-b_0)(a_0-d_0)),P)
                      >=1/P .
$
Indeed integrate the derivative on one side of the
midpoint, using the difference of squared distances
to it.

For unit magnitudes (3) uses the signed real cube
roots of these four coefficients up to a common
factor of modulus between $1/P$ and $P$, multiplying
each by a cube root of unity. Group the real entries
by these phases. The modulus of the resulting sum
bounds all differences of the three group sums up
to an absolute factor. If any group is empty use
the real sum just bounded. Otherwise the two
singletons have opposite signs or the doubleton has
sign opposite to both. This proves (3).

#pagebreak()
= A polynomial for the two fixed strengths

In the paired version take $epsilon=e^(-10H)$. We need
a real polynomial $g$ of degree $m=O(D_0)$ divisible
by $1+s^3$, satisfying
$
    abs(g(s))<=1+epsilon quad (-M<=s<=M), \
              abs(g(s)-1)<=epsilon quad (0<=s<=1).          quad (5)
$
We can require the leading coefficient to have modulus
at least $e^(-C m H)$ and all coefficients to have
modulus at most $e^(C m H)$.
In the ordinary version take $g=1,m=0$.

To construct (5), for $p=ceil(C H)$ approximate
$
       h(s)=frac(1-(1+(1+s^3)^2)^(-p),1+s^3) .
$
The removable values are filled in. This is analytic
on a fixed strip $abs(op("Im") s)<=c$ and bounded
there by $exp(C' p)$. Indeed expand the numerator as
a geometric sum times $(1+s^3)^2/(1+(1+s^3)^2)$.
The denominator $1+(1+s^3)^2$ has no real zero
and grows as a sixth power at infinity.

Substitute $s=M(w+w^(-1))/2$ and truncate the
Laurent series to orders $-l,...,l$. Take
$l=ceil(C'' M H)$ sufficiently large. On the unit
circle the omitted tails are bounded by
$
        C M exp(C' p-c' l/M)
$
by the coefficient estimates on $abs(w)=exp(plus.minus c'/M)$.
This gives a polynomial in $s/M$ by reciprocal
symmetry. Add a Chebyshev term of degree $l+1$
in $s/M$ with coefficient $epsilon/(10(1+M^3))$,
then multiply by $1+s^3$. This gives the asserted
coefficient bounds by the Chebyshev recurrence and
the leading coefficient $2^l$. It gives (5) since
on $[0,1]$ the negative power in $h$ is at most
$2^(-p)$ and on the real line is between zero and one.

#pagebreak()
= The complex lifts

Let $p_i=(t_i,t_i^2)$ and allow complex strengths
$b_i$ with $1/(2n)<=abs(b_i/q_i)<=2n$, except that
$b_j=q_j$ stays fixed and so does $b_1=q_1$ in the
paired version. Write
$
   Q(T)=T^4+(1-2Y) T^2-2X T+V, quad Q_i=Q(t_i) .
$
Here $V$ is an independent coordinate representing
$X^2+Y^2+Z^2$. Use the equations
$
      r_i^2=Q_i!=0, quad sum_i frac(b_i,r_i^3)(1,p_i)=0 .    quad (6)
$
As in the #sa the off-plane change preserves local
multiplicities and costs at most two for the height.

Write $S=norm((1,X,Y,V))$, $u=min_i abs(Q_i)/S$.
For sufficiently small $u$ there is a unique quartet
$I$ with
$
  abs(Q_i)<=P u quad (i in I), quad
     abs(Q_l)>=1/P quad (l in.not I), \
       S<=P, quad Q=Q_I+O(P u), quad abs(Delta_I)<=P u        quad (7)
$
where the last bound is used if $j in I$.
Indeed the three smallest labels in modulus have
columns $(1,p_i)$ with inverse bound $P$. Solving
for their coefficients bounds the fourth modulus
by $P u S$. Interpolating the cubic $Q-Q_I$ at
these labels gives the coefficient estimate $P u S$.
This bounds $S$ by absorption, and the gaps and
the missing cubic term give the other assertions.
All constants here precede our cutoffs. The quartet
is locally constant in this region. Physical lifts
have $u>=1/P$ by (7) and separation.

#pagebreak()
= The main test

Take the cycle of all labels in increasing order,
with $1-2/n<=beta<=1-1/n$ to be chosen. Define
$
  Y_* &= product_(i arrow.r l) frac(1+beta r_i/r_l,2), \
  F &= sum_(i in L) log abs((d/t_i)^4 Q_i/Q_j), quad s=r_1/r_j, \
  T_0 &= (log abs(Y_*)+a(F-B/6)+b log abs(g(s)))_+ ,          quad (8)
$
where $a=C_1 A$, $b=4 a k$. Give the test value zero
at logarithmic zeros. At physical targets with $X<=0$
one has $F>=B/3$ by page ten of the #sa. In the paired
version $s in [0,1]$ there. Since $B>=e^(-H)$, the
polynomial loss $2b epsilon$ is at most $a B/100$.
The cycle gives $abs(Y_*)>=beta^(n/2)>=e^(-2)$ by
the arithmetic and geometric means. Thus $T_0>=2$
for $C_1$ sufficiently large.

The cycle has bounded crossings for thresholds of
$abs(Q_i)$ since the squared modulus is a polynomial
of degree eight on the real line. As on page six of
the #sa,
$
             log abs(Y_*)<=C(H+log^+ (1/u)).                 quad (9)
$
Also the sign mean of $abs(Y_*)^2$ is at most
$2^(-n) exp(C(H+log^+(1/u)))$. Indeed the independent
edge mean is now $(1+beta^2 abs(Q_i/Q_l))/4$.
Conditioning on the signs at one or two fixed labels
costs at most four more, absorbed in the constant.
Deleting a bounded number of edges gives the same
bounds, using only the moduli on the retained labels.
The sign mean here is over all free labels.

#pagebreak()
= Ordinary quartets away from the block

Set $tau=e^(-C_2 H)$, with $C_2$ sufficiently large.
Use (7) at $u<=2tau$. For $j in.not I$ we have
$
      F<=C k H,quad abs(s)<=P, quad log abs(g(s))<=C D_0 H .
$
Suppose also $I$ avoids $L$. By page eleven of the
#sa we have $F<=P u$, since the parameters of $I$
lie below all the predecessors used and have sum
$O(P u)$. In the paired version
$
             s^2=frac(Q_I (-d),Q_I (d))+O(P u) .
$
The main term here is nonnegative and its square
root is at most $M/2$. To see this put
$l_1<=l_2<=l_3<=l_4$ for the four values $1-t_i/d$
on $I$, all between $(d-t_(j-k))/d$ and two.
Their sum is $4+O(P u)$, so $l_3,l_4>=1/2$ and
$
      (2-l_4)(2-l_3)<= (l_1+l_2+O(P u))^2/4<=4 l_2^2 .
$
In the quotient $frac(product_i (2-l_i),product_i l_i)$ this
gives an upper bound $128/l_1$, as desired.

Thus $s$ lies within $P sqrt(u)$ of the real
interval in (5), for either choice of sign. The polynomial still has modulus
at most $1+2epsilon$ there. Indeed the Markov
derivative inequality on $[-M,M]$, iterated, bounds
the derivatives of order $r$ there by $2(m^2/M)^r$.
Use Taylor expansion and $m<=P$, increasing $C_2$.
This proves $T_0=0$ on $tau/2<=u<=2tau$ for these
quartets, by (8) and (9). Fix $C_2$ first and then
$C_1$ large, using $A B>=H$.

#pagebreak()
= The two deeper cutoffs

When $j in.not I$ and $I$ meets $L$, improve the
bound of page eight to
$
                 F<=log u+C k H
$
using one small label and the lower bound on $Q_j$.

In the paired version suppose both endpoints are
in $I$. Then (7) gives
$
             F<=k log(1/u)+C k H, quad abs(1+s^3)<=P u .
$
Indeed the other two parameters sum to $O(P u)$.
Thus $C_(i=1)$ in the quartet notation of page two
equals $-1+O(P u)$ by the derivative formula.
Dividing (6) by $q_j/r_j^3$ and inverting the other
three columns gives
$
          frac(q_1,r_1^3) frac(r_j^3,q_j)
                             =C_(i=1)+O(P u^(3/2)).
$
This uses polynomial lower bounds on the other
distance moduli outside the quartet. The endpoint
strengths stay equal. Hence $abs(1+s^3)<=P u$ and
by the construction on page five
$
                  log abs(g(s))<=log u+C D_0 H .
$
In particular this works through an exact resonance,
without an estimate on (3) at this quartet.

Take $tau_*=exp(-C_3 k D_0 H)$ with $C_3$ sufficiently
large. In both cases (9) and the bounds just given
give $T_0=0$ on $tau_* /2<=u<=2tau_*$. Here the
coefficient $a$ exceeds the constant in (9) and
$b=4a k$. Set the test to zero below the corresponding
cutoff, $tau$ on page eight and $tau_*$ on this page.
These changes preserve continuity and subharmonicity
on the branches by local constancy of the quartet.

#pagebreak()
= The remaining contacts

Call the remaining quartets containing $j$ the listed
ones if $abs(Delta_I)<=P_0 tau$, with $P_0$ from (7)
large enough to cover $u<=2tau$. These are exactly
the kind of quartet subject to (3) when the defect
is small enough. For each use the unique point
$(X,Y,V)=x_0$ with $Q_i=0$ at the other three labels.
Then $Q_j (x_0)=Delta_I$. Indeed
$
        sum_(i in I) C_i (1,p_i)=0, quad
           sum_(i in I) C_i Q_i=Delta_I                     quad (10)
$
by interpolation, including the identity
$sum_(i in I) frac(t_i^4,Q'_I (t_i))=sum_(i in I) t_i$.
The exterior moduli $abs(Q_l (x_0))$ for $l in.not I$
are between $1/P$ and $P$ by the gap assumption,
using $Q=Q_I+O(P abs(Delta_I))$ there. All constants
needed for these local estimates are fixed before
$C_2$.

At $x_0$ and on a ball of radius $1/P$ take an
analytic square root at each exterior label with its
prescribed sign. For this sign tuple use $t=r_j$,
$r_i=t w_i$ on the other three internal labels.
The three equations $Q_i=t^2 w_i^2$ there determine
the position affinely in these three squares. Impose
$
   sum_(i in I,i!=j) frac(b_i (1,p_i),w_i^3)
     +q_j (1,p_j)+t^3 sum_(l in.not I) frac(b_l (1,p_l),r_l^3)=0 .
$
At zero use any of the 27 choices
$(w_i^0)^3=b_i/(q_j C_i)$.

#pagebreak()
= A scalar equation and isolation

As on pages six and seven of the #lg, these choices
give separate holomorphic solutions on a closed disk
$abs(t)<=r_0$ of radius $1/P$, satisfying
$w_i=w_i^0+O(P abs(t)^3)$. Indeed all entries and
inverses at zero are bounded by $P$, and the
derivative in $w$ has columns
$frac(-3 b_i (1,p_i),(w_i^0)^4)$ with inverse bound $P$.
The second derivatives have bound $P$ on a ball
of radius $1/P$. The contraction proof after applying
the inverse derivative gives the claimed disks. At
any lift with $u<=2tau$, inversion of the three columns
as on page nine puts the ratios in one of the
uniqueness balls, since $abs(t)^2<=P u$. Increase
$C_2$ as necessary before the choices of $C_1,C_3$.
By (10) the single remaining equation is
$
   R(t)=Delta_I-t^2 (1+sum_(i in I,i!=j) C_i w_i (t)^2)=0 .
                                                                  quad (11)
$
All nonzero roots in the disks give lifts, and
simple lifts give simple roots.

At the initial data no such equation is identically
zero, by its constant term or by (3) at zero defect.
Thus no curve at those data can escape into a listed
contact with $u->0$. All targets are complex isolated.
Indeed on any curve of (6) through one, the test so
far is bounded above and subharmonic, zero near every
remaining contact at $u->0$. It extends across the
missing points on the compact normalization. A ratio
$Q_i/Q_j$ must vary on the curve since evaluations
at any five nodes recover the monic quartic up to
scale and thus exactly. A zero or pole of that ratio
forces $u->0$. Constancy of the extended test
contradicts its value at the target.

#pagebreak()
= Exterior signs

It suffices now to prove (4) for nearby generic data
with all defects nonzero. Perturb the parameters
inside the parabola, keeping their endpoints opposite
in the paired version. No quartet sum is forced to
vanish by that restriction. The assumptions persist
with $H,U$ increased by fixed factors, by continuity
of the finitely many tests. In particular a quartet
with perturbed defect at most $e^(-2U)$ already
satisfied the original trigger for sufficiently
small perturbations. Keep $L$ unchanged and vary
the free strengths arbitrarily little. The count
transfers by conservation of number. At $X=0$ we
only need the lower bound on the test to persist,
regardless of which side the perturbed roots take.
The physical lower bounds on page seven persist
with slack at nearby complex roots, uniformly in
$beta$, by compactness of its interval. All orders,
the polynomial $g$ and its error bound can be fixed
with slack in the margins and $M$ before perturbing.

On generic strengths (6) has finite simple fibers
of constant cardinality at most $2^n (3n)^3$, as on
page seven of the #sa. There are at least three
free labels, giving three independent columns. Use
a good open set invariant under the free sign changes.

Choose $beta$ as on page nine of the #lg. At every
listed center all exterior factors of $Y_*$, those
with both endpoints outside the quartet, should have
modulus at least $n^(-12)$ for both relative signs.
Require the same for the internal factors using
the limiting ratios $w_i^0$ at the initial perturbed
strengths, $w_j^0=1$. There are $O(n^5)$ tests, each
excluding length $O(n^(-12))$. This works for all
large $n$. Smaller sizes in the theorem follow from
isolation and the crude degree bound.

#pagebreak()
= Enabling and averaging

For each listed contact enable exactly the exterior
sign tuples with
$
         abs(Y_"ext" (x_0))>=exp(-C_4 cal(L)),
$
where $Y_"ext"$ uses just the exterior factors at the
center. There are at most $exp(C cal(L))$ enabled
disks in all, by the sign mean on page seven and
Markov's inequality. The number of contacts, the
27 choices and the loss from eight deleted edges
are absorbed here.

On a listed collar $tau/2<=u<=2tau$ the exterior
product changes by at most one in log modulus from
its center value. Indeed the position differs by
$O(P tau)$ by (7), and the bias and exterior modulus
bounds permit summing the errors. The omitted
factors each cost at most $P$ in modulus.
We have $F<=C k H$ there and $log abs(g(s))<=C D_0 H$
by the coefficient bound, since $abs(s)<=P$.
Thus for $C_4$ sufficiently large $T_0=0$ on the
collar for disabled signs. Set the test to zero on
these tuples at $u<tau$. The final test $T$ is
continuous and subharmonic on holomorphic branches.

Let $T_"out"$ be the sum of $T$ on all lifts except
those at a listed contact with $u<tau$, and let
$N_"in"$ count the enabled lifts excluded from this
sum. Uniformly on the annuli at good inputs,
$
          av_"signs" (T_"out"+N_"in")<=exp(C cal(L)).          quad (12)
$
Indeed away from the listed inner region, on the
support $u>=tau_* /2$, and
$T<=exp(C cal(L)) abs(Y_*)^2$ by pages seven to nine.
Use the crude degree bound and change free strength
and radical signs simultaneously. Each listed inner
lift has probability at most $2^(-n) exp(C cal(L))$
of being enabled, even with the prescribed signs
held fixed.

#pagebreak()
= The upper subtraction

On a listed enabled disk let $v_I$ count directed
edges entering the quartet from outside, and put
$
       h_I=v_I+2a abs(L minus I)+b m .
$
Here $abs(L minus I)$ is the number of predecessors
outside the quartet. We use $m=0$ in the ordinary
case. In the paired case label one is exterior at
all listed contacts. Thus $s=r_1/t$ has a simple
pole. On the inner lifts in this disk
$
            T<=h_I log frac(r_0,abs(t))+P .                  quad (13)
$
Indeed entering edges cost at most $P/abs(t)$
and the other edges cost at most $P$. Only exterior
predecessors have poles in $F$, of order two each.
Use the degree and coefficient bounds on $g$. All
prefactors and logarithmic errors are bounded by
$P$ after increasing its constant, since
$A,k,D_0<=exp(C H)$. The error here is independent
of $U$.

Let $J$ be the sum over enabled disks of
$h_I log(1/abs(Delta_I))$. It is independent of the
varying strengths, since each enabled exterior tuple
always has 27 disks. Jensen on (11) gives per disk
$
   sum_(R(t)=0, abs(t)<r_0) log frac(r_0,abs(t))
                          <=log frac(1,abs(Delta_I))+C H
$
by the constant term and the uniform upper bound.
Use increasing radii if needed. With $S_T$ the sum
over the full fiber, (13) gives
$
       S_T-J<=T_"out"+P N_"in"+exp(C cal(L)).
$
Consequently by (12) the sign mean of $(S_T-J)_+$
is at most $exp(C cal(L))$ throughout the good
inputs on the annuli.

#pagebreak()
= Recovering the correction

At the initial perturbed data each enabled disk
contributes at least
$
           h_I log frac(1,abs(Delta_I))-(1+U) P
$
on its inner lifts. To verify this, choose a large
fixed bound $P_1=exp(C_5 H)$. If
$log(1/abs(Delta_I))<P_1 (1+U)$ use nonnegativity,
enlarging the final $P$. Otherwise the coefficient
$H_0=1+sum_(i in I,i!=j) C_i (w_i^0)^2$ has modulus
at least $e^(-U)$ by (3), and
$
         R(t)=Delta_I-H_0 t^2+O(P abs(t)^5).
$
On the circle of radius $2 sqrt(abs(Delta_I/H_0))$
the quadratic term dominates the rest by the choice
of $P_1$. The two roots inside by Rouché give
distinct inner lifts. In fact $u<=abs(t)^2$ and
the quartet, exterior signs and initial ratios are
unambiguous.

At these two points the entering factors have
modulus at least $1/(P abs(t))$, leaving factors
at least $1/4$, and internal factors at least $1/P$
by the bias at the initial data. The exterior
product retains its lower bound up to a factor $e$.
Also
$
       F>=2 abs(L minus I) log(1/abs(t))-P .
$
When $m>0$, the bounds on the leading coefficient
and the remaining coefficients give
$
              log abs(g(s))>=m log(1/abs(t))-P .
$
Indeed $abs(s)>=1/(P abs(t))$ now exceeds
$exp(C m H)$ by any needed fixed constant in the
exponent. These choices are allowed since $m<=P$.
Summing (8) over the two lifts proves the claim.

#pagebreak()
= Removing signs

The subtraction is now recovered at cost
$(1+U) exp(C cal(L))$ by the disk count on page
thirteen. The selected physical lifts, or the
nearby simple lifts used to transfer their count,
are all in the outer region. Thus their count is
bounded by
$
               (S_T-J)_+ + (1+U) exp(C cal(L))
$
at the initial perturbed strengths, allowing the
constant factor for height.

The first term is bounded by $exp(C cal(L))$ by
the #ann. Indeed on good inputs it is continuous,
nonnegative and separately subharmonic, since the
simple roots give the full list by local continuation
and $J$ is constant. The upper comparison on page
fourteen bounds it even near bad inputs, for fixed
data. Use relative annuli of radii $1/n,n$ around
the initial perturbed strengths on each free label.
On lines through good inputs there are finitely
many exceptions. Remove the averages one coordinate
at a time as on page thirteen of the #lg. Each step
costs at most $1+4/(n+1)$ and the initial full sign
mean has the bound of page fourteen. This completes
(4).

== Scope

The same-sign hypothesis in the paired version is
used at page nine. If the fixed endpoint strengths
are opposite then $1-s^3$ is the small quantity at
a reflected contact. It also vanishes on physical
lifts with $X=0$, and can be arbitrarily small at
other physical points. The present cutoff gives no
uniform lower bound there. The #dh treats isolated
roots on the plane $X=0$ directly. Neither that
estimate nor this polynomial for the paired case
controls the whole intervening strip for opposite
endpoint charges.
