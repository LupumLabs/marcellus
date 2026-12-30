#set document(title: "Suppressing clusters of folded Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let pa = link("maxwell-pivot-area.typ")[the largest minor estimate]
#let am = link("maxwell-folded-amplitudes.typ")[growing support]
#let fr = link("maxwell-folded-residues.typ")[the two moments]
#let fc = link("maxwell-folded-curves.typ")[folded curves]
#let lg = math.op("log")
#let kvan = link("https://www.math.stonybrook.edu/~roblaz/Reprints/Lazarsfeld.PCMI.Short.Course.MI.pdf#page=10")[Lazarsfeld, Theorem 2.2]

= Clusters of folded contacts

Put signed Coulomb charges at $(T,T^2,0)$ where
$T=plus.minus a_l$, $0<a_1<dots<a_m<=1$. Write
$
    n=2m, quad u_l=a_l^2, quad A_l=a_l b_l, \
    q_(l,plus.minus)=plus.minus b_l+sigma D_l, quad
             max_l abs(D_l)=1 .
$
At very small positive $sigma$, two levels with
nearly equal $D_l^3/A_l$ can obstruct the estimates
in #pp and #fr. At such a contact we can have
simultaneous cancellation in the two folded sums.

We first give two subexponential bounds. In the first,
the list of unresolved pairs can have more edges
than levels. This includes clusters of three with
all pairs unresolved, subject to two logarithmic
bounds. In the second, clusters can have growing
size and the levels can be very concentrated. We
use a separation of slopes between nearby clusters.

*Theorem 3*, beginning on page thirty, handles
all even profiles simultaneously. It gives a
polynomial bound for fixed quartet gap, using
levels arranged in close pairs and conditions on
the odd strengths. The proof interpolates at four
corners of a square.

Neither of the first two estimates needs a lower bound on any
coefficient of the stationary scalar in charts
with real $w$ on the specified edges. The count
uses a function vanishing at those contacts.
Keeping only a positive part after taking logarithms
allows a loss of $o(n log n)$ in the logarithm
when the quartet gap is fixed.

These are paper results. The tests on the list
of edges and the geometric assumptions are
restrictions on the arrays.

#pagebreak()
= Data and graph

Fix $A,B>=1$. Use the margins in #pp. All signed
node gaps are at least $n^(-A)$ and
$n^(-A)<=abs(q_(l,plus.minus))<=1$. For every set $I$
of four distinct signed nodes whose sum has modulus
at most $n^(-B)$, require two complete levels or
$
 min_(epsilon in {1,-1}^I)
       abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta .
$
Take $delta=1$ if only complete levels occur.
Otherwise require $C_* h log n<=delta<=1$, with
$h$ the largest gap of the ordered $arccos T$
including the endpoints $0,pi$. Take
$
        0<sigma<=exp(-n^(2M))
$
for a sufficiently large fixed $M$. We have
inverse polynomial lower bounds on $abs(A_l)$.

Use a simple graph $cal(G)$ on the levels.
A sufficient rule for the theorems is
$
    abs(D_i^3/A_i-D_j^3/A_j)>=exp(-n^(M/2))
                    quad "off the graph",                      (1)
$
and $abs(D_i)>=exp(-n^(M/2))$ at all vertices.
There is no separation within the graph. For an
ordered pair of distinct vertices put
$
                  c_(i j)=abs(A_j/A_i)^(2/3).
$
Page three gives the more general rule, which can
also be used with zero entries of $D$.

We take $C_*$ sufficiently large in terms of
$A,B$ and the fixed slack of the theorem, and $M$
sufficiently large in terms of the same data.
The estimates concern sequences with $n$ tending
to infinity. All the little-oh conditions below
are along that sequence.

#pagebreak()
= Which edges are needed?

For levels $i,j$ use a monic quadratic $R$ with
$R_i=R(u_i)$ and use radicals $s_l^2=R_l$.
Take all charts
$
 s_i=t, quad s_j/t arrow.r w, quad w^3=-A_j/A_i , \
        s_(l)(0)^2=(u_l-u_i)(u_l-u_j) quad (l!=i,j).
$
The exterior signs remain arbitrary. Follow the unique local graph
$
       sum_l A_l/s_l^3=0 , quad F=sum_l D_l/s_l .
$
It exists on $abs(t)<=2n^(-D_0)$ for a sufficiently
large fixed $D_0$ in terms of $A,B$. Indeed after
multiplying by $t^3$ use the variable $s_j/t$.
The derivative at $w$ has an inverse polynomial
lower bound and all exterior terms are regular
with polynomial estimates. See page six of #fr.

*Graph rule.* In every chart, require either
$
       sup_(abs(t)<=n^(-D_0)) abs(t^2 F'(t))>=exp(-n^M)       quad (2)
$
or a real $w$ and an edge $i,j$ of $cal(G)$.
The expression at zero uses the analytic extension.
Take $M$ sufficiently large after $D_0$.

Indeed the pole coefficient $D_i+D_j/w$ suffices
to test (2). The modulus of the difference in (1)
is at most a polynomial times the modulus of this
coefficient by factoring the difference of cubes.
For nonreal $w$ the angle gives a lower bound
by an inverse polynomial times
$max(abs(D_i),abs(D_j))$. This proves sufficiency
of the rule on page two.

#pagebreak()
= First theorem

Write $lg^+ x=max(0,log x)$ for $x>0$, also allowing
the value $infinity$ for infinite $x$. Require
$
 max_i sum_(j!=i) lg^+ frac(1,abs(u_i-u_j))=o(n delta log n).    quad (3)
$
For real physical positions use
$
 R(v)=v^2+(1-2Y)v+D, quad D=X^2+Y^2+Z^2 , \
 S=max(1,abs(X),abs(Y),abs(D)).
$
Here $D$ without an index is a position coordinate.
For an edge $e=i j$ put
$
         B_e=frac(R_j-c_(i j) R_i,1+c_(i j)).
$
Its modulus is independent of the ordering. Require
that at every physical position off the plane one
can delete $o(n delta)$ edges so that
$
      sum_("remaining edges" e) lg^+ frac(S,abs(B_e))
                                 =o(n delta log n).              quad (4)
$
Both bounds must hold uniformly. Deletions can
depend on position. A zero in the denominator
requires deletion.

*Theorem 1.* Fix $epsilon>0$. Assume the graph rule,
(3), (4) and at most $(5/4-epsilon)m$ edges. Then
the physical equilibria off the site plane are
complex isolated on the positive lifts. Counting
with complex local multiplicities, their number is
$
                           exp(o(n)).
$
In particular the edge budget allows disjoint
complete graphs of sizes at most three. No bound on
a component size is needed in the theorem.

For example (3) follows at fixed $delta$ if for
every fixed $gamma>0$ the maximum number of levels
in an interval of length $n^(-gamma)$ is $o(n)$.
Split the sum at this scale and use the level gaps.
The same argument gives (4) if for every such
$gamma$ at most $o(n)$ normalized edge values
$abs(B_e)/S$ are below $n^(-gamma)$, uniformly in
position. Use a sufficiently slowly decreasing
$gamma$ and delete these edges.

#pagebreak()
= Second theorem

Divide some levels into disjoint blocks. In a
block take two lists of length $r>=2$, indexed
locally as $u_i,u'_i$ for $1<=i<=r$.
Require every edge of $cal(G)$ to lie within one
list. The lengths can differ between blocks.

For a block choose $H>=max(2,r)$. Use a sufficiently
large absolute $C$. Require
$
 rho=max_i abs(u'_i-u_i)<=H^(-C)
       min(min_i u_i, min_(i!=j) abs(u_i-u_j)).                quad (5)
$
For an edge in either list let $i,j$ be its
indices. Use the following test when *at least
one* of the two corresponding edges is present.
Write $p_(i j)(v)=(v-u_i)(v-u_j)$ and use primes
for the second list. Put
$
       kappa=c_(i j) frac(p_(i j)(u'_i),p_(i j)(u'_j)), quad
       lambda=c'_(i j) frac(p'_(i j)(u_i),p'_(i j)(u_j)) .       quad (6)
$
Use one fixed ordering, for example $i<j$.
Require
$
   H^(-1)<=abs(kappa),abs(lambda)<=H, quad
                        abs(kappa-1/lambda)>=H^(-1) .          quad (7)
$
Page six allows an alternative for $r=2$.

For each $i$ take the interval between $u_i$ and
$u'_i$. Let $b$ be the maximum number of these
intervals, over all blocks together, covering
one point. Require
$
         1+b+sum_("blocks") frac(log H,log n)=o(n delta).        quad (8)
$
*Theorem 2.* Under the graph rule and (5)–(8)
the conclusion of Theorem 1 holds. Neither (3)
nor (4) is required.

#pagebreak()
= A variant for blocks of four

When $r=2$, in place of (7) one may use
$
    abs(1-kappa)>=H^(-1) max(1,abs(kappa)), \
    abs(1-lambda)>=H^(-1) max(1,abs(lambda)).                 quad (9)
$
For instance if the two displacements
$u'_i-u_i$ have the same sign, both ratios in
(6) are negative by (5), and (9) holds. This
works even if both ratios equal $-1$.

The tests distinguish two difficulties. For
$d=abs(u_i-u_j)$, one has
$
  kappa=-c_(i j) frac(u'_i-u_i,u'_j-u_j) (1+O(rho/d)).
$
The same holds for $lambda$ with $c'_(i j)$.
Thus when both slopes of the strength data are
close to one another, (7) can fail if the two
displacements are nearly proportional in modulus
to the two $abs(A)^(2/3)$ values.

With opposite directions, failure also of (9)
means at least one ratio is very close to one
for large $H$. This occurs for reflections. For
example, take $u_i+u_j=u'_i+u'_j$ and both
strength slopes one. The ratios are one exactly.
The four points can belong to a common pairing
line as in #fc.

There is an exact obstruction here. In a block with
$r=2$, consider a polynomial $P(z_i,z_j)$ of degree
at most $s$ in each variable, with $P(1,1)=1$.
The two vanishing conditions of page eight for
$kappa=lambda=1$ would make both $P(t,t)$ and
$t^(2s) P(1/t,1/t)$ divisible by $t^(s+1)$.
This forces $P(t,t)=0$ identically. Thus the
separation issue cannot be removed just by raising
the degree in that construction.

We give explicit families with growing $r$ after
the proof. We first construct the functions used
at the contacts. All the constants in the following
interpolation argument are absolute.
#pagebreak()
= Ratios in one block

Use $R_l=R(u_l)$ for complex monic quadratics and
$R'_l=R(u'_l)$ for the second list. Put
$
                  z_l=R_l/R'_l .
$
Near $R=p_(i j)$ the two variables $z_i,z_j$
are regular coordinates. The other $z_l$ are
analytic functions of the two coordinates with
$
                 abs(z_l-1)<=C' H^(-C)                         quad (10)
$
on a polydisk of fixed absolute radius. At
$R=p'_(i j)$ we use $1/z_l$ throughout, with the
same conclusion up to absolute factors.

Indeed set $x=R_i$, $y=R_j$, $d=abs(u_i-u_j)$.
For any $v$,
$
 R(v)=p_(i j)(v)+frac(u_j-v,u_j-u_i)x
                       +frac(v-u_i,u_j-u_i)y .
$
In $x=z_i R'_i$, $y=z_j R'_j$, the matrix on
$x,y$ on the right has norm at most
$C' max(abs(z_i),abs(z_j))$ by (5).
Thus on a fixed small polydisk these equations
give $abs(x),abs(y)<=C' d rho$ by a linear
inverse. They invert the given ratios as germs
since $R'_i,R'_j$ are nonzero at the center.

For $l!=i,j$ the change from $p_(i j)(u_l)$ in
$R_l$ is at most
$
       C' rho (abs(u_l-u_i)+abs(u_l-u_j)).
$
The same bound holds for $R'_l-p_(i j)(u_l)$.
Divide by $abs(p_(i j)(u_l))$ and use (5). This
proves (10), also for the Taylor coefficients
of the difference from one through any fixed
order, with constants for that order.

#pagebreak()
= Two conditions on a polynomial

Set $s=10$. At the first point of a tested pair
in (6), write an analytic function in
$
                 x_*=z_i, quad y_*=z_j-kappa z_i .
$
A jet consists of the coefficients of $x_*^p y_*^q$
with $p+2q<=s$. At the second point use the same
convention with $1/z_i,1/z_j,lambda$.

We seek a polynomial of degree at most $s$ in each
of the $r$ variables with
$
  P(z)=1+sum_(i j) (z_i-1)(z_j-1) B_(i j)(z_i,z_j) ,           quad (11)
$
where the sum uses the tested pairs, once each,
and each $B_(i j)$ has degree at most $s-1$ in
each variable. At the first point require zero
jet for $P$ after substitution as on page seven.
At the second require zero jet in the reciprocal
variables $v_l=1/z_l$ for
$
                      (v_i v_j)^s P(1/v).
$
This expression is regular there after substitution,
since all other $v_l$ are near one.

*Interpolation claim.* Assuming (5), (7), the
coefficients of (11) can be taken bounded by
$H^(C_1)$ with an absolute $C_1$ independent of $C$.
The same holds if the slopes $kappa,lambda$ in
the jet definitions are changed to complex numbers
with (7) relaxed by factors two. For slopes depending
holomorphically on parameters, we can make the
coefficients depend holomorphically on them.

The point of using two lists is that the expression
$
                  cal(B)=frac(P(z),product_l z_l^(s/2))        quad (12)
$
only costs powers of ratios between levels close
in the order. Its denominators are canceled to
extra order at the specified contacts.

#pagebreak()
= The two-variable map

Fix one tested pair. Temporarily set all other
variables to one in both charts. Only its own
correction in (11) now contributes to the two jets.
Multiplication by $(z_i-1)(z_j-1)$ on the first
jet is invertible, as this is a unit and the
monomials of weight above $s$ generate an ideal.
The same is true for $(1-v_i)(1-v_j)$ at the
second jet. These operations and their inverses
have norms bounded by fixed powers of $H$, by
truncated power series and (7).

Thus it suffices to prescribe the two jets of
$
 B(z_i,z_j), quad
 (v_i v_j)^(s-1) B(1/v_i,1/v_j) .
$
Write $d=s-1$. Coefficients of total degree $k$
in $B$ contribute at degrees $k$ and $k'=2d-k$
in the two polynomials respectively. The polynomial
of the first group at $(1,t)$ has the form
$
              f(t)=sum_(a=max(0,k-d))^min(k,d) b_a t^a .
$
The reciprocal group at $(1,t)$ gives $t^d f(1/t)$.

The first jet imposes at $k<=s$ the Taylor
coefficients of $f$ at $kappa$ of orders zero
through $min(k,s-k)$. This follows by writing
$z_j=kappa z_i+y_*$. At $k>s$ there is no
condition. The second has the same rule at degree
$k'$ for $t^d f(1/t)$ at $lambda$. In the overlap
these are equivalent to the corresponding orders
for $f$ at $1/lambda$, by the invertible local
change and multiplication. All costs are bounded
by fixed powers of $H$.

#pagebreak()
= Solving the jet system

If only one end has conditions, use its polynomial
in the given orientation. All powers from zero
through its total degree occur, so truncated
Taylor polynomials solve the problem.

The overlap is $k=s-2,s-1,s$. The numbers of
conditions are respectively
$
                   (3,1), quad (2,2), quad (1,3).
$
After factoring out the lowest power of $t$ in
$f$, which is a unit at both points, at least
four consecutive powers starting at zero are
available. Cubic Hermite interpolation suffices.
For example, first match the orders at $kappa$
by a Taylor polynomial, then add a multiple of
$(t-kappa)^a$ if there are $a$ orders there.
Choose the remaining factor by matching the
prescribed residual divided by that power at
$1/lambda$. This has degree at most $3-a$.
Condition (7) bounds the coefficients by a fixed
power of $H$ times the maximum input norm. These
formulas are holomorphic in the two slopes.

We have a right inverse for the direct sum of the
maps, with the maximum norms on all coefficients.
Restoring the other variables as in (10) changes
the map by at most $H^(C_2-C)$ in operator norm.
Indeed all terms of a correction involving another
variable contain its difference from one. At the
second point, inverse powers of those other variables
are analytic units. The factors of $v_i,v_j$ clear
the possible poles. Changes of coordinates in the
fixed jets cost a power of $H$ by (7), and there
are at most $r^2<=H^2$ corrections.

Take $C$ sufficiently large. Compose the right
inverse with the inverse of the resulting perturbation
of the identity, given by a convergent geometric
series. Apply to the negative jets of the constant
term in (11), including the factor at the second
point. This proves the claim, including the uniform
holomorphic choice.

#pagebreak()
= Order gained in a block

Here and below use $P_*$ for polynomial bounds in
$n$ with fixed powers. They are independent of the
distance cutoffs still to be chosen. By (5) and
the node gaps, $H<=P_*$ in every block.

Suppose near $p_(i j)$ that for a sufficiently small
positive $a$ we have
$
   1/P_*<=abs(R_i)/a,abs(R_j)/a<=P_* , \
          abs(R_j-tilde(c) R_i)<=P_* a^(5/2),                quad (13)
$
with $abs(tilde(c))<=P_*$. Use the first slope
in (6) with $tilde(c)$ replacing $c_(i j)$ and
assume (7) with the allowed slack. We then have
$
            abs(z_i)<=P_* a, quad
            abs(z_j-kappa z_i)<=P_* a^2 .
$
Indeed $R'_i,R'_j$ differ by at most $P_* a$
from their values at the contact, where they have
inverse polynomial lower bounds. The first jet
vanishing gives $abs(P(z))<=P_* a^(s+1)$.
One can expand through ordinary degree $s$ and
bound the remaining series by Cauchy estimates
on an inverse polynomial disk. There (10), (11)
give polynomial bounds, since each correction uses
only two variables.

Thus $abs(cal(B))<=P_* a$, using the two small
ratios and (10) on the others. The product of the
other ratios or their inverses to any fixed power
costs an absolute constant by $r<=H$ and (10).
At $p'_(i j)$ apply the reciprocal test and
divide the cleared numerator by $(v_i v_j)^(s/2)$,
with all other factors units of the same kind.
This gives the same bound at the second contact.

#pagebreak()
= Two short lists

For the alternative (9) use in place of (12)
$
 cal(B)=frac((z_j-kappa z_i)(z_i-lambda z_j),z_i z_j M_1 M_2),
$
where $M_1=max(1,abs(kappa_0))$,
$M_2=max(1,abs(lambda_0))$ use the original values
of the slopes. For variable slopes allow a change
of at most $1/(4H)$ times $M_1,M_2$ respectively.
This expression still satisfies
$
                         abs(cal(B))<=P_* a
$
under (13) with the indicated slope. In fact the
first factor gains one order from its linear
cancellation, and at the second contact use
$1/z_j-lambda / z_i$ after inverting both ratios.
Its normalization at $z_i=z_j=1$ now has modulus
at least $1/(4H^2)$.

At physical positions the actual ratios in each
block satisfy $abs(z_i-1)<=C' H^(-C)$. Indeed
$
                 R(v)=(Y-v)^2+v+X^2+Z^2
$
and $abs(frac(R'(v),R(v)))<=C'/v$ on $0<v<=1$,
where the prime now denotes a derivative.
Use (5) and integration. Thus (11) gives
$abs(P(z))>=1/2$ by its coefficient bound for
large enough $C$, and in (12) the denominator
is at most two. For the short alternative use
the estimate at one and (9). In both cases
$
              abs(cal(B))>=H^(-C_3)                            quad (14)
$
with an absolute constant. These estimates use
only the original slopes at physical positions. All
interpolation and contact estimates have slack
under sufficiently small slope changes as specified.
#pagebreak()
= Parameters for the count

Take an integer $L>=1$ with $L=o(n delta)$.
For Theorem 1 take it at least $frac(n,log n)$, the
maximum number of deletions used, and the bounds
in (3), (4) divided by $log n$. This is possible,
since at least half of the levels are in some
interval of length $1/2$ and (3) then implies
$n=o(n delta log n)$. Fix one deletion list at
a time, obtaining a lower estimate only for the
physical positions it serves. There are at most
$sum_(q<=L) binom(2m,q)=exp(o(n))$ lists by the edge
budget and the elementary binomial bound. For
Theorem 2 take $L$ at least the left side of (8).

We use the argument of pages fourteen through
twenty-five of #am. The new factors will depend
holomorphically on the parameters before taking
absolute values. We also change the outer tests
there by taking logarithms. We give the details
needed for the count.

Use all complex coordinates $X,Y,D$, with
$
     Q(T)=R(T^2)-2X T, quad r_T^2=Q(T)!=0 , \
           sum_T frac(q'_T,r_T^3) (1,T,T^2)=0 .                quad (15)
$
Here $R(v)=v^2+(1-2Y)v+D$. At a physical position
use $D$ as on page four. The change is locally
invertible for $Z!=0$ and there are at most two
heights. Vary independent complex parameters by
$
 q'_(l,plus.minus)=q_(l,plus.minus)(1+xi_l)+sigma y_(l,plus.minus).
$
Use disks about zero of a sufficiently small
fixed inverse polynomial radius, with slack.
All later choices allow that radius to depend
only on the fixed data.

#pagebreak()
= Moving the slopes

Replace $c_(i j)$ wherever used in the multipliers by
$
       tilde(c)_(i j)= c_(i j)
                     (frac(1+xi_j,1+xi_i))^(2/3)
$
with the power one at the center. In (6) make
this change on both lists. All original slopes
in (6) and their reciprocals have polynomial bounds
by the gaps. Thus the same disks suffice for all
slack requirements on pages eight and twelve.
Use the holomorphic choice in (11).

Keep $S$ from page four. Write
$
 d=min_T abs(Q(T))/S, quad u=abs(X)/S, \
 R_0=(product_T abs(Q(T)))^(1/n), quad
 Y_0=product_(T arrow.r T') abs((1+r_T/r_(T'))/2)
$
on the increasing cycle of signed nodes. Take
$
 tau=n^(-F L), quad r_*=n^(-F_* L), quad
 tau_-=n^(-F' L), quad eta=n^(-G L)
$
with large fixed powers chosen in this order.
The exponents $F,G$ used in cutoffs are independent
of the folded sums. On $u<=2eta$, $d>=tau_- /2$
use only lifts satisfying
$
          abs(r_(l,+)/r_(l,-)-1)<1/2 quad "for every level".
$
This agreement has no boundary there since the
squares of the ratios differ from one by
$O(eta/tau_-)$, and it holds at positive lifts.
Also $abs(R_l)$ is comparable with either
$abs(Q(plus.minus a_l))$, so all ratios needed in
(12) are defined.

We recall two bounds of #am, page sixteen. At a
sufficiently small $d$ on solutions there is a
unique quartet of small signed nodes. Their
normalized moduli are in $[d,P_* d]$, the rest
at least $1/P_*$, and $S<=P_*$. Also
$
              Y_0<=P_* d^(-2), quad R_0/S>=d^(4/n)/P_* .
$

#pagebreak()
= The contact and its chart

These bounds follow by Vandermonde inversion,
quartic interpolation and bounded variation of
the logarithms along the exterior edges, as in
#pa. In particular every physical lift has
$d>=1/P_*$. For small fixed inverse polynomial
$u$ or smaller, a small quartet has two complete
levels. Conversely on such a quartet $u<=P_* d$.

At $d<=2tau$ on the agreeing region of page
fourteen, use the charts of pages six through
eight of #pp. At the incident levels put
$
       R_i=t^2, quad R_j=t^2 (w^2+z), quad X=t^2 x
$
with the center input choice of $w$. Select the
sign of $t$ near $r_(i,+)$. Recover the exterior
choices and the cube root as there. More precisely,
$abs(t)^2$ is between $d/P_*$ and $P_* d$,
$abs(x)<=P_* eta/tau_-$, and for the square
root $v$ of $R_j/R_i$ near $r_(j,+)/t$ one has
$
 A_(i)(1+xi_i)+A_(j)(1+xi_j)v^(-3)
              =O(P_* (abs(x)+abs(t)^3+sigma)).
$
This is the odd row times $t^3/2$, using agreement.
It puts $v$ in the specified neighborhood of the
corresponding cube root, with choices locally fixed.
Take $G$ sufficiently large after $F'$ so that
$abs(x)<=abs(t)^3$ on the region. Also
$sigma<=abs(t)^3$ since $L<=n$ and $M$ is large.

Consequently whenever the original $w$ is real
we obtain
$
              abs(R_j-tilde(c)_(i j) R_i)<=P_* d^(5/2).         quad (16)
$
Indeed $v$ differs from the corresponding moved
root by at most $P_* abs(t)^3$ by factoring the
cubic and using separation. Thus (13) holds with
$a=d$. These estimates involve only fixed
polynomial losses before $F$ is chosen.

#pagebreak()
= The direct product

For Theorem 1 the following refinement uses (3).
On the region of page fourteen one has
$
 R_0/S>= n^(-C_4 L) min(1,d^(4/n)).                           quad (17)
$
To prove it normalize the vector of coefficients
of $R$ by $S$. Its norm is between absolute positive
constants since $u$ is small. Write the polynomial
as a scalar times two linear forms of coefficient
norm one, using a constant form if necessary.
The scalar is bounded above and below by absolute
constants by compactness and the absence of zero
divisors.

On the unit interval a form with small linear
coefficient is bounded below. For any remaining
form mark the level nearest its complex zero.
At every other level the modulus is bounded
below by a constant times the distance to the
marked level by the triangle inequality. Thus
the sum of the negative parts of $log(abs(R_l)/S)$
off at most two levels is $O(n+L log n)$. Use the
same estimate for both signed evaluations by
page fourteen. The remaining at most four terms
use $d$. This proves (17), in fact with
$exp(-O((n+L log n)/n))$ in place of $n^(-C_4 L)$.
We will use this sharper factor for arbitrary
powers up to $O(n)$.

Let $E$ be the set of endpoints of deleted edges,
so $abs(E)<=2L$. Form
$
 Z_1=product_("retained" i j)
           frac(abs(R_j-tilde(c)_(i j) R_i),(1+c_(i j)) R_0).
$
By (4) and $R_0<=O(S)$, at the specified physical
positions with the original input,
$Z_1>=n^(-O(L))$. Here and below $n<=L log n$
is used in Theorem 1 only.

#pagebreak()
= Gain at every selected edge

All numerators in $Z_1$ after division by $1+c_(i j)$
are $O(S)$. Hence for $d<=1$ we have
$
 Z_1<=n^(O(L)) d^(-5/2+2epsilon)
$
by the sharper estimate on page sixteen and the
edge budget. At a contact with a retained edge
and a real $w$ use (16) for this edge to obtain
$
                     Z_1<=n^(O(L)) d^(2epsilon) .              quad (18)
$
No count of its neighbors has entered the estimate.

For the multiplier below, $Z$ is unrelated to height.
Take a fixed integer $j_1$ with $2epsilon j_1>=6$
and an integer $j_2>=4j_1+8$. Use
$
      Z=Z_1^(j_1) product_(l in E)
                             abs(Q(a_l)/R_0)^(j_2) .
$
At a contact meeting $E$, one extra numerator is
at most $P_* d S$. The total additional exponent
loss from $R_0$ is at most $4j_2 abs(E)/n=o(1)$.
Thus at all contacts on graph edges with real $w$
in the range of page fifteen,
$
         Z<=n^(O(L)) d^4 .                                     quad (19)
$
Indeed at retained edges use (18), and at deleted
edges use $j_2-5j_1/2-o(1)>4$. At all points of
the inner region, using (17) at $d>=1$ as well,
$
        Z<=n^(O(L)) max(1,d^(-C_5)).                           quad (20)
$
Here $C_5$ is fixed. At the specified physical
lifts at the original strengths, $Z>=n^(-O(L))$
by page sixteen and the fixed polynomial bound
on the reciprocal distance for the extra factors.

All implied constants in (19), (20) and the
physical lower bound can be taken independently
of the cutoffs $F,F_*,F',G$.
#pagebreak()
= The product over blocks

For Theorem 2 put
$
                    Z=product_("blocks") abs(cal(B))^4 .
$
At physical positions (14), (8) give the required
lower bound $n^(-O(L))$. We verify (19), (20)
for this choice.

In a block use (11) and its coefficient estimate,
or the expression on page twelve. It follows that
$
      abs(cal(B))<=H^(C_6) exp(s sum_i abs(log abs(z_i))) .
$
For (11) this follows term by term since every
exponent before division is between zero and $s$,
and there are polynomially many terms in $H$.
There is an analogous bound for page twelve by
the choice of its normalizing constants.

Over the unit interval clip $log(abs(R(v))/S)$
from below at $-C_7 log n$ with a fixed sufficiently
large $C_7$. The total variation of the clipped
function is $O(log n)$ since its upper bound is
absolute and each modulus threshold has at most
four crossings. Thus summing the absolute clipped
differences over all intervals costs $O(b log n)$.
At most two levels can be below the threshold by
quadratic interpolation, the gaps and the lower
coefficient bound on page sixteen. Each occurs in
just one interval or none. Removing the clipping
there costs $O(log n+lg^+(1/d))$ by comparability
on page fourteen. This proves (20).

At a selected contact the block containing its
edge contributes at most $P_* d^4$ after taking
the fourth power, by pages eleven, twelve and (16).
Every other level outside this block has a fixed
inverse polynomial distance lower bound by the
quartet property. Thus in the remaining product
there is no cost involving $d$ from removing the
clipping. This proves (19), with the same
independence of constants as in Theorem 1.

#pagebreak()
= A logarithmic weight

Use
$
                   Y_*=n^(C_8 L) Y_0 Z
$
in the agreeing region on page fourteen. Take
$C_8$ sufficiently large before the cutoff powers
so $Y_*>=1$ at the specified physical lifts.
Here $Y_0>=1$ by arithmetic and geometric means.

For $u<=eta$ and agreement, the inner weight $V$
above $d=2tau$ is $(log Y_*+1/4)_+$, using zero
where $Y_*=0$. In $d<=2tau$ distinguish two cases.
+ On graph edges with real $w$ use this formula
  down to $d=tau$, then zero. By (19) and the
  bound on $Y_0$ the formula gives zero near this
  cutoff for $F$ sufficiently large.
+ In all other charts use, down to $d=tau_-$,
  $
      V=(log Y_*+1/4-C_9 L (log n) chi(abs(t)/r_*))_+ ,         quad (21)
  $
  then zero. Here $chi$ is smooth, nonnegative,
  one below one and zero above two.

Indeed $abs(t)^2$ lies between $d/P_*$ and $P_* d$.
Take $F_*$ sufficiently large after $F$, then
$F'$ sufficiently large after $F_*$. Thus $chi$
vanishes near the upper interface and is one near
the lower cutoff. By (20) and the cycle bound,
$C_9$ sufficiently large after $F'$ makes (21)
zero near its lower cutoff. Choose $G$ sufficiently
large after the distance cutoffs. Set $V=0$ off
the selection within $u<=eta$.

The choices are locally fixed where needed on
solution disks. All products used before taking
logarithms have logarithms subharmonic along those
disks, by holomorphic dependence and nonvanishing
of every denominator. Only (21) will have a
Laplacian error.

#pagebreak()
= The outer weights

For clarity we specify the changes in pages
nineteen through twenty-two of #am. There the
positive parts are applied to squares minus one.
Here, whenever the product before squaring is $y$,
use
$
                          (log y)_+
$
instead. Use zero where $y=0$. The subharmonicity
holds by the holomorphic modulus description,
also for the finite maximum in the angular
normalization of that proof. At ramification
points use bounded removable extensions as there.

The first product is
$
                  n^(M_1 L) (abs(X)/R_0)^4 Y_0 .
$
Use it for $d>=n^(-F_3 L)$, and zero below.
Use it on the full displacement range in the
purely reflected case. Otherwise use it on
$u<=eta_0$ for a small fixed inverse polynomial
$eta_0=n^(-G_0)$. Take $M_1$ large after $G,C_8$
so that on $eta/2<=u<=2eta$, $d>=tau_-$ where the
inner test applies, the product is at least
$2Y_*$ by (20). This gives domination for the
logarithmic weights as $log 2>1/4$. It also gives
a weight of at least one at physical lifts with
$u>=eta$ in its range, by increasing $M_1$.
Choose $F_3$ large after $M_1,F'$. At the lower
cutoff the quartet is reflected, so $u<=P_* d$.
Thus the product is bounded by
$
                   n^(M_1 L) P_* d^(2-16/n)
$
and the weight vanishes near this cutoff.

In the angular case also use the second product
of #am, page twenty-two, on $d>=n^(-F_1)$,
with zero weight below. We recall the bounds
to specify the dependence on $L$.

#pagebreak()
= The angular cost

In the notation on pages twenty and twenty-one
of #am take the product
$
      n^(M_2 ell) (abs(X)/R)^ell Y_0 J_p,
        quad ell=max(L,ceil(F_1)), \
                     p=ceil(K_1 ell (log n)/delta).
$
Here $R$ in this display is the weighted geometric
mean in that argument, independent of the monic
quadratic notation. The proof there uses
$p<=n^3$, valid since $L<=n$, $delta>=1/n$.
Above the second cutoff this mean is comparable
with $S$ and $J_p<=exp(O(p))$. At physical positions
or $u<=2eta_0$ one has $J_p>=1$. Thus the product
gives weight at least one at physical positions
with $u>=eta_0$ and dominates the first product
near $u=eta_0$, by choosing $M_2$ sufficiently
large after $M_1,G_0$. Here the distance near the
interface has a fixed inverse polynomial lower
bound independent of $F_1$.

At the second cutoff the two upper estimates of
page twenty-two there are
$
 n^((M_2+C') ell+2F_1-K_1 ell/16) , \
 n^((M_2+C''+2K_1-F_1) ell+2F_1)
$
for angular and reflected quartets respectively.
Choose $K_1$ then $F_1$ sufficiently large, then
$C_*$ sufficiently large. The resulting weight vanishes near
the lower boundary in either case. In particular the mesh constant
does not grow with $L$.

Glue the weights by maxima as there, using the
first on $u<=eta_0$ and the second throughout,
then including $V$ on $u<=eta$. In the purely
reflected case use the first everywhere and
include $V$ on $u<=eta$. Denote the result by $W$.

#pagebreak()
= A sign estimate with a large threshold

On solutions over the parameter disks the weight
is continuous and bounded. It has the Borel majorant
on the whole radical graph
$
  C' n^3 bold(1)_(d>=n^(-C' L), Y_0>=n^(-C' L/delta)) .       quad (22)
$
Indeed the cutoff and product bounds give the two
thresholds and the logarithmic weight is
$O((L/delta) log n)$. Here use also
$Y_0<=n^(O(L))$ above the distance cutoff by
threshold integration on the polynomial $Q$.

At any fixed position the number of signs in
(22) is $exp(o(n))$. We give a direct estimate.
Factor the normalized quartic into four linear
factors. Along the ordered real nodes, each
factor has modulus first decreasing and then
increasing. Its argument on edges avoiding a zero
changes monotonically with total variation at
most $pi$, allowing a jump of $pi$ across a real
zero. To bound logarithmic variation in modulus
for individual factors, use factors of coefficient
norm one. Mark a closest level in the signed
node list for each factor with appreciable linear
coefficient. Off the edges incident to marked
nodes each such modulus is between $1/P_*$ and
an absolute constant by the gaps. For small
linear coefficient the same holds without marking.
Thus the sum of absolute changes of logarithmic
moduli there is $O(log n)$. Exclude also the
closing edge of the cycle.

Consequently except for $O(sqrt(n) log n)$ edges
one has
$
                  abs(Q(T)/Q(T')-1)<=C'/sqrt(n) .
$
At each remaining edge one of the two relative
signs has cycle factor at most $C'/sqrt(n)$.
The product of *any* subset of the other factors
is at most $n^(O(L))$ by clipping at the threshold
in (22) and integrating modulus crossings of $Q$.

#pagebreak()
= The number of signs and charts

Thus at most $O(L/delta)$ of the small-factor
choices occur. Choose one initial sign, all
relative signs on the excluded edges, and the
small-factor edges on the rest. This gives at most
$
 2^(O(1+sqrt(n) log n))
                  sum_(j<=C' L/delta) binom(n,j)=exp(o(n))     quad (23)
$
by $L/delta=o(n)$. The same proof works for a
bounded number of ordered paths, with a fixed
degree polynomial and moduli between $1/P_*$
and $P_*$ at the nodes, with threshold $n^(-O(L))$.

On holomorphic solution disks any negative part
of the Laplacian of $W$ is bounded by
$
 C' L (log n) abs(dif t)^2/r_*^2
      bold(1)_(r_*<=abs(t)<=2r_*, Y_0>=n^(-C' L)) .            quad (24)
$
This is the estimate on page nineteen of #pp.
On the band one may add a sufficiently large
multiple of $L(log n) abs(t/r_*)^2$ to all terms
of the maximum. The logarithmic threshold follows
from (20), and below threshold the term (21)
vanishes locally with slack.

Only $exp(o(n))$ charts can contribute to (24)
across the entire parameter range. Indeed retain
just the cycle edges between successive positive
nodes missing the two incident levels. Any product
of removed factors costs at most $n^(O(L))$.
Discard also retained factors smaller than $1/n$,
at most $O(L)$ of them by the same estimate.
There are $exp(o(n))$ choices for this list.
On the remaining edges one may replace exterior
radicals by their contact values with bounded
factor loss in the product. Each factor changes
by $O(P_* tau)$, at most $n^(-3)$ by our choice
of $F$ and the chart estimates.
#pagebreak()
= The remaining scalar

The contact values in the preceding argument
are radicals of the quartic $p_(i j)(T^2)$ off
the two incident levels, with fixed polynomial
bounds on moduli and reciprocals. Apply the
proof of (23) there. Deleting $O(L)$ edges adds
at most $2^(O(L))$ choices of initial signs.
Agreement determines the negative nodes as well,
and the ordered pair and the cube root cost a
polynomial. This proves the assertion about (24).

Every chart where (21) is used satisfies (2).
We recall the needed estimate of #pp, pages
seven and eight, and #pl, page eleven. Write
$
      p=t sum_T q'_T/r_T .
$
On a fixed inverse polynomial disk in $t$ solve
$p_x=p_z=0$ on the chart of page fifteen and
write $p_*$ for the stationary value. The graph
is unique in the small ball, by the invertible
transverse Hessian at zero amplitude. Indeed its
mixed entry is the nonzero derivative of
$2(A_i+A_(j)(w^2+z)^(-3/2))$ at zero, and the
two diagonal entries are zero at the center
$t=x=z=0$ with zero input changes and amplitude.
All inverse and analytic costs are fixed polynomial
ones as there. Choose $D_0$ on page three to work
inside this disk with slack, before $M$.

On the graphs the remaining equation is
$
             cal(R)=(t p'_* -p_*)/sigma=0 .
$
At zero amplitude $x=0$ and $p_*=0$ by oddness,
also with the parameter changes of page thirteen.
Cauchy estimates in the amplitude give a polynomial
upper bound for $cal(R)$ throughout the disks.
At zero input changes its value is
$2t^2 F'(t)+O(P_* sigma)$, since the first derivative
of $p_*$ in the amplitude uses only the explicit
derivative of the strengths. All these estimates
hold for arbitrary $D_i,D_j$ in the stated range.

#pagebreak()
= A lower bound and isolation

By (2) and the smallness of $sigma$, the supremum
of $abs(cal(R))$ at zero input changes on the disk
of page three is at least $exp(-n^M)$. On
$abs(t)<=r_* /2$ it is still at least $exp(-P_*)$.
Indeed take $F_*$ large after $D_0$ and use three
circles with outer radius twice the fixed test
radius. The logarithmic loss is multiplied by at
most $O(1+L log n)$. The smaller disk bound persists,
with a factor two loss, at good parameter centers
arbitrarily close to zero, by continuity and the
finite chart list for each input.

For isolation at the given strengths use the
compact curve argument of page twenty-one of #pp.
On any algebraic solution curve the outer weight
is bounded subharmonic. It extends to the compact
normalization and is constant. Some ratio of the
signed evaluations varies by interpolation of the
monic quartic, so $d$ tends to zero somewhere.
Consequently this weight is zero. No open part
of the curve in an agreeing contact chart using
(21) is possible, by uniqueness of the graph and
the scalar lower bound. Indeed $t$ must vary
there or the position and the finite list of
radicals would be fixed. This excludes the curve
also from the open bands supporting (24). Thus
$W$ itself is bounded subharmonic on the curve,
and zero by the same argument.

At each specified physical position $W>=1/4$ by
the physical estimates and the displacement
interfaces. Hence its positive lift is complex
isolated. In applying this argument a nonisolated
point would lie on an algebraic curve in the
solution set, by the usual dimension theorem
and cutting by planes through the point. This
proves isolation in both theorems, using the
appropriate deletion list at each position.

#pagebreak()
= The error in averaging

The system (15) has a full list of finitely many
simple solutions on a nonempty Zariski open set of
parameters. Indeed the individual changes span
the strength space since $sigma>0$, and the
coefficient matrix has rank three by Vandermonde.
Use regular values and constructibility as on
page eighteen of #pa. Take a good center as on
page twenty-five. Vary on lines through it with
coordinate $zeta$, choosing directions from disks
of a fixed inverse polynomial radius so all
parameters stay in their disks on $abs(zeta)<=2$.

The trace of $W$ on the good list has Laplacian
bounded below by minus the measure $nu$ summing
(24). Its logarithmic cost is
$
       integral_(abs(zeta)<=1) log frac(2,abs(zeta))
                             dif nu(zeta)<=exp(o(n)).           quad (25)
$
Indeed on a chart write the scalar as
$cal(R)(t,zeta)$. For fixed $t$ away from the
discrete exceptional set at the center, Jensen
bounds the sum of $log(2/abs(zeta))$ over its
zeros on $abs(zeta)<=1$ by
$
                       log frac(P_*,abs(cal(R)(t,0))).
$
Integrate over the band in $t$. By change of
variables this accounts for the measure with
$abs(dif t)^2$ on the branches. Each $(t,zeta)$
uses at most one point on the chart by uniqueness,
and constant $t$ branches contribute zero.

The integral of the last display is at most
$P_* r_*^2$. Indeed the nonnegative logarithm
has a value at most $P_*$ within $abs(t)<=r_* /2$
by page twenty-five. The Poisson density from
there on every band circle is at least a third
of uniform density. This gives (25) by (24)
and the chart count, with no inverse power of
$sigma$ in the cost.

#pagebreak()
= Return to the input

Apply the corrected circle mean on page twenty-four
of #pp. In detail add to the trace
$
         frac(1,2pi) integral_(abs(w)<=1) log frac(abs(zeta-w),2)
                                                  dif nu(w).
$
The sum is subharmonic off the finitely many
exceptions of the good list and extends across
them since bounded above. The correcting term is
continuous at good points inside, by locally
bounded density and integrability of the logarithm.
It is nonpositive and costs at most $exp(o(n))$
at the center by (25). Circle submean, passing
to radius one, therefore bounds the trace at the
center by its boundary mean plus $exp(o(n))$.
Here the original trace is continuous at good
boundary points and bounded on the good list
for each fixed input.

Average the directions independently with uniform
area measures. Common rotation preserves their
law. Thus the mean of the boundary terms uses
independent disks about the good center. Apply
Theorem 1 of #pa to (15) with parameters $1+xi_l$
and $y_(l,plus.minus)$. Each column uses at most two
radicals with bounded degrees, rank is three,
and the density cost is polynomial. Although the
actual weights use moving slopes, the majorant
(22) is independent of parameters and has pointwise
sign sum $exp(o(n))$ by (23). This proves the
same estimate for the averaged trace and hence
for the trace at the good center.

Take a finite selection of the specified physical
lifts at the given input. By continuity and
conservation of number, sufficiently close good
centers have weight at least $1/8$ on the lifts
in disjoint small neighborhoods, counting their
original multiplicities. This gives the stated
bounds, allowing two heights and summing over
the deletion lists in Theorem 1. The error rates
used for those lists depend only on the common
bounds on page thirteen.

#pagebreak()
= Examples with growing lists

We give families for Theorem 2. Take $N$ blocks
of common length $r>=2$, $m=2N r$. Allow $r$
fixed or tending to infinity with $r=N^(o(1))$.
For $i=1,...,r$ take centers
$v_i=1/4+i/(4r)$ and numbers $d_i=1+i/r$.
In block $k=1,...,N$ use
$
     u_i=v_i+2 k d_i/N^3, quad
                 u'_i=v_i+(2k+1)d_i/N^3 .
$
Allow independent changes up to $n^(-10)$ in
these levels. All twin intervals are disjoint,
so $b=1$. Internal gaps are at least $1/(8r)$,
and displacements are $O(N^(-3))$.

Take $A_l$ the same positive constant $1/8$
at every level. Then the ratios in (6) satisfy
$
         kappa,lambda=-d_i/d_j+O(r/N^3+n^(-6))
$
in the sense of the estimate for each. This
follows by expanding the two differences in
each evaluation at its nearby root. Hence
$abs(kappa-1/lambda)>=c/r$ with an absolute
$c>0$. Take $H=C' r$ for a sufficiently large
absolute $C'$. This proves (5), (7), (8) with
$delta=1$. Condition (5) holds even for the fixed
large power there since $r=N^(o(1))$.

Give each of the $2N$ lists a distinct constant
value of $D_l$ equally spaced from $1/2$ to one.
Then all coincidences of $D_l^3/A_l$ are the
cliques within single lists. Take precisely these
edges and use (1). In particular for $r>=4$ the
number of edges exceeds the budget of Theorem 1,
and the size of the support can be $m$.

#pagebreak()
= Checking the geometry

The signed nodes obtained from the levels have
gaps at least $n^(-5)$ for large $N$. We can
choose the independent changes on page twenty-eight
so all sums of four distinct signed nodes except
those from two complete levels have modulus
above $n^(-18)$. Indeed use independent uniform
changes of levels on the given intervals. Each
other quartet has a singly represented level,
whose square root changes at speed bounded below
by an absolute constant. Conditioning on the rest
bounds the small-sum probability by $O(n^(-8))$
per quartet. Sum over at most $n^4$ quartets.
Thus the purely reflected alternative with
$A=5$, $B=18$ applies. These data also give
the strength margins by $b_l=A_l/a_l$ and
the smallness of the amplitude.

For fixed $r$ even the level condition (3)
fails in this example, since $2N$ levels lie
within $O(N^(-2))$ of each center. The second
estimate handles this concentration through
ratios. We have verified graph membership using
the leading pole test. No claim of exact vanishing
of all the other local tests is required for these
examples.

== Limits

The first two proofs retain restrictions on the
real charts. In particular the first theorem
charges every unresolved edge against its total
budget even when many meet a single vertex.
The second uses lists that are close compared
to the gaps *within* a list. A near-reflection
matching with nearly equal slopes as on page six
can lose the right inverse for the two local jets.
A large clique without a second suitable list
also lies outside that argument. We next treat
even a single clique containing all the levels
under different geometric hypotheses.

The assertions concern the tiny positive amplitude
range and the stated geometric margins. They do
not estimate the maximum for arbitrary positions
or general signed strengths.
#pagebreak()
= All even profiles

Keep the geometry and margins of page two, but
discard (1) and the graph tests altogether. Apart
from at most a fixed $K$ additional levels, arrange
the levels in pairs. Write
$
      u_(i 0)<u_(i 1), quad h_i=u_(i 1)-u_(i 0), quad
         alpha_(i a)=abs(A_(i a))^(2/3) , \
          c_i=alpha_(i 1)/alpha_(i 0) .
$
Here $i$ indexes a pair of levels. Each level
still represents two signed nodes. For $i<j$ put
$
         l_(a b)^(i j)=-frac(h_i alpha_(j b),h_j alpha_(i a)),
                                     quad a,b in {0,1}.
$
Take a real $H>=n$ and a sufficiently large
absolute constant $C$. Require
$
 rho=max_i h_i<=H^(-C)
    min(min_i u_(i 0),min_(i!=j) abs(u_(i 0)-u_(j 0))),       quad (26) \
          H^(-1)<=c_i,abs(l_(a b)^(i j))<=H                 quad (27)
$
throughout. In each pair with $A_(i 0) A_(i 1)<0$
require
$
                         abs(1-c_i)>=H^(-1).                  quad (28)
$
For each $i<j$ require
$
       max(abs(1+l_(0 1)^(i j)),abs(1+l_(1 0)^(i j)))>=H^(-1). quad (29)
$

*Theorem 3.* Under (26)–(29), for _every_ real
list $D_l$ with $max_l abs(D_l)=1$ and
$0<sigma<=exp(-n^(2M))$, the physical equilibria
off the site plane are complex isolated on the
positive lifts, and their number with complex
local multiplicities is
$
                        n^(O_(A,B,K) lr((1/delta))) .
$
The constants $C_*,M$ and the lower threshold
on $n$ can be fixed in terms of $A,B,K$.

#pagebreak()
= The two sides of a pair

In particular the odd strengths can have arbitrary
signs if $c_i>=1+4/H$ throughout, assuming (26),
(27). Indeed
$
             l_(0 1)^(i j)/l_(1 0)^(i j)= c_i c_j .
$
This gives (29) since otherwise the quotient
would be at most $(H+1)/(H-1)$. One can also
allow $c_i=1$ for every $i$ with same signs within
each pair, if the ratios in (29) stay separated.
The condition on extra levels costs nothing in
these tests. The additional levels must still
satisfy the original margins on page two.

In this proof the graph can be complete. All
four combinations of two pairs of levels can
give contacts. We will interpolate at these four
points with weight $5/2$ in the direction
transverse to a specified tangent. Requiring
only order two in that calculation would lose
the dimension surplus. The interpolation will
have a fixed degree, independent of the number
of pairs.

We first show why the nonreal choices of $w$
are harmless even when both incident $D$ values
are arbitrarily small. We then prove the fixed
interpolation result on a product of two
projective lines. It is important to bound the
cost of the linear system uniformly, since we
will make small changes in its entries and will
use all the systems at once.

The last step is the construction of a single
multiplier for all contacts with real $w$. The
close pairs allow the estimates for that multiplier
to have a logarithmic loss of only $O(log n)$.
This is what gives the polynomial bound at a
fixed quartet gap.

#pagebreak()
= Nonreal choices of the cube root

For a moment use the individual level notation
of page three. If $w$ is nonreal, (2) always
holds for sufficiently large fixed $M$.
We give the details of this use of #pp.

First set $D_i=D_j=0$ and assume some exterior
entry has modulus one. Put
$
 L_l=(u_l-u_i)(u_l-u_j), quad c=w^2, \
 lambda_l=frac(1,L_l)+frac(c-1,(u_j-u_i)(u_l-u_j)), \
 H_0(U)=sum_(l!=i,j) frac(A_l,s_(l)(0)^3)
                               (1+lambda_l U)^(-3/2).
$
The imaginary parts of the slopes are separated
by an inverse polynomial, since $abs(Im c)$ has
this lower bound and the $u_l$ are real separated
levels. Apply the moments of weights
$frac(A_l,s_(l)(0)^3)$ to the Lagrange polynomial for
one exterior label. This costs $exp(P_*)$ by
the gaps and the coefficient bounds. Thus
$
      max_(0<=p<=n) abs([U^p]H_0)>=exp(-P_*) .
$
The binomial coefficients in these moments have
modulus at least one.

Pages fifteen and sixteen of #pp give
$sup abs(F-F(0))>=exp(-P_*)$ on a fixed inverse
polynomial disk, also inside the test disk of
page three. Indeed their zero-amplitude graph is
exactly the graph there, their axial function
twice $H_0$, and their exterior evaluation twice
our $F$. Their argument uses the two values of
the transverse coordinate at $t,-t$ and the
separated numbers $1/((u_j-u_i)(u_l-u_j))$.
It needs no separation from the real axis other
than the moment estimate just proved.

#pagebreak()
= Restoring the two entries

The preceding bound also holds for the supremum
of $abs(t^2 F')$ with an increased polynomial
in the exponent, by the maximum principle on
$F'$ and integration along radii. Fix $M$ large
enough that this last supremum is at least
$exp(-n^(M/3))$ before restoration.

If both incident entries have modulus at most
$exp(-n^(M/2))$ the exterior maximum is one.
Restoring the entries changes the test by at most
$P_* exp(-n^(M/2))$ on the disk. This follows
directly from $s_i=t$ and the uniform analytic
unit $s_j/t$ on the graph, which does not change
when restoring $D$. In the other case use the
pole comparison on page three. Thus (2) follows
in every nonreal chart, uniformly in the direction.

== Four interpolation points

Write $(U,V)$ for the two affine coordinates on
$Y=PP^1 times PP^1$ over $CC$. Prescribe four
real negative slopes $l_(a b)$ at $(a,b)$ for
$a,b=0,1$. Omit superscripts in this calculation.
At each point use the coordinates
$
                x=U-a, quad y=V-b-l_(a b) x.
$
A weighted jet of order $N$ means the coefficients
of $x^p y^q$ for $2p+5q<=N$.

*Lemma.* Suppose the four slopes satisfy
(27), (29). Take
$
                k=301, quad s=5k-1=1504 .
$
Then the map on polynomials of degree at most
$s-1$ in each variable assigning the four weighted
jets of order $2s$ is onto. It has a right inverse
of norm $H^(O(1))$ in the coefficient maximum
norms, with an absolute power.

#pagebreak()
= Four blowups

At each of the four points blow up successively
at the origins of
$
                (x,y), quad (x,y/x), quad
                (x,y/x^2), quad (t,x/t)
                quad "where" t=y/x^2 .
$
Write $pi:X arrow.r Y$ for the resulting morphism.
On $X$ use $E_1,...,E_4$ for the total transforms
of the four exceptional divisors over any one
point. These have intersection matrix $-I$, with
zero cross terms between points. The strict
exceptional curves there have classes
$
          E_1-E_2, quad E_2-E_3-E_4, quad E_3-E_4, quad E_4 .
$
Indeed the fourth center is on both the second
and third exceptional curves. The last divisor
reads the weighted order $2p+5q$. In the final
chart $x=t^2 v$, $y=t^5 v^2$, terms with equal
weight and distinct $(p,q)$ have distinct powers
of $v$.

Let $J=pi^* cal(O)(1,1)$ in divisor notation and
set
$
       D_0=5J-sum_("points")(2 E_1+2 E_2+E_3+E_4).
$
Consider the strict transform $C'$ of an irreducible
curve $C$ of bidegree $(a',b')$ and write
$h=a'+b'$. At each corner take its multiplicities
$m,n',p,q$ at the four successive centers. By
intersection with the exceptional curves,
$
          n'<=m, quad p+q<=n', quad q<=p .
$
Thus
$
      D_0 dot C'=5h-sum (2m+2n'+p+q)>=5h-5sum m .             quad (30)
$
For a coordinate line through corners the left
side is one since the slopes are nonzero and finite.
For every other curve $sum m<=2 min(a',b')<=h$
by intersecting the two lines in either direction.

#pagebreak()
= The equality case

We show strict positivity in (30). Otherwise,
for a curve other than the indicated lines, the
bidegrees are equal, and each corner satisfies
$
                    m=n'=p+q.
$
Every branch at a meeting has tangent slope
$l_(a b)$ with zero quadratic term. To see this,
the same multiplicity inequalities hold branch
by branch. Equality $n'=m$ forces the stated
tangent and order of $y$ at least $2m$ when
$x$ has order $m$ on the branch. Equality $p+q=m$
gives $p>=m/2$. Since $p$ is the multiplicity in
$(x,y/x^2)$, this gives order of $y$ at least
$5m/2$. It covers also $y$ identically zero.

The restrictions to the four coordinate lines
have all intersections at the corners by equality
in the intersection bounds. Thus the multiplicities
have the form
$
            (m_(a b))=mat(M,P;P,M), quad M+P>0.
$
Let $f$ be an affine equation of $C$. Along $U=a$
we have
$
        frac(f_U,f)=C_a-sum_b frac(m_(a b) l_(a b),V-b).
$
Indeed the principal parts come from the local
factors $V-b-l_(a b) (U-a)+O(abs(U-a)^(5/2))$
on Puiseux branches, counted with all determinations.
The restriction of $f$ has full degree in $V$
by the multiplicities, so the remaining term
is constant. Along $V=b$ likewise
$
        frac(f_V,f)=D_b-sum_a frac(m_(a b),l_(a b)(U-a)).
$
These constants are local notation only. The sums
in the two equations range over zero and one.

#pagebreak()
= Comparing the regular parts

At $(a,b)$ compare the constant terms of
$f_V/f$ on the two lines after removing poles.
They agree. Indeed in the local factorization
from page thirty-five, the logarithmic derivative
of the unit has the same value from either line.
The local branches on $U=a$ give only the pole.
On $V=b$ each gives
$
        -frac(1,l_(a b)(U-a))+O(abs(U-a)^(1/2))
$
by the zero quadratic coefficient. At a corner
away from $C$ this is simply the comparison of
regular values.

Use the equation for $f_V/f$ on $V=b$ and the
logarithmic derivative of the restriction on
$U=a$. This gives
$
 D_b-frac(m_(1-a,b),l_(1-a,b)(2a-1))=
                          frac(m_(a,1-b),2b-1).
$
Subtract the value at $a=1$ from that at $a=0$
to obtain
$
                  sum_a m_(a b)/l_(a b)= M-P .
$
Interchanging coordinates gives the same identity
with slopes replacing reciprocals and summation
over $b$. Consequently
$
       sum_(a,b) m_(a b) (l_(a b)+1/l_(a b))=4(M-P).
$
As every slope is negative, the left side is
at most $-4(M+P)$. Thus $M=0$, and both
antidiagonal slopes must equal $-1$. This
contradicts (29).

This exceptional value is genuine for the lemma.
On the line $U+V=1$ the two jets would in
particular prescribe coefficients through order
$s$ at both points. The restriction has degree
at most $2s-2$, so arbitrary prescriptions would
be impossible.

#pagebreak()
= Effective positivity

For every strict transform in (30),
$
                     D_0 dot C'>=h/20 .                       quad (31)
$
For $h<12$ this follows from integrality and strict
positivity. Otherwise adjunction on the blowups
and nonnegativity of the geometric genus give
$
  sum(m^2+n'^2+p^2+q^2)
     &<=2(a'-1)(b'-1)+sum(m+n'+p+q) \
     &<=h^2/2+h+2 .
$
Here $m+n'+p+q<=3m$. Cauchy–Schwarz bounds
the subtracted sum in (30) by
$sqrt(40(h^2/2+h+2))<4.95h$ for $h>=12$.

Take the integral divisor
$
    L=k D_0 - sum_("points")(6 E_1+4 E_2+2 E_3+E_4).
$
It has positive intersection with every strict
transform by (31), since the extra cost is at
most $13 sum m<=13h$ except on the coordinate
lines. On those lines $L dot C'=k-12>0$.
On the four strict exceptional curves the degrees
are $2,1,1,k+1$ respectively. Also
$
  L^2=50k^2-4((2k+6)^2+(2k+4)^2+(k+2)^2+(k+1)^2)>0 .
$
Thus $L$ is nef and big. By Kawamata–Viehweg
vanishing on this smooth complex projective
surface (#kvan with zero boundary),
$
                         H^1(X,K_X+L)=0 .
$
In these classes $K_X=-2J+sum_("points") sum_i E_i$,
using total transforms throughout. This choice of
$L$ gives a little more vanishing at the centers
than is required for the lemma.

#pagebreak()
= The size of a right inverse

Write
$
 K_X+L=(s-1)J-T, \
 T=sum_("points") ((2k+5) E_1+(2k+3) E_2+(k+1) E_3+k E_4).
$
Push $cal(O)_(X)(-T)$ down to an ideal $cal(I)$ on
$Y$. It is an ideal since $pi_* cal(O)_X=cal(O)_Y$,
and is trivial away from the four points.
By the projection formula and the degree-one
injection in the Leray sequence, vanishing on
page thirty-seven implies
$
             H^1(Y,cal(I)(s-1,s-1))=0.
$
Sections of bidegree $(s-1,s-1)$ therefore
give arbitrary data modulo $cal(I)$ at the
four points. Along the last exceptional divisor
the four total transforms have coefficients
$2,2,1,1$, so $T$ has coefficient at least
$10k>2s$ there. Thus $cal(I)$ is contained in
the ideal of zero weighted jets of order $2s$.
This proves surjectivity as stated.

Finally the jet map has fixed size and polynomial
entries in the four slopes. Its smallest singular
value has a positive minimum over the compact
negative-slope set with bounds (27), (29) for
each $H>=2$. This minimum is semialgebraic as
a function of $H$ by real quantifier elimination,
so is at least $H^(-C')$ for an absolute $C'$.
For instance on the final interval its graph
lies on a nonzero polynomial, by a semialgebraic
description and empty interior. Factor out powers
of the value variable, then apply a root bound
to the reciprocal. On bounded intervals the
nested compact sets give the same conclusion
after increasing $C'$. This proves the norm
estimate for a right inverse and the lemma.
#pagebreak()
= Local coordinates for two pairs

Return to Theorem 3, with (26)–(29). Use (15)
and the moving parameters of pages thirteen and
fourteen. For $i<j$ and a corner $(a,b)$ abbreviate
$
          A=u_(i a), quad B=u_(j b), quad g=B-A
$
only in this calculation. Put
$
 R_(i a)=R(u_(i a)), quad
 z_i=R_(i 0)/R_(i 1), quad T_i=R_(i 0)-R_(i 1), \
           U=frac(z_i,z_i-1)=frac(R_(i 0),T_i),
      quad V=frac(z_j,z_j-1)=frac(R_(j 0),T_j).
$
We use these coordinates as germs at
$R(v)=(v-A)(v-B)$, including the cases of a
ratio with value infinity. Let $x=U-a$, $y=V-b$.
Then
$
                 R_(i a)=x T_i, quad R_(j b)=y T_j .          quad (32)
$
At the center the differences $T_i,T_j$ are
$h_(i)(g+O(rho))$ and $h_(j)(-g+O(rho))$ respectively.
They have inverse polynomial lower bounds by
the level gaps and (26).

Equations (32) give analytic inverse coordinates
on an absolute small polydisk. In fact each $T_i$
differs from its center value by exactly
$
                    -h_i frac(R_(j b)-R_(i a),g)
$
by monic interpolation, and likewise for $j$.
So the linear system for the two evaluations
is invertible there, with right side $O(rho abs(g))$
and inverse of bounded norm. The relative changes
of both $T_i,T_j$ from the centers are $O(H^(-C))$,
by (26). Throughout this polydisk each other
$z_l$ is $1+O(H^(-C))$, by the interpolation
estimate of page seven.

#pagebreak()
= The curved jets

Let $c$ denote the slope from level $i a$ to
$j b$, namely $alpha_(j b)/alpha_(i a)$ before
parameter changes. Use the moved slope $tilde(c)$
of page fourteen. In (32) the condition
$R_(j b)=tilde(c) R_(i a)$ reads
$
                      y=x J(x,y), quad J=tilde(c) T_i/T_j .
$
By the preceding estimates $J$ differs from
$l_(a b)^(i j)$ by $H^(O(1)-C)$ on the small
polydisk, including any fixed number of Taylor
coefficients. Here take sufficiently small inverse
polynomial input disks so the relative changes of
all strength slopes cost at most $H^(-C)$.
This is possible since $H^C<=n^(O(A))$ by (26)
and the signed gaps.

Use the coordinates
$
 X_*=x, quad Y_*=y-J_0 x-J_1 x^2 , \
 J_0=J(0,0), quad J_1=J_(x)(0,0)+J_0 J_(y)(0,0).
$
Thus $abs(J_0-l_(a b)^(i j))+abs(J_1)<=H^(O(1)-C)$.
On the band of page fifteen in the corresponding
real chart we have, by (16),
$
            abs(X_*)<=P_* d, quad abs(Y_*)<=P_* d^(5/2).       quad (33)
$
Indeed $x,y=O(P_* d)$ by (32), and
$y=x J(x,y)+O(P_* d^(5/2))$. Substitute once
to obtain $y=J_0 x+O(P_* d^2)$, then expand
again through degree two to get (33).

This uses the extra half order in (16). A merely
linear change to the two coordinates would
usually leave a quadratic term in the second.

#pagebreak()
= One polynomial for all pairs

Keep the even integer $s$ from the lemma.
Use the polynomial
$
 P(z)=1+sum_i b_(i)^(*) (z_i-1)
           +sum_(i<j)(z_i-1)(z_j-1) B_(i j)(z_i,z_j).        quad (34)
$
Use the single terms only for opposite signs
within a pair. Each $b_i^*$ is a scalar and each
$B_(i j)$ has degree at most $s-1$ in each variable.
We impose the following linear conditions.

+ For each pair with opposite signs evaluate at the
  quadratic with its two levels as roots. Set
  $z_i=1/tilde(c)_i$, using the moved slope from
  its first level to its second, and take all
  other ratios at that quadratic. Require $P=0$.
+ For every $i<j$ and all four choices $a,b$
  require zero weighted jet of order $2s$ in
  $X_*,Y_*$ on
  $
               (U-1)^s (V-1)^s P(z).
  $
  Use the substitutions on pages thirty-nine and
  forty. The powers clear all possible poles.
  Use weights two and five as in the lemma.

First replace all inactive ratios by one in each
condition. In a single condition all but $z_i$
are inactive and in a four-corner calculation
all but $z_i,z_j$ are inactive. Also use the
original slopes in the single conditions and
the linear jets of the lemma at the corners.

The resulting map from the corrections in (34)
has a right inverse of norm $H^(O(1))$. Indeed
first solve the single conditions using (28).
Their effects in the other equations cost only
a fixed power of $H$ by (27). Subtract those
effects. Each remaining group of four jets now
uses just one $B_(i j)$.

#pagebreak()
= Solving after the changes

The cleared contribution of that polynomial is
$
   (U-1)^(s-1) (V-1)^(s-1)
       B_(i j)(frac(U,U-1),frac(V,V-1)).
$
This substitution is an invertible linear map on
the space of bidegrees at most $(s-1,s-1)$, with
a fixed inverse bound. Apply the lemma independently
for each two pairs. This proves the right inverse
assertion, including the triangular step for the
single conditions.

Restore all changes. In a single condition an
inactive ratio is $1+O(H^(-C))$ by (26) and the
two linear factors of the quadratic. At four
corners the corresponding estimate, including
coefficients through any fixed order, is on
page thirty-nine. Each correction involving an
inactive variable contains its difference from
one. Changes in clearing and taking the weighted
jets cost at most fixed powers of $H$ by page
forty. More explicitly, after clearing, Taylor
substitution uses polynomials of fixed degree in
$J_0,J_1$ and the finite jets of the inactive
ratios. The changes from the linear model are
bounded by $H^(O(1)-C)$. The single conditions
have the same bound on their changes.

There are $O(n^2)$ corrections and $H>=n$.
Hence the full operator perturbation in maximum
norms is $H^(O(1)-C)$ with absolute powers.
Choose $C$ sufficiently large. As on page ten
compose the fixed right inverse with the inverse
of a small perturbation of the identity.
The new inverse is holomorphic in the input
parameters on slightly enlarged disks. Apply
it to the negatives of the data from one.

We have therefore obtained a polynomial (34)
with all coefficients of size $H^(O(1))$, with
powers independent of $C$, and all stated jet
conditions exact. The dimension here grows with
the number of pairs, but the only semialgebraic
estimate used a fixed dimension.

#pagebreak()
= A bounded product of ratios

Use one expression for the whole paired array,
$
                cal(B)=frac(P(z),product_i z_i^(s/2)) .
$
In the inner region of page fourteen, the clipping
argument on page eighteen now gives
$
            sum_i abs(log abs(z_i))
                     <=O(log n)+2 lg^+(1/d).
$
Indeed the intervals of the pairs are disjoint by
(26), and at most two levels can occur below the
clipping threshold. Each such ratio costs at most
$lg^+(1/d)+O(log n)$ by the lower distance bound.
At physical positions all ratios are $1+O(H^(-C))$
by the logarithmic derivative bound on page
twelve. Thus (34) gives $abs(P(z))>=1/2$, and
the product denominator is bounded by two there.
Generally
$
                 abs(cal(B))<=P_* max(1,d^(-s)) .              quad (35)
$
This follows termwise since all powers of ratios
after division are in $[-s/2,s/2]$ and the total
number of terms is polynomial.

At a real chart of two different pairs, (33)
and the vanishing jet show that the cleared
polynomial has size at most $P_* d^(s+1/2)$.
Indeed all remaining monomials have weight at
least $2s+1$, and the tail past ordinary degree
$2s$ is bounded by a Cauchy estimate on a fixed
inverse polynomial disk. Such estimates hold
there by (32), the cleared expression and the
polynomial coefficient bounds, with the Taylor
change on page forty.

Division in $cal(B)$ now costs at most
$P_* d^(-s)$. For the incident pairs the new
denominator in the cleared expression is
$
              (U(U-1)V(V-1))^(s/2).
$
In each of the two coordinates exactly one
factor is small, of modulus at least $d/P_*$
by (32). The other pairs have product cost $P_*$
by clipping without any small levels. Thus
$abs(cal(B))<=P_* d^(1/2)$ here.

#pagebreak()
= Contacts within one pair

If the real chart uses both levels of one pair,
$z_i=1/tilde(c)_i+O(P_* d^(3/2))$ by (16). The
other ratios differ from their values at the
contact by $O(P_* d)$ with polynomial costs by
monic interpolation and the gaps. With opposite
signs use the single condition in (34). Then
$abs(cal(B))<=P_* d$, since the product of the
other ratios and its inverse cost only $P_*$.
For equal signs this reasoning still gives
$abs(cal(B))<=P_*$ without the gain.

To get the gain in that last case denote by
$r_(i a)$ the radical of the *positive node*
of level $i a$ in (15). Take the product
$
  J_*=product_(i " with equal signs")
     frac(abs(r_(i 1)/r_(i 0)-tilde(w)_i),1+abs(w_i)) ,
       quad w_i=-sqrt(c_i) .
$
Use the negative square root continued to the
moved slope in the numerator, and the original
value in the denominator. Take the parameter
radii small enough that
$abs(tilde(w)_i/w_i-1)<=1/n$. Each factor is
then at most
$
            (1+1/n) max(1,abs(r_(i 1)/r_(i 0))) .
$
On the original physical lift it is at least
$min(1,abs(r_(i 1)/r_(i 0)))$.

On the inner region the logarithmic variation
of the radical moduli on the disjoint intervals
has the same estimate as on page forty-three
up to fixed constants. Indeed each square differs
from its level evaluation relatively by
$O(eta/tau_-)$, negligible even summed over the
list by taking $G$ large. At a physical solution
$d>=1/P_*$, giving $J_*>=1/P_*$ there. In general
we may use $J_*<=P_* max(1,d^(-2))$.

#pagebreak()
= All the contact estimates

At a contact within an equal-sign pair the real
cube root is $w_i<0$. The ratio in $J_*$ is its
moved value to $O(P_* d^(3/2))$ by page fifteen,
including the error in replacing the two site
radicals by level radicals since
$eta/tau_-<=tau_-^(3/2)$ for large enough $G$.
Every other factor costs just a polynomial in
total by the variation estimate on the exterior.
Thus $J_*<=P_* d^(3/2)$ here. At an opposite-sign
pair $J_*<=P_*$ by the same exterior estimate.

Let $E$ be the extra levels of Theorem 3. Use
in place of the multiplier on page eighteen
$
     Z=abs(cal(B))^32 J_*^4
          product_(l in E) abs(Q(a_l)/R_0)^(100s).
$
The required physical bound $Z>=1/P_*$ follows
from pages forty-three and forty-four and the
distance margin since $abs(E)<=K$. Also
$Z<=P_* max(1,d^(-C_5))$ by (35) and $R_0>=d S$.

At a small quartet with two complete levels and
real $w$ the extra denominators cost at most
$P_* d^(-400s K/n)$ by page fourteen. Before this
loss, the powers gained in the four cases are
at least
$
  cases(
    16-8 & "two different pairs",
    32 & "one pair with opposite signs",
    6 & "one pair with equal signs",
    100s-32s-8 & "an extra level present".
  )
$
The final case uses (35) and one small numerator.
Thus $Z<=P_* d^4$ at every such chart for large
$n$. The power $s$ here is fixed, so the polynomial
bounds throughout can still be fixed before
choosing the inner cutoff powers. All ratios
use nonzero denominators, and the new products
have subharmonic logarithms on solution disks.
#pagebreak()
= Polynomial cost for a fixed gap

Use $L=1$ on pages nineteen through twenty-seven,
unrelated to the divisor notation on page
thirty-seven. Use the complete graph, with (2)
verified on every remaining chart by pages
thirty-two and thirty-three. The bounds on page
forty-five give the inner test, with the smooth
cutoff only on nonreal charts. Thus the isolation
argument on page twenty-five applies unchanged.

We detail the sharper costs for counting. In (22)
with $L=1$ the threshold is $Y_0>=n^(-C'/delta)$.
At a fixed position above its distance cutoff,
$
                   sum_"signs" Y_0^2<=P_* .
$
Indeed the relative signs on the cycle are
independent except for one product constraint,
at a factor two in the bound. On each independent
edge $T arrow.r T'$ the mean square is
$
           frac(1+abs(Q(T)/Q(T')),4)
              <=frac(1,2) max(1,abs(Q(T)/Q(T'))) .
$
The halvings cancel the number of signs. The
other factors cost a polynomial by integrating
modulus thresholds. Thus the sign sum of (22)
is $n^(O(1/delta))$.

For charts in (24), the argument at the end of
page twenty-three discards only a fixed number
of factors, leaving a bounded number of paths
and a contact product at least $1/P_*$.
Use the same mean square estimate on these
paths, with independent relative signs and an
extra factor two per component. Thus only a
polynomial number of charts are needed even
across the full parameter range. The cost of
(25) is polynomial. The area estimate on page
twenty-seven now gives $n^(O(1/delta))$ as
claimed. There is just one weight and no list of
adaptive deletions in this proof.

#pagebreak()
= Examples for the full graph

Here is a family where the exponent constants
can all be fixed before taking $n$ large. Take
$n=4r$ and $r$ pairs of levels. With $C$ as in
(26) choose an integer $D_*>2C+10$ and put
$
       u_(i 0)=frac(1,4)+frac(i,4r), quad
           u_(i 1)=u_(i 0)+n^(-D_*), quad i=1,...,r .
$
Allow independent perturbations of all levels by
at most $n^(-2D_*)$. Choose odd strengths by
$
             abs(A_(i 0))=1/16, quad
             abs(A_(i 1))=2^(3/2)/16.
$
Either sign at every level is allowed. Thus all
$c_i=2$ and all slope moduli in (27) are between
$1/3$ and three for large $n$. With $H=n$ all
the tests (26)–(29) hold. As on page twenty-nine,
independent uniform perturbations give some choice
with all unintended quartet sums above
$n^(-2D_*-8)$. The signed gaps and strength
bounds hold with $A=D_*+3$, and take $B=2D_*+8$
and $delta=1$.

For any such geometry and odd strengths the
conclusion holds for all the normalized even
directions at once, including a real cube root
of $A_l$ at every level divided by the maximum
modulus. For this particular direction all
$D_l^3/A_l$ are identical and all real charts
have zero pole coefficient on page three.

== What remains

Theorem 3 does not require the second list of
a different cluster in Theorem 2. It still
requires very close pairs of levels and retains
the finite obstructions (28), (29). The example
of the antidiagonal after (30) is an obstruction
to arbitrary interpolation in the linear model.
It gives no lower bound for the Coulomb count.
Unrestricted arrays and larger amplitudes remain
outside this proof.
