#set document(title: "Two changes of sign on the twisted cubic")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let nest = link("maxwell-nested-cubic.typ")[the nested arc argument]
#let shrink = link("maxwell-shrinking-cubic.typ")[the shrinking arc argument]
#let ext = link("maxwell-cubic-exterior.typ")[the exterior argument]
#let line = link("maxwell-meridian-pencil.typ")[the meridian formula]
#let sgn = math.op("sgn")
#let ii = math.upright("i")
#let cc = math.bb("C")

= Two changes of sign on a short spatial arc

Write $p(t)=(t,t^2,t^3)$. Take $n>=2$ sites at
$-K<=t_1<dots<t_n<=K$ with real strengths satisfying
$
         eta <= abs(q_i) <= 1, quad eta>0 .
$
By common rescaling this includes all lists with ratio of
smallest to largest magnitude at least $eta$. Write $d$ for the
number of changes of sign in parameter order. An equilibrium
is a real zero off the sites of
$
           sum_i q_i frac(x-p(t_i),norm(x-p(t_i))^3).
$

*Theorem.* If $d<=2$, then for $t_n-t_1$ sufficiently small
in terms of $n,K,eta$ alone there are at most
$
                           11 thin 000(n-1)
$
equilibria. If $d<=1$, all equilibria are regular and their
number is exactly
$
        cases(n-1 &"if " sum_i q_i!=0, n-2 &"if " sum_i q_i=0).
$
In particular the first assertion applies to any list of
unit magnitudes with at most two changes of sign.

There is no restriction on the spacing of sites or on the net
charge in any block. This addresses a limitation of #nest for
small $d$. Cancellations can produce roots strictly between
the geometric scales of the array. We account for them by
balancing up to six powers of a variable radius.

The threshold in the theorem is qualitative. All new results
in this note are paper arguments.

#pagebreak()
= Outline of the proof

Organize a degenerating sequence by its tree of consecutive
clusters. At a split, merge the children to charges on a line.
If any of these charges survive, the limiting meridian count
applies. Even if a whole equilibrium circle occurs, a transverse
equation leaves at most two possible angles.

A new analysis is required in two situations.

+ All the children vanish after merging. Each uses up at least
  one change of sign, so there can be only two children.
+ A root approaches a cancelling child, but stays far away in
  units of that child's width. In the units of the root there is
  just one nearby group.

We will obtain a nonconstant limiting potential in each such
chart. The near groups give multipoles on one or two axial nodes.
The far labels contribute a harmonic polynomial of degree at
most three and possibly a transverse bias. A separate complex
finiteness result gives a uniform degree bound for the relevant
meridian problems. We begin with this result since the bias need
not be zero and a winding formula for unshifted fields would
not suffice.

When the transverse bias is zero we will still need the
angular equation. A second sign calculation controls that
equation even if the scale used to normalize it is quite
different from the scale of the field.

Finally we revisit one sign change. Each cancelling proper
block gives two regular roots at intermediate distances. They
pay exactly for the two units missing from the limiting line
counts at successive splits.

#pagebreak()
= Shifted meridian fields

Use axial coordinate $Z$ and signed radial coordinate $Y$.
A zonal polynomial here means a real polynomial in $Z,Y^2$
whose extension by replacing $Y^2$ with $Y^2+W^2$ is harmonic.
Consider
$
 V=P(Z,Y)+b Y + sum_(i=1)^m sum_(l=0)^(k_i)
      c_(i l) partial_Z^l (((Z-a_i)^2+Y^2)^(-1/2)),
$
where $P$ is zonal of degree at most $D$, $b$ is real, the real
$a_i$ are distinct and $c_(i l)$ are real with $c_(i k_i)!=0$.
Assume $V$ is nonconstant. Either the positive branch or any
consistent signs may be used for the radicals off their zeros.

*Meridian lemma.* The two gradient equations have only finitely
many complex solutions off the distance divisors, including
the choices of radicals. With local complex multiplicities
their number is at most
$
             2^m (D+sum_i (2 k_i+3))^2 . quad (1)
$
In particular there are at most $676$ for at most two poles,
each of order $k_i<=1$, with $D<=3$. The same bound works for
one pole of order at most two.

To see the degree bound once finiteness holds, adjoin the
$m$ square roots by quadratic equations. An order $l+1$
derivative has a polynomial numerator of degree at most $l+1$
over the corresponding radius to power $2l+3$. Clear the
common product of powers $2k_i+3$. Both remaining rows have
degree at most the quantity in parentheses. Apply ordinary
Bézout to the isolated zeros. Equivalently perturb to simple
zeros locally before applying the degree bound. The radical
equations have invertible derivative in the auxiliary variables.

#pagebreak()
= No curves through a multipole

Put
$
         z=Z+ii Y, quad w=Z-ii Y .
$
Suppose first $m>=1$. Infinitely many lifted solutions give
infinitely many values of at least one coordinate, say $z$.
The projection to this coordinate is constructible by
#link("https://stacks.math.columbia.edu/tag/054K")[Chevalley's theorem], using the polynomial system with the
nonvanishing radii. Thus it is cofinite. Take solutions with
$z -> a_i$ for one pole and take a limit of $w$ in the Riemann
sphere. We will contradict $V_z=V_w=0$ in each case. Interchange
the two coordinates if needed.

The order $l$ pole term, up to a constant, is
$
   (partial_z+partial_w)^l
     ((z-a_i)^(-1/2) (w-a_i)^(-1/2)).
$
All coefficients in the expansion are nonzero. Write $u=z-a_i$,
$v=w-a_i$. If $w$ stays bounded away from the poles and infinity,
the $z$ derivative at label $i$ has magnitude comparable to
$abs(u)^(-k_i-3/2)$, since the leading term differentiates
the first factor each time. All other contributions stay
bounded.

If $w -> a_j$, $j!=i$, the $z$ derivative at $i$ still diverges
at that rate and its $w$ derivative is smaller by a factor
$O(abs(u))$. At $j$ the $w$ derivative diverges and the $z$
derivative is smaller by a factor $O(abs(w-a_j))$. Dividing
both equations by the larger of the two dominant magnitudes
makes cancellation impossible.

If $w -> a_i$ and $abs(u/v)->0$, the top term in the $z$
derivative again dominates by the explicit powers. The
opposite extreme is symmetric. It remains to check comparable
orders at the same pole and escape in the second variable.

#pagebreak()
= Comparable orders and infinity

For $abs(u) asymp abs(v)->0$, the highest pole term has
homogeneous degree $-k_i-1$. Its two derivatives have no common
nonzero zero away from the two null lines. Indeed the term is
a nonzero multiple of the regular zonal solid harmonic of degree
$k_i$ centered at the pole, divided by the radius to power
$2k_i+1$. This follows at once by Taylor expansion of a translated
inverse radius. By Euler a common zero of the derivatives would
annihilate the term itself and hence the numerator together
with its derivatives. For degree zero the numerator is nonzero.
In positive degree this is impossible by the polynomial
calculation on page fourteen of #shrink. Scaling and compactness
now give dominance of the top pair of derivatives.

Finally if $w -> infinity$, the $z$ derivative at $i$ has
magnitude comparable to
$
             abs(u)^(-k_i-3/2) abs(w)^(-1/2) ,
$
and its $w$ derivative is smaller by $O(abs(u/w))$. The other
pole derivatives are $O(abs(w)^(-1/2))$. If $P+b Y$ is constant
this rules out cancellation in the $z$ derivative. Otherwise
its two derivatives have comparable nonzero leading magnitudes.
Indeed in degree $j>=2$ the top part is a nonzero multiple of
$
       [s^j](1-z s)^(-1/2)(1-w s)^(-1/2)
$
by the zonal recurrence, so both derivatives have order
$abs(w)^(j-1)$ for bounded $z$. In degree one use the real
linear coefficients in $Z,Y$. The two derivative equations
therefore cannot both hold.

If $m=0$, a nonconstant affine function has no critical point.
In higher degree the top zonal gradient has no nonzero common
zero over $cc$ by the same polynomial calculation, so the two
derivatives have finite intersection. This proves the lemma.

#pagebreak()
= The tree and the exterior

Take any sequence with $delta=(t_n-t_1)/2 ->0$. Keep $n,K,eta$
fixed, take fixed signs and pass to subsequences with all
strengths converging. Build the tree of consecutive blocks
on page three of #nest. Namely at a nonsingleton block use
its parameter midpoint $a$ and half-width $r$, passing to
limits of $(t_i-a)/r$ there. The classes of equal limits are
its children. There are at least two. All other sites have
$abs(t_i-a)/r -> infinity$. All centers may be assumed to converge.

Call a block neutral when its limiting sum of strengths is
zero. Such a block contains both signs since every limiting
strength is nonzero. In particular singletons are never
neutral. We say a split is active if at least one child is
not neutral.

Along a subsequence, at most $(2d+1)^3<=125$ equilibria have
distance at least $C delta$ from the spatial center of the top
block, for some fixed $C$. This holds even if every child
there is neutral. Indeed use #ext in the absence of any weak
labels. To clarify the normalization, take the moments
$
             mu_j=sum_i q_i ((t_i-a)/delta)^j
$
at the top center, and divide the strengths by
$M=max_(j<=d) abs(mu_j)>0$. Page two of that argument gives
$abs(mu_j)/M<=C_d (1+j)^d$ for every $j$, by a sign polynomial
with one root in each change gap. The boundary proof on pages
three and four of #shrink applies to these normalized moments.
The tail bound after rescaling there follows by summing
$C_d (1+j)^d (4 sigma)^j$ for $j>d$. No individual charge error
or weak term occurs. Thus no lower bound on $M$ is needed.

#pagebreak()
= Locating the interior roots

Take a sequence of roots within the top distance bound. At each
visited block the distance to $p(a)$ is bounded in its units $r$.
Take a subsequential limit of the scaled position.
If the limit is off the child sites we count the root in
this split. Otherwise its distance to the indicated child center
is of smaller order than $r$.

If this distance stays bounded in the child's units, descend
to the child. If instead it tends to infinity in those units,
the child must be neutral. Otherwise its net charge gives a
dominant monopole, while all the other terms are $O(r^(-2))$
with the constant allowed to depend on the sequence of arrays.
For the same reason an approach to a singleton in this way
is impossible. Thus the other possibility is precisely a gap
at a proper neutral block. Using $a,r$ for *that* block and
$R$ for the parent half-width, put
$
          h=norm(x-p(a))/norm(p'(a)).
$
In a gap we have
$
                         r/h->0, quad h/R->0 . quad (2)
$

We use scale $h=r$ at a split. In a gap we will first use the
scale just defined and then replace it with a comparable one
determined by the array. At either scale call the labels in
the block near and the others far. The near parameters
$w_i=(t_i-a)/h$ have finite limits. The far labels satisfy
$abs(w_i)->infinity$. At a split the near groups with a common
limit are the children. In a gap there is a single near group
at limiting parameter zero.

All subsequence arguments can be made for any fixed finite
number of chosen roots simultaneously. We will apply them
to one more than the asserted bound if it fails.

#pagebreak()
= Coordinates and the transverse equation

At the present center divide all lengths by $h norm(p'(a))$.
Use orthonormal coordinates with first axis along the tangent
and second along the transverse acceleration. Write
$X=(Z,Y,W)$ for the scaled position and $e=(1,0,0)$.
The scaled sites are
$
            v(w)=w e + h w^2 c + h^2 w^3 b ,
$
with $c=(c_1,c_2,0)$, $c_2$ uniformly positive and $b,c$
bounded. These vectors are formed from the quadratic and
cubic coefficients of $p(a+t)$ divided by $norm(p'(a))$.
Take limits of both. The transverse acceleration is nonzero
since $p',p''$ are independent.

With $f(X)=X/norm(X)^3$ put
$
      F=sum_i q_i f(X-v(w_i)), quad
      M_j=sum_i frac(q_i w_i^j,norm(X-v(w_i))^3).
$
Then
$
 F=X M_0-e M_1-h c M_2-h^2 b M_3 .
$
At every root use also
$
          (c_2 M_2+h b_2 M_3) W - h b_3 M_3 Y=0 . quad (3)
$
This follows by eliminating $M_0$ from the transverse equations
and dividing by $h$.

All local estimates in $X$ off limiting near sites hold also
on sufficiently small fixed complex neighborhoods of the real
points under consideration. In expressions using norms take the
analytic powers of the bilinear squared distance that agree with
the positive branch. For far sites first divide the squared
distance by $w_i^2$ and restore $abs(w_i)$ for the radius.

#pagebreak()
= What a meridian bound counts

We spell out a rule for the arguments below. Suppose a
normalization of $F$ converges locally to
$
              (B(Z,Y^2+W^2),Y A+b_*, W A),
$
where $A$ also depends on $Z,Y^2+W^2$ and $b_*$ is constant.
If $b_*!=0$ then $A!=0$ and $W=0$ at a limiting zero.
The same conclusion $W=0$ holds when $A!=0$ for any bias.
When $A=0$ we will show that a normalization of (3) has limiting
equation $J(X) W=0$ with $J(X)!=0$ there.

Thus every limiting root has $W=0$. Near that point take the
first two normalized components of $F$ together with its third
if $A!=0$, or with the normalized (3) otherwise. In the limit
these equations have local degree equal to the multiplicity
of the two meridian equations in $Z,Y$ at $W=0$, by solving
the last equation. Sum over both signs of $Y$.

Indeed isolate each limiting zero in a small closed complex ball
with no boundary zero. Uniform convergence preserves the local
degree inside. The common zero set in that ball is compact
analytic, hence finite by the maximum principle, and each
complex zero has positive degree. This bounds the number of
distinct physical roots, including singular ones. It suffices
to use the rule at the finitely many limits of a finite selection.

This rule specifically addresses the case of a circle of
equilibria in the first limiting field. A meridian count alone
would not control how many spatial roots of the varying field
can approach such a circle.

#pagebreak()
= Active splits

At a split with $m$ children where at least one survives,
the field tends to the collinear field of the surviving children
with their merged strengths. Indeed the far fields vanish and
the near labels merge at the indicated positions. Also $M_j$
through order two converge to the corresponding merged
moments $m_j$. The third moments stay bounded since $n$ is
fixed. These assertions hold off every child position, even
if the corresponding merged strength vanishes.

If $m_0=0$ at a limiting zero then $m_1=0$. But $m_2!=0$,
since the signs of the merged strengths have at most two
changes. A polynomial of degree at most two matching these
signs gives a nonzero weighted sum against the positive inverse
cubed distances. Consequently (3) has the required limit with
$J=c_2 m_2$, using the limit of $c_2$.

The count on page nine is therefore at most
$
                            3(m-1). quad (4)
$
For clarity, at a meridian zero of order $j$ the local
multiplicity in the two coordinates is $j^2$ by page fourteen
of #shrink. The sum of orders including both signs of the radial
variable is at most $m-1$ by #line. Every order is at most
$d+1<=3$, as on page thirteen of #shrink. These facts prove (4).

When $d<=1$ no zero can have $m_0=0$ by the same sign argument
using degree one. The remaining zeros are axial with invertible
spatial derivative, since that derivative is the nonzero
multiple $m_0 (I-3e e^top)$. Page twenty-one below discusses
possible coincidences with a child that disappears.

#pagebreak()
= When all nearby groups cancel

It remains to analyze gaps and splits with no surviving child.
Every near group is then neutral and contains at least one
sign change. There are at most two such groups, and two can
occur only at a split.

We represent each group by its first few moments on functions
$phi(w)$ analytic in fixed neighborhoods of its limiting node,
uniformly bounded there. They can vary with the array.

- For a group with one change, choose $s$ between the two
  parameters at the change in $w$ coordinates. Put
  $
       mu=sum q_i, quad D=sum q_i (w_i-s)
  $
  within that group. Its contribution to $sum q_i phi(w_i)$ is
  $
               mu phi(s)+D phi'(s)+o(abs(D)).
  $
  Indeed $abs(D)=sum abs(q_i)abs(w_i-s)$ and the group's
  width tends to zero.
- A group with two changes can occur here only as the single
  group of a gap. Orient the signs by a common change so
  they are $+,-,+$. Choose $u,v$ between consecutive parameters
  at the two changes. Set
  $
    mu=sum q_i, quad D=sum q_i w_i, quad
    G=sum q_i (w_i-u)(w_i-v)>0 .
  $
  The contribution is
  $
   mu phi(0)+D phi'(0)+G frac(phi''(0),2)
                         +o(abs(mu)+abs(D)+G).
  $
  Indeed interpolate $phi$ linearly at $u,v$. The coefficients
  tend to the constant and linear Taylor coefficients at zero.
  The divided remainder after taking out $(w-u)(w-v)$ tends
  uniformly to $frac(phi''(0),2)$ at the nodes, by the analytic
  divided difference formula. Its weights have a common sign.

#pagebreak()
= The rows at infinity

For the far labels put
$
 x_i=1/w_i, quad y_i=h w_i, quad
 beta_i=q_i sgn(w_i)/w_i^2, quad
 A_j=sum_"far" beta_i x_i^j, quad T=A_(-1).
$
The letters $x_i,y_i$ here denote scalars. Both tend to zero.
For the field use
$
           F_"far"=sum_"far" beta_i
                        f(x_i X-e-y_i c-y_i^2 b).
$
For the moments use
$
  M_(j,"far")=sum_"far" beta_i x_i^(1-j) g(x_i,y_i), \
  g(x,y)=norm(x X-e-y c-y^2 b)^(-3) .
$
The two kernels are analytic at $(0,0)$, uniformly for the
$X$ under consideration.

Take $Gamma$ to be the largest of
$
 abs(mu), abs(D), G " when present, for every near group", \
 abs(A_0), abs(A_1), abs(A_2), h abs(T).
$
It is positive. Use one of the following sign conventions.

+ If the near groups use both changes, orient the charges
  as $+,-,+$. Every far strength is positive.
+ If they use just one and it is the only change, orient this
  near group as $-,+$. All the $beta_i$ are positive.
+ With one change in the near group and one outside, orient the
  near one as $-,+$. The second change occurs to one side
  at a cut $w_0$ satisfying $abs(w_0)->infinity$, $h w_0 ->0$.
  Every $beta_i$ has the sign of $1-w_i/w_0$. If the extra
  change is between a near and a far label, use half the far
  label's parameter $w_i$ for the cut. Otherwise take a midpoint.

#pagebreak()
= The far expansion

Write $L=I-3e e^top$, $P_(2)(X)=frac(D^2 f(-e)[X,X],2)$.
We claim that
$
  F_"far"=-A_0 e+A_1 L X+A_2 P_(2)(X)-h T L c+o(Gamma). quad (5)
$
Here $L X$ and $P_(2)(X)$ are gradients of the zonal polynomials
$
  -Z^2+(Y^2+W^2)/2, quad -Z^3+3Z(Y^2+W^2)/2.
$
We have also $M_(0,"far")=A_1+3 Z A_2+o(Gamma)$ by the
expansion of $g$ on page twelve. In particular the limiting
coefficient of the $W$ component in the normalized field
is the limit of $M_0/Gamma$.

In the first sign case,
$
      A_1=sum abs(beta_i x_i), quad h T=sum abs(beta_i y_i).
$
Thus (5) follows by Taylor expansion through the linear terms,
since $abs(A_2)=o(Gamma)$. We also have
$
       M_(2,"far")=T+o(T), quad h M_(3,"far")=o(T). quad (6)
$
These use positivity of $beta_i w_i$. When there are no far
labels the assertions just mean zero.

In the second sign case $A_0=sum abs(beta_i)$. Only the
constant term is needed. The far contribution to $M_0$ is
$o(Gamma)$, and that to $M_1$ is $A_0+o(Gamma)$.

The third case needs more care since reflected cancellations
can suppress both the constant and the linear axial response.
This is why (5) keeps the quadratic term.

#pagebreak()
= A sign test and its reciprocal

Work in the third case. Put
$
 C=sum abs(beta_i) abs(1-w_i/w_0)=A_0-T/w_0, \
 E=sum abs(beta_i) x_i^2 abs(1-w_i/w_0)=A_2-A_1/w_0 .
$
Use $r_*=max abs(x_i)$ and
$W_*=max(abs(w_0),max abs(w_i))$, over far labels.
Then $r_* ->0$, $h W_* ->0$ and $1/abs(w_0)<=2 r_*$.

For $j>=2$,
$
 abs(A_j-frac(A_(j-1),w_0))<= r_*^(j-2) E .
$
For $j>=1$ we have
$
 abs(A_(-j)-w_0 A_(1-j))<= abs(w_0) W_*^(j-1) C .
$
These are weighted sums against the positive terms defining
$E,C$, respectively. Hence for an absolute constant $C'$,
$
 abs(A_j) &<= C' 4^j r_*^(j-2) Gamma quad (j>=2), \
 abs(A_(-j)) &<= C' j W_*^(j-1) S quad (j>=1),
$
$
             S=abs(T)+abs(w_0 A_0), quad h S=O(Gamma).
$
For the second bound use $abs(w_0) C<=S$ and start at $A_(-1)$.

It follows that the sum against $beta_i$ of the terms in
the analytic expansion of any uniformly bounded kernel on a
fixed bidisk, except for $1,x,x^2,y$, is $o(Gamma)$.
Indeed $x_i y_i=h$ exactly. Thus mixed powers reduce to pure
powers with an extra factor of $h$. For the pure powers of $x$
from degree three on use $r_*->0$. For those of $y$ from degree
two on use $h W_* ->0$. The geometric coefficient bounds from
Cauchy's formula sum these estimates. This proves (5) and the
$M_0$ formula also in this case.

#pagebreak()
= The transverse rows in the third case

Two more estimates follow from the same recurrences.
$
       M_(2,"far")=T+O(Gamma)+o(S), \
       h M_(3,"far")=o(Gamma+S). quad (7)
$
Indeed summing $w_i g(x_i,y_i)$ against $beta_i$ gives
constant term $T$. Pure positive powers of $x_i$ in $g$
cost $O(Gamma)$ after the multiplication, and those of $y_i$
cost $O(h W_* S)$. For $h w_i^2 g$ the constant and all
pure powers of $y_i$ cost $O(h W_* S)$, the linear term in
$x_i$ costs $O(h S)$, and the remaining pure powers of $x_i$
cost $O(h Gamma)$. Again mixed powers reduce as on page
fourteen. The $O(h S)$ term is $o(Gamma+S)$.

Observe also that
$
 abs(A_1-A_0/w_0)<=r_* C, quad
 abs(A_2-A_1/w_0)<=r_*^2 C .
$
In particular if $C=O(Gamma)$, then
$
               A_1=o(Gamma), quad A_2=o(Gamma).
$
If also $h T=o(Gamma)$, Taylor expansion of the same kernel
$g$ gives
$
                     M_(1,"far")=A_0+o(Gamma).
$

One might try to use $Gamma$ to normalize every equation.
But $S/Gamma$ need not stay bounded. It will be important
to switch scales in (3) exactly when the third component
of the field alone is insufficient.

#pagebreak()
= The limiting field is nontrivial

Pass to limits of the finite list on page twelve divided by
$Gamma$, retaining signs. Apply the near expansions to the
force kernel on page eight and combine with (5). We obtain
a locally holomorphic limit of $F/Gamma$. It is the gradient
of an axisymmetric potential plus a constant transverse bias.
Its near part uses at most two nodes, each through a first
derivative in its position, or one node through a second
derivative. The far potential has degree at most three.

The limit is not identically zero. Some normalized coefficient
has modulus one. Any nonzero near coefficients give a genuine
pole by the highest derivative at the corresponding node.
Among the far terms the two homogeneous degrees one and two
of the field are distinct and nonzero. The constant vectors
$e,L c$ are independent since $c_2>0$ in the limit.

To apply page nine consider a limiting zero where the
coefficient $A=lim M_0/Gamma$ vanishes. The limiting bias must
then vanish, so
$
                         h T=o(Gamma).
$
In the second sign case on page twelve this kind of zero is
impossible. Indeed there is a single near group, and we
are in a gap with limiting near node zero. Its limiting first
moment $M_1/Gamma$ is
$
                lim frac(D,Gamma norm(X)^3)+lim frac(A_0,Gamma),
$
a sum of nonnegative numbers. This is the near expansion on
the test $w/norm(X-w e)^3$ plus the far constant. It must
be zero by the axial equation on page eight. Thus only the
near monopole could survive, which cannot give $A=0$.

#pagebreak()
= Detecting the angle in the first case

In the first sign case we have $T>=0$. If $T/Gamma -> infinity$,
use (3) divided by $T$. The near contributions to $M_2,M_3$
are $O(Gamma)$ by page eleven. By (6) the resulting limit
is $c_2 W$, as needed.

Otherwise pass to a finite limit of $T/Gamma$. Then
$A_0,A_1,A_2=o(Gamma)$ by their absolute bounds in terms of
$T$ and the inverse far distances. Thus at our limiting zero
the near terms alone give $M_0/Gamma,M_1/Gamma$ tending to
zero. We claim that the near contribution to $M_2/Gamma$ has
strictly positive limit.

Indeed for two groups let $u<v$ be the two limiting nodes.
In the near limit replace $w^2$ in the moment by $(w-u)(w-v)$,
using the first two vanishing moments. Thus the test function
is
$
             phi(w)=frac((w-u)(w-v),norm(X-w e)^3).
$
The normalized first derivative coefficients in the groups
have limits nonpositive at $u$, nonnegative at $v$. Both give
nonnegative terms, strictly positive for any nonzero coefficient.
If both vanished, only two monopoles would remain. Vanishing
of the first two moments would kill both, a contradiction.

With one group use $w^2$ itself, giving exactly the limiting
quadrupole coefficient $lim G/Gamma$ divided by $norm(X)^3$.
Again this must be positive, since otherwise the first two
vanishing moments kill the monopole and dipole at zero.
This proves the claim.

Adding the nonnegative limiting far contribution in (6) preserves
strict positivity. Divide (3) by $Gamma$. Its limiting coefficient
of $W$ is nonzero here and the other coefficient vanishes.

#pagebreak()
= Detecting the angle in the third case

We are again in a gap at a single near group, with limiting node
zero and nonnegative limiting dipole coefficient. At a limiting
zero with $A=0$ we claim
$
             abs(T)/Gamma -> infinity, quad S=O(abs(T)).
$
For the first assertion, otherwise pass to a subsequence with
$abs(T)=O(Gamma)$. Then $C=A_0-T/w_0=O(Gamma)$ and the
limit of $A_0/Gamma$ is nonnegative. The last estimates on
page fifteen show that the same contradiction as on page
sixteen applies. Indeed $A_1,A_2=o(Gamma)$ and the first
normalized moment is the sum of the nonnegative dipole and
far constant contributions.

For the second assertion suppose $abs(T)=o(abs(w_0 A_0))$
on a subsequence. Then $C$ is asymptotic to $A_0$, and in
particular $A_0>0$. Again $C=O(Gamma)$ gives the same
contradiction. This proves the claim.

We may therefore divide (3) by $T$. Using (7), the near bounds
on page eleven and $Gamma=o(abs(T))$ gives precisely $c_2 W$
in the limit.

This completes every case needed on page nine. By the meridian
lemma the count is at most $676$ at each split with no surviving
child. It is also at most $676$ in each gap *at one chosen
scale*, counting selected roots bounded away from zero and
infinity in those units. The next step bounds the number of
scales needed. There is no implicit lower bound on a residual
net charge in this argument.

#pagebreak()
= Fifteen possible scales in a gap

In (2), center at the fixed midpoint of the neutral block.
Choose cuts between consecutive labels at sign changes in the
original parameter, so their rescaled values are fixed by the
choice of $h$. In particular we can use the midpoint in each
such gap. The cut between a near and a far label then obeys
the same bounds as the half-parameter choice on page twelve,
with a harmless constant change.

Group the quantities defining $Gamma$ by their powers of $h$.
Their maximum at each power has the form $c_j h^j$ with $c_j$
depending on the array but independent of $h$. The possible
exponents and quantities are
$
 -2 &: G, quad -1 : abs(D), quad 0 : abs(mu), \
 2 &: abs(A_0), h abs(T), quad
 3 : abs(A_1), quad 4 : abs(A_2).
$
This follows immediately from $w_i=(t_i-a)/h$ and $x_i=1/w_i$.

At a root at least two distinct powers must be comparable to
$Gamma$ along a subsequence. Indeed otherwise the limiting
field on the real unit sphere has a single homogeneous order.
The near possibilities are a pure monopole, dipole or quadrupole,
with nowhere vanishing gradient there by the zonal calculation
on page five. The far possibilities are a nonzero constant
or the gradient of a nonconstant regular zonal homogeneous
polynomial, also nowhere zero there.

Thus after passing to a subsequence $h$ is comparable to one
of the at most fifteen scales
$
                  (c_i/c_j)^(1/(j-i)) quad (i<j, c_i c_j>0).
$
For each pair use that scale for the entire selection assigned
to it. It still satisfies (2), and all the assigned scaled roots
have finite nonzero limiting positions after subselection.

#pagebreak()
= Adding the counts

There are at most $n-1$ splits. Indeed if $m$ denotes the
number of children at each, the sum of $m-1$ over all splits
is $n-1$. There are at most $n-2$ proper nonsingleton blocks,
hence at most that many gaps to consider.

The argument with a finite selection can now be made explicit.
If the linear bound fails for arbitrarily short arcs, choose
$11 thin 000(n-1)+1$ distinct roots in each array. Take the
subsequences on pages six and seven for this finite list.
Keep the assignment of each root fixed, choosing the index
pair of page nineteen as well for each root in a gap.
For each of these finitely many assignments, take subsequences
for the normalized coefficients and the corresponding root
positions. Use page nine at all the finitely many resulting
meridian limits within each assignment.

For the exterior the bound is $125$. For all active splits
combined it is at most $3(n-1)$ by (4). For splits without a
surviving child and all the gap assignments together, pages
eighteen and nineteen give a bound of at most
$
                676 (n-1)+15 dot 676 (n-2).
$
This contradicts the size of the list. It proves the first
assertion, including uniformity of the threshold and finiteness
without any regularity assumption.

For $d<=1$ the additional structure yields an exact count.
We give it separately because both the apparent loss of
an equilibrium at a neutral split and the extra equilibria
strictly between geometric scales matter for that assertion.

#pagebreak()
= The exact count with at most one sign change

Assume $d<=1$ and again follow an arbitrary sequence of arcs
tending to zero. When both signs occur put the negative labels
first by a common change of sign. Pass to a subsequence on which
the full net charge is always zero, always positive, or always
negative.

Each split has at most one neutral child. Thus it is active.
If a child is neutral, it contains the change of sign. At
its limiting position the other children's limiting field
points strictly in the negative axial direction, since all
children to the left are negative and all to the right are
positive and at least one remains. No meridian equilibrium of
the active array is lost to an inactive site.

Write $l$ for the number of surviving children. There are
precisely
$
                   l-1-I
$
axial equilibria and no off-axis ones in the limiting array,
where $I=1$ when the present block is neutral and zero otherwise.
Indeed $m_0$ cannot vanish at a zero as observed on page ten.
The axial zeros are simple. Use #line at derivative order one,
where the order at infinity is zero for nonzero limiting net
and one for zero net. The latter follows from the strictly
positive limiting first moment about the sign change.

Each such zero gives exactly one nearby regular physical zero
for every sufficiently late array. This is local persistence
and uniqueness at an invertible derivative, using convergence
with first derivatives off the child positions. The neighborhoods
for different assignments can be taken disjoint. In particular
a descendant chart shrinks onto its child position in the
units of an ancestor, away from all the ancestor's chosen limiting
roots.

#pagebreak()
= The intermediate monopole and dipole

At a proper neutral block write $a,r,R$ as on page seven.
Set
$
    mu=sum_"near" q_i, quad D=sum_"near" q_i (t_i-a), \
    E=sum_"far" frac(q_i sgn(t_i-a),(t_i-a)^2).
$
Then $mu ->0$, $D asymp r$ and $E asymp R^(-2)$, both $D,E$
positive. Indeed centering $D$ at the sign change would give
a sum of absolute moments at least $2 eta r$ just from the
extreme labels. The change of center costs $o(r)$. Every term
in $E$ is positive. The closest exterior distance is comparable
to $R$ by the parent split.

For $h$ satisfying (2) the field in the scaled coordinates of
page eight satisfies
$
 F(X)= mu f(X)-frac(D,h) D_e f(X)-E h^2 e+o(P), \
                 P=abs(mu)+D/h+E h^2 . quad (8)
$
Here $D_e$ denotes directional differentiation along $e$.
Convergence with first derivatives holds on real compact subsets
away from zero. Taylor expansion on the near group has error
$O_(n)((r/h)^2)$ using bounded coefficients of the curve, and
the far terms have the common axial leading direction with
relative errors tending to zero as on pages twelve and thirteen.

The same formula with $E=0$ holds at the top neutral block for
$h/r->infinity$, even for unbounded $h$. The error from the
quadratic displacement of the sites in this case is $O_(n)(r^2/h)$,
still $o(D/h)$. If the top block is not neutral, there is no
root escaping in its units by the monopole estimate on page seven.

#pagebreak()
= Two directions and their radii

At $norm(X)=1$ the main vector in (8) is
$
                 (mu+3 Z D/h) X-(D/h+E h^2)e .
$
At an actual root the second coefficient is comparable to $P$,
since otherwise the monopole dominates. Therefore after passage
to a subsequence $X->sigma e$ with $sigma=plus.minus 1$, and
$
                  E h^2 - 2D/h=sigma mu+o(P). quad (9)
$
For a proper neutral block let $h_sigma$ be the unique positive
solution of
$
                E h_sigma^2 - 2D/h_sigma=sigma mu .
$
The left side increases strictly from negative infinity to
positive infinity. These radii satisfy (2). Indeed $h_sigma=O(r)$
would keep $2D/h_sigma$ away from zero while the other terms
vanish. Once $h_sigma/r->infinity$, the equation forces
$E h_sigma^2 ->0$, so $h_sigma/R->0$. Moreover (9) gives
$h/h_sigma->1$. A fixed relative change in $h$ would change
the left side by at least a fixed positive multiple of
$E h^2+D/h$.

Use $h_sigma$ in (8). The main vector vanishes at $sigma e$.
Its derivative there is
$
         (mu+3 sigma D/h_sigma)(I-3e e^top).
$
The magnitude of the scalar is $E h_sigma^2+D/h_sigma$,
comparable to $P$ at this radius. Dividing by $P$ and passing
to limits of the coefficients gives an invertible derivative.
Thus there is exactly one nearby regular root for each sign
for late arrays. The two are distinct by their opposite directions,
even if the two radii coincide. Equation (9) accounts for every
root sequence at the intermediate scale.

#pagebreak()
= Infinity and the exact sum

For a neutral top block use the last argument with $E=0$.
If $mu=0$ exactly, (9) is impossible. If $mu!=0$, then
$sigma=-sgn(mu)$ is necessary and
$
                         h_sigma=2D/abs(mu)
$
is of larger order than the top width. The same derivative
argument gives exactly one regular escaping root.

Let $b$ count proper neutral blocks and $t$ be one if the
top block is neutral in the limit, zero otherwise. The sum
over splits on page twenty-one is
$
                  n-1-b-(b+t).
$
Indeed a proper neutral block is once an omitted child and
once a split losing one at infinity. The intermediate roots
restore $2b$. The top contribution restores $t$ except when
the full net is exactly zero, in which case $t=1$.

The local branches just counted exhaust the physical roots
for late arrays. Otherwise take a sequence of additional
roots. If they escape in top units use the preceding infinity
analysis. All others fall, after subselection, into one of
the split or gap alternatives of page seven. In every case
the forced limit in the corresponding coordinates contradicts
local uniqueness. Different gap assignments are disjoint
by strict separation of scales or of limiting child positions.
All roots have invertible derivative.

The resulting count is $n-1$ or $n-2$ as claimed. Applying
this subsequence argument to any sequence violating the
second assertion for arbitrarily small widths proves the
uniform statement.

#pagebreak()
= What individual strength control prevents

With arbitrarily small charges a different limiting problem
appears even for positive arrays. Let $a_i$ be any fixed finite
list of distinct real positions and $Q_i>0$. Take $delta->0$
and $rho>0$ with $rho/delta^2->0$. Put small sources at
$p(rho a_i)$ of strengths $rho^2 Q_i/delta$. Put two more
at $p(-delta),p(delta)$ with strengths $1+c delta,1$,
respectively, for any fixed real $c$. All are positive eventually.

In the variable $x=rho X$, multiply the field by $delta$.
On compact sets away from the limiting interior sites it
converges with derivatives to
$
            sum_i Q_i f(X-a_i e)+ c e-2e_2,
           quad e_2=(0,1,0).
$
Indeed the outer forces at zero cancel in the first coordinate
apart from the strength correction. Each gives $-e_2+o(1)$
in the second component after rescaling, and dependence on
bounded $X$ costs $O(rho/delta^2)$. The interior assertion
follows by direct scaling.

Thus arbitrary finite regular selections at shifted collinear
targets persist in the positive shrinking problem. A common
rescaling of the target and the $Q_i$ and a rotation about
the axis give arbitrary nonzero transverse biases. The meridian
lemma proves finiteness of these shifted problems but its
quantitative bound is exponential in the number of interior
sites. The two-change argument avoids that cost because whenever
a bias survives, at most two nearby groups are needed.
Removing the lower bound on individual magnitudes would
require more than this particular reduction.
