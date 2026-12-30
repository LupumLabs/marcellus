#set document(title: "Walsh support at folded Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pr = link("maxwell-profile-resonance.typ")[resonance calculation]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let fp = link("maxwell-folded-potential.typ")[folded potential estimate]
#let op = math.op("ord")
#let deg = math.op("deg")

= Walsh support at folded contacts

In counting zeros of a signed Coulomb field, a
product of ratios of radicals can detect the
physical choice of signs. The price is a pole
when several distances become small together.
Consider multiplying by a rational expression
which vanishes at these contacts, taking advantage
of the directions in which they are approached.

We study one model of this interpolation problem,
suggested by opposite pairs on a parabola.
Directions known through order six already allow
a dimension count giving nonzero multipliers.
There are two limitations.

+ For a fixed power on the evaluations and a
  sufficiently small extra denominator degree, a
  nonzero multiplier satisfying the full contact test
  requires exponentially many different sign
  characters in its numerator.
+ Even with unrestricted sign dependence, all
  such multipliers can vanish at the same regular
  physical equilibrium. This can happen with
  inverse polynomial margins on the nodes and
  strengths and only reflected small quartets.

The first assertion concerns support in the
Walsh basis of functions of the signs. The second
is a geometric obstruction along a line of
quadratics. Both apply to a test that allows all
higher displacements after the specified initial
terms, with a precise finite variant below.

These are paper results about a proposed
sufficient condition. They give no obstruction to
a polynomial count by other methods. In particular
the actual stationary equations can supply much
more information about a contact.

#pagebreak()
= The homogeneous model

Take $m>=3$ distinct complex levels $u_i$, indexed
by a set $I$, and any finite set $E$ of additional
levels, all distinct. For a quadratic write
$
 Q(v)=h v^2+B v+D, quad R_i=Q(u_i), quad r_i^2=R_i
                                        quad (i in I union E).
$
A rescaling of the $r_i$ by $k$ rescales the
coefficients of $Q$ by $k^2$. Most calculations
use $h=1$. For two distinct $i,j$ in $I$ the
two lines $R_i=0$, $R_j=0$ in the projective
coefficient plane meet at the point
$
                  Q_(i j)(v)=(v-u_i)(v-u_j).
$
No third line contains that point.

Take integers $c>=1$, $a>=0$. Let $L$ be any
homogeneous polynomial of degree $a$ in the three
coefficients, nonzero at every $Q_(i j)$.
For instance one can take a product of powers of
$h$ and of evaluations at additional levels.
Consider
$
 M=frac(P,L product_(i in I) R_i^c), quad
 P=sum_S r_S P_(S)(h,B,D), quad r_S=product_(l in S) r_l .       quad (1)
$
Here $S$ ranges over even subsets of $I union E$
and $P_S$ is homogeneous of degree
$
                     c m+a-abs(S)/2 .
$
Negative degrees mean zero polynomials. This
is the reduced form of a homogeneous numerator
of degree $2(c m+a)$ when coefficients have
weight two and radicals weight one.

The Walsh support $cal(F)$ is the set of $S$ with
$P_S!=0$. Its size is well defined since for fixed
generic $Q$ the $r_S$ are distinct sign characters
times nonzero scalars. All sign choices are present.

#pagebreak()
= The directional test

For each pair in $I$ order its indices $i,j$ once.
Prescribe three nonzero complex values $w$ whose
squares are distinct. They may depend on the
pair. In the chart $h=1$ take
$
       r_i=t, quad r_j=w t+rho t^7, quad rho in CC.           quad (2)
$
This determines $Q$ by its two values. Choose
either sign of each exterior radical at $Q_(i j)$,
including the additional levels, and continue
analytically in $t$. Require
$
                         M=O(t)                               quad (3)
$
on every such arc. The constant may depend on
all the choices. Equivalently
$
                  op_t P>=4c+1 ,
$
since the other denominator factors are units.

In local coordinates $t=r_i$, $y=r_j-w r_i$ on
the cover, (3) asks the coefficients of
$t^p y^q$ in $P$ to vanish for
$
                        p+7q<=4c.                             quad (4)
$
Indeed the cover is smooth there, since the two
values of $Q$ give affine coordinates downstairs
and all other radicals are units. Substitute
$y=rho t^7$ and compare polynomials in $rho$.
Thus it suffices to use
$floor(4c/7)+1$ distinct values of $rho$. This
also shows (3) on any analytic arc with
$r_i=t$, $r_j=w t+O(t^7)$ and those exterior signs.

This is the full test. We first explain the
power seven and why the sign dependence matters.
Then we prove the support bound and give its
finite sign version.

#pagebreak()
= A source of the directions

For real $0<u_l<=1$ use sites $(T,T^2,0)$ at
$T=plus.minus a_l$, $a_l=sqrt(u_l)$, with strengths
$
          q_(l,plus.minus)=plus.minus b_l+sigma D_l,
              quad A_l=a_l b_l .
$
Here $sigma$ is a positive amplitude. In the monic
chart take $B=1-2Y$. Write $d_T$ for the actual
radical, to distinguish it from the folded one.
Thus
$
       d_T^2=Q(T^2)-2X T, quad V=sum_T q_T/d_T .
$
At physical positions $D=X^2+Y^2+Z^2$. For $Z!=0$
the transformation to $X,Y,D$ is regular and
the equations are stationarity of $V$ in these
three variables.

At a contact of two levels $i,j$ with $D_i=D_j=0$
and $A_i A_j!=0$, the choices in #pp are
$
          w^3=-A_j/A_i, quad
          R_i=t^2, quad R_j=t^2 (w^2+z), quad X=t^2 x .
$
Use the branches near $x=z=0$ with $d_T/t$
tending to $1,w$ on the two levels respectively.
On each exterior level the two radicals use the
same sign at the center.

Here is one case that leads to (2). With $U=t^2$,
$Z_*=t^2 z$, $B_*=X^2$, the expansion of $p=t V$
on page nine of the #pr is
$
 p=x L_(0)(z)+x^3 K(x^2,z)
        +t^3 x H(U,Z_*,B_*)+sigma t F(U,Z_*,B_*) .            quad (5)
$
All functions in (5) are analytic, $L_(0)(0)=0$ and
$L'_(0)(0)=3A_i/w^2!=0$. The last two terms come
from the exterior odd and even strengths.

#pagebreak()
= Scope of the test

Suppose $H(U,0,0)=O(U^2)$. This is one cancellation
of interest in the #pr. On the small graph given
by $p_x=p_z=0$ the invertible transverse Hessian
first gives $x,z=O(t^3)$. In $p_x$ we then have
$
 L_(0)(z)=O(x^2)+O(t^3 H)+O(t^3 B_*)+O(t^5 x) .
$
Since $H=O(t^4)+O(Z_*)+O(B_*)$, this gives
$z=O(t^6)$. Thus the *folded* radicals have
$r_i=t$ and $r_j=w t+O(t^7)$.

In particular (3) could suppress a pole on such
a graph. For example the product
$
 Y_0= product_(T arrow.r T') abs((1+d_T/d_(T'))/2)
$
on the cycle of signed nodes in increasing order
is at least one at positive physical lifts. At this
contact at most four edges enter a small radical,
each costing at most a constant times $1/abs(t)$.
Hence $abs(M)^5 Y_0$ tends to zero there if (3)
holds. The sign estimates for $Y_0$ in #pp use
bounds for sums over signs at each fixed position.
A short Walsh expansion with bounded coefficients
would allow the triangle inequality in such a bound.

In the model we impose (3) in every indicated
direction, even if the stationary equations would
exclude the contact or identify the higher terms.
The physical example below will illustrate this
distinction. The support bound does not by itself
rule out good sign estimates. Many Walsh terms
can have small coefficients or substantial
cancellation, and the size of a support need not
measure the length of a factored formula.

#pagebreak()
= A lower bound for the support

Use the constants
$
   b=1/(8(c+1)), quad alpha=b^2, quad theta=alpha^2/4 .
$
Take $m$ sufficiently large depending on $c$.
We allow the extra divisor $L$ to have degree
$
                            a<=b m .
$

*Theorem 1.* If (3) holds and $P!=0$, then
$
                 abs(cal(F))>=2^(floor(theta m/8)) .          quad (6)
$
It suffices to test all pairs except for at most
$theta m^2/2$ omitted pairs. There is no size
constraint on $E$. Page eleven gives a reduction
in the signs that have to be tested.

The proof uses a graph on $cal(F)$ joining two
sets which differ by exactly two labels of $I$.
Fix $S in cal(F)$. Call a pair $i,j$ coupled for
$S$ if
$
                     S △ {i,j} in cal(F),
$
where $△$ denotes symmetric difference.
Otherwise call it uncoupled.

On an uncoupled tested pair, the coefficient
with exterior sign character $S without {i,j}$
in $P$ on (2) consists of the term $r_S P_S$
alone. Indeed all characters have even cardinality,
so the only other possible index with that
exterior character is $S △ {i,j}$.
Taking the Walsh coefficient in (4) is valid
because the continued exterior radicals for two
signs differ by an exact minus sign. We obtain
$
               op_t P_S>4c-d, quad d=abs(S ∩ {i,j}) .       quad (7)
$
The $d$ internal factors vanish simply and all
the exterior factors are units.

#pagebreak()
= From a direction to a point

Here is the local fact we need for (7), including
the iterations after division by lines. Let $q>=0$
be an integer. Let a nonzero polynomial $G$ in
the coefficients of the monic quadratic satisfy
$
                  op_t G>4q-d
$
on the three families (2), where $d in {0,1,2}$.
Then at $Q_(i j)$ its ordinary multiplicity is
at least $q$, and at least $q+1$ if $d=0$.

Indeed take $R_i,R_j$ as affine coordinates,
and write $H_e$ for the first nonzero homogeneous
part of $G$ in these coordinates, of degree $e$.
For a given $w$, let $l$ be the multiplicity
of $w^2$ as a zero of $H_(e)(1,v)$, taking $l=0$
when it is not a zero. Substitution gives
$
             R_i=t^2, quad R_j=t^2 (w+rho t^6)^2 .
$
The coefficient of $rho^l t^(2e+6l)$ from $H_e$
is nonzero by $w!=0$. Higher homogeneous parts
cannot contribute to that coefficient. Therefore
$
                       2e+6l>4q-d .
$
This holds at all three distinct squares. The sum
of their three multiplicities is at most $e$.
Consequently
$
                      2e>2q-d/2 ,
$
which proves both assertions by integrality.
For this argument one can use arbitrary $rho$
since the finite test on page three already gives
all the substitutions in (7).

Restricting a polynomial of multiplicity at least
$e$ to any line through the point gives vanishing
to at least that order, or the zero polynomial.
We next use many such points on each of several
lines.

#pagebreak()
= Few coupled pairs would force factors

Suppose $S$ has at most $theta m^2/2$ coupled
pairs. Mark the coupled pairs and any omitted
ones. At most $theta m^2$ pairs are marked.
Discard the labels incident with more than
$alpha m$ marks. Their number is at most
$
                 2 theta m/alpha<=alpha m .
$
We will work with a retained set $J$ of labels.
Either take all the remaining labels, or discard
also those in $S$, as specified below. Put
$h_0=m-abs(J)$.

For each $i in J$ there are at least
$
                   m-h_0-1-alpha m                            quad (8)
$
other labels $j$ in $J$ making an unmarked pair.
Their intersections with $R_i=0$ are all distinct.
Let $T=product_(l in J) R_l$. Starting with $G_c=P_S$
we will force successive divisions
$
            G_q=P_S/T^(c-q), quad q=c,c-1,...,0 .
$
Whenever this is a polynomial, its degree is
$
                D_q=q m+a-abs(S)/2+(c-q) h_0 .                quad (9)
$
A negative value already contradicts $P_S!=0$.

At each of the unmarked intersections in $J$,
the order of $T$ on (2) is four, so division
leaves the hypothesis of page seven with this $q$.
If the resulting lower bound on the number of
zeros on $R_i=0$, with multiplicity, exceeds
$D_q$, that line divides $G_q$. This follows
by restriction of the homogeneous polynomial
to the projective line. If true for every $i in J$
the product $T$ divides $G_q$, since the distinct
linear factors are relatively prime in pairs.

#pagebreak()
= The two degree comparisons

Take $1<=alpha m$. If $abs(S)>=4 b m$, retain
all labels after the first discarding step.
Thus $h_0<=alpha m$. On every retained line,
(8) and the multiplicity bound give at least
$q (m-h_0-1-alpha m)$ zeros. This exceeds (9)
since the difference is at least
$
      abs(S)/2-a-c(h_0+1+alpha m)
                   >=(b-3c b^2)m>0 .
$
Thus we can divide at every step down to $q=0$,
when (9) is negative.

If $abs(S)<4 b m$, discard also all labels
in $S$, giving $h_0<=(4 b+alpha) m$. All
intersections used now have $d=0$, so the number
of zeros on each retained line is at least
$
                (q+1)(m-h_0-1-alpha m).
$
After subtracting (9) the difference is at least
$
  m-a-(c+1)(h_0+1+alpha m)
       >= m (1-b-(c+1)(4 b+3 b^2))>0 .
$
The final inequality follows from
$(c+1)b=1/8$ and $b<=1/16$. Both choices retain
a positive fraction of the labels. Once again
the divisions down to $q=0$ are forced. In this
case the comparison with $q=0$ gives still
another division, impossible since
$
                D_0<m-h_0-1-alpha m<deg T .
$

We have contradicted $P_S!=0$ in both cases.
Consequently every $S in cal(F)$ has more than
$theta m^2/2$ coupled pairs. This conclusion
uses only the incidence of the lines and the
three directions at each tested crossing.

#pagebreak()
= Counting different sign characters

Start from any $S_0 in cal(F)$. At every step
replace the current set $S$ by $S △ {i,j}$
using a coupled pair that has neither label used
in any previous step. Take
$
                     k=floor(theta m/8) .
$
After $l<k$ steps there are at most $2 l m$
pairs using a previous label. Thus at each
step there are at least $theta m^2/4$ choices.

The final set determines the $2k$ labels that
have changed. At most $(2k)!/2^k$ paths can lead
to this set, by ordering the labels in successive
unordered pairs. For $k>=1$ this gives
$
 abs(cal(F))
      &>= (theta m^2/4)^k frac(2^k,(2k)!) \
      &>= (frac(theta m^2,8k^2))^k>=2^k .
$
The case $k=0$ follows from nonvanishing.
This proves (6).

== Consequence for short expansions

For fixed $c$, a sum of polynomially many terms
in $m$ each depending on a bounded number of
radical signs has polynomial Walsh support,
even if its coefficients vary with $Q$. It
therefore cannot give a nonzero multiplier
of form (1) meeting all the hypotheses of
Theorem 1.

The proviso on the form of the multiplier matters.
For instance allowing a large additional denominator
degree removes the degree comparison. Also a
product of polynomially many short expressions
can have exponentially many terms after expansion.
The result does not prohibit using that product
directly.

#pagebreak()
= Using fewer signs

For any integer $d>=0$, one may reduce the full
sign test to the following one. At each tested
pair and each $w$, take any reference exterior
sign word. Test the words obtained by changing
at most $d$ of its signs. Under the remaining
hypotheses of Theorem 1 this gives
$
       abs(cal(F))>=min(2^(d+1),2^(floor(theta m/8))) .       quad (10)
$
The finite choice of $rho$ on page three is still
sufficient.

Indeed, on any set of $N>=1$ distinct points of
a sign cube all functions are restrictions of
multilinear polynomials of degree at most
$floor(log_2 N)$. For a proof induct on the number
of coordinates, with one point in dimension zero.
Project away the last coordinate. Among the
projected points, at most $N/2$ have two preimages.
On these use induction to prescribe half the
difference of the two target values, in the order
plus then minus. Multiply the result by the last
coordinate. Subtracting it leaves a function
constant on fibers, so use induction on the
projection. When there are no double fibers
the first term is unnecessary. Both degrees are
as claimed.

If $abs(cal(F))<2^(d+1)$, apply this fact to the
distinct exterior index sets of the terms of
$P$, representing each set by signs negative on
that set. The rows of character values for the
tested sign changes are precisely evaluations
of all monomials through degree $d$ on these
points, with nonzero column factors for the
reference word. Thus they have full column rank.
Apply this to each coefficient in (4) to recover
full vanishing for every exterior word. Theorem 1
gives (10). A list enabled by a numerical sign
threshold need not contain such a ball.

#pagebreak()
= Nonzero multipliers exist

There is genuine room in the directional test.
Take $E$ empty, $a=0$, $L=1$ and $c=32$.
For any levels and choices of directions allowed
on pages two and three, there are nonzero
multipliers passing the *full* test.

Indeed even sets $S$ number $2^(m-1)$. Their
coefficient polynomials have degree at least
$(c-1/2)m$. The dimension of the numerator space
in (1) is at least
$
       2^(m-1) frac(((c-1/2)m)^2,2)
                              =frac(3969,16) 2^m m^2 .
$
The degree $d$ space has dimension $binom(d+2,2)$.
The independent sign characters justify adding
these dimensions.

At a pair there are three directions and just
$2^(m-3)$ exterior sign choices to consider.
Indeed reversing every radical preserves $P$
and changes the exterior word to its negative.
This reversal replaces $t$ by $-t$ in (2), with
the same $rho$. Thus the two lists of conditions
are equivalent. For each remaining choice (4)
imposes at most
$
                    sum_(j=0)^18 (129-7j)=1254
$
linear conditions. The total number of conditions
is at most
$
    frac(m(m-1),2) 3 dot 2^(m-3) dot 1254
                             <=frac(3762,16) 2^m m^2 .
$
This is strictly below the dimension.

The argument gives neither control of norms nor
a lower bound for the value on a specified positive
lift. We next show that the latter issue can
persist even where the physical root is simple.

#pagebreak()
= A line forcing simultaneous vanishing

Now take $m$ even. Pair the levels of $I$ so that
$u_i+u_(i')=1$, using distinct levels in $(0,1)$.
Assume that $w=1$ is one of the tested directions
at each of these pairs.

*Theorem 2.* Under the full test, if $a<m/4$, every
multiplier (1) vanishes wherever it is defined
on the following line with the indicated signs,
$
           Q(v)=v^2-v+D, quad r_i=r_(i') quad (i in I).       quad (11)
$
The additional levels $E$ can use arbitrary signs.
Only the tests at the displayed pairs in direction
one are needed.

Indeed put $p_i=u_(i)(1-u_i)$. Then $R_i=D-p_i$
on the line. The $m/2$ values of $p_i$ for the
pairs are distinct, and no additional level can
give one of those values. On any component of the
radical cover (11), take its compact normalization.
The function $D$ has some degree $N>=1$ there.
Here one can take the cover first where all
radicands are nonzero, so each component maps
onto the punctured line by a finite covering.

At each of the $m/2$ designated values there
are $N/2$ points above it. In fact the only local
branching comes from $r_i^2=D-p_i$, with
$r_(i')=r_i$ and all other radicals analytic
units. On this arc one has $rho=0$, $w=1$ in
(2). Thus each point gives a zero of order at
least one for $M$, unless it vanishes identically.
Also $L$ is nonzero there by hypothesis.

#pagebreak()
= Poles on the line

Write $L_*(D)=L(1,-1,D)$ and let $a_0$ be its
degree. It is not identically zero by the last
observation, and $a_0<=a$. Elsewhere at finite
$D$ the only possible poles are from $L_*$.
They have total order at most $N a_0$, including
any ramification.

At infinity the numerator in (1) has size at most
$O(abs(D)^(c m+a))$, by homogeneity and the growth
$O(abs(D)^(1/2))$ of each radical. The denominator
has modulus comparable to $abs(D)^(c m+a_0)$.
Thus poles at infinity cost at most $N(a-a_0)$,
using the pole orders of $D$. In total we get
$
    "number of zeros" >= m N/4 > a N >= "number of poles"
$
with multiplicity. A nonzero meromorphic function
on a compact connected curve cannot have this
property. This proves Theorem 2.

The line is the one used in the examples of #pl.
Those examples exploit the actual symmetries of
strength and sign. Here the only use of the line
so far is to test whether an interpolation space
has a common zero on the physical sheet.

Choose any $D_0>1$ and $X=0,Y=1$ with
$Z=plus.minus sqrt(D_0-1)$. Then (11) holds and
the positive physical radicals agree within the
designated pairs. When $L(1,-1,D_0)!=0$, all the
multipliers vanish there. In particular this holds
for any product of the allowed evaluations at
real additional levels and powers of $h$.
One can make these positions regular equilibria
of a signed field, as we now verify.

#pagebreak()
= Strengths giving regular equilibria

Use $m/2$ pairs of levels as in (11), with the
smaller member of each in $[1/4,3/8]$, and
add two more such pairs to form $E$. Retain
distinctness. Write $i$ for a smaller member
and $i'$ for its partner. Set
$
           A_i=1/8, quad A_(i')=-1/8, quad b_l=A_l/a_l .
$
For $l in I$ take $D_l=0$. Thus $w=1$ is an
allowed direction on every designated pair in $I$.

Use $D_0=2$, and call the smaller members of
the additional pairs $e,f$. Take
$
    D_(e')=-D_e, quad D_(f')=-D_f, quad
                       max(abs(D_e),abs(D_f))=1 ,
$
choosing the two nonzero real numbers so that
$
       g(D_0)=0, quad
       g(D)=sum_(i in {e,f})
             frac((u_i-u_(i'))D_i,(D-p_i)^(3/2)) .            quad (12)
$
The two coefficients are real and nonzero.
The zero is simple, since the logarithmic
derivatives of the two terms at $D_0$ are
$-3/(2(D_0-p_i))$, which are different.

Take $sigma=1/64$ in the strengths of page four.
Their absolute values are bounded above by one
and below by an absolute positive constant,
since $1/8<=abs(b_l)<=1/4$. For $D>1$ use the
positive signs at $X=0,Y=1$. On this line,
$
           V=0, quad V_X=0, quad V_Y=2 sigma g(D).
$
Indeed the sums of even strengths cancel
between partners in the potential. In $V_X$ the
weights are $2 A_l$ on $(D-p_l)^(-3/2)$, again
canceling between partners. In $V_Y$ they are
$2 sigma u_l D_l$ on the same powers.

#pagebreak()
= Checking simplicity and the margins

At $D=D_0$ we have a stationary point, since
$V_D=0$ along the line as well. Also
$V_(D D)=V_(X D)=0$ and $V_(Y D)=2 sigma g'(D_0)!=0$.
Directly from the radicals,
$
     V_(X X)=6 sigma sum_l frac(u_l D_l,(D_0-p_l)^(5/2))
                                            =-2 V_(Y D) .
$
Thus the Hessian determinant is
$-V_(X X) V_(Y D)^2!=0$. Both heights give simple
zeros of the physical field. Theorem 2 applies
at these roots for the denominators specified
on page fourteen. In fact on each designated
pair the exterior odd sum $H(U,0,0)$ of (5)
vanishes identically for the agreeing signs on
(11), since all other levels are paired and
their $A$ values cancel.

With $n=2(m+4)$ one may arrange signed node gaps
at least $n^(-10)$ and the modulus of every sum of four distinct
signed nodes at least $n^(-10)$ except
for two complete levels. As in #pl take each
smaller member independently uniform on
$[1/4,3/8]$. A gap within a level is at least one.
For any other gap or unwanted sum some block has
a nonzero coefficient on $sqrt(u)$ or
$sqrt(1-u)$. After opposite signs at the same
level cancel, those coefficients are in
${0,plus.minus 1}$. The derivative in this variable
has modulus bounded below by an absolute constant,
also when both coefficients are present, since
$u<=3/8$. Condition on the other blocks and sum
the resulting probabilities over $O(n^4)$ tests.

This example has only four nonzero pair sums and
is covered by the #fp. The obstruction concerns
requiring the multiplier to vanish on every arc
of the model. A test using only contacts left
unresolved by the stationary equations can have
strictly fewer conditions.

#pagebreak()
= Regular examples with nonzero displacement

The obstruction occurs at nonzero $X$ as well,
with the exterior odd cancellation still exact.
Here keep the $m$ tested levels paired as on
page fifteen. For $E$ take seven more pairs of
levels in the same intervals, with distinct
smaller members $v_1,...,v_7$. All the $A_l$,
including those on $E$, are again $1/8$ on smaller
members and $-1/8$ on their partners.

Allow an additive real strength $e_l$ at both
signed nodes of each $v_l$, keeping the odd
strengths unchanged. Use no such addition
elsewhere. We claim that for a suitable choice
of the levels and all sufficiently small real
$xi!=0$ there are $e_l=O(abs(xi))$ making
$
                    X=xi, quad Y=1, quad D=2
$
a regular physical equilibrium on each height
$Z=plus.minus sqrt(1-xi^2)$. Constants in this final
construction may depend on the chosen array.
Use $sigma=max_l abs(e_l)$ and normalized even
strengths when the maximum is nonzero.

At these coordinates the folded radicals are
unchanged from page fifteen. Their positive
values still give (11), though the actual radicals
now differ within a level. All the designated
pairs in $I$ still have $w=1$ available and
$H(U,0,0)=0$ identically for exterior signs
agreeing on the partner levels along (11).
Both facts use only the odd strengths. Hence
Theorem 2 still forces vanishing, in particular
for denominators made from $h$ and evaluations
at the additional levels.

This construction tests a proposed use of the
folded multipliers at a physical position. We
make no claim that all of the imposed arcs are
approached by solutions at the chosen strengths.

#pagebreak()
= The three rows for the strengths

Write
$
      Q(v)=v^2-v+2, quad
      r_(+)(v)=sqrt(Q(v)-2xi sqrt(v)), \
                         r_(-)(v)=sqrt(Q(v)+2xi sqrt(v)) .
$
On these last pages $r_+,r_-$ are actual positive
distances at a level $v$. Put
$
     S_(p)(v)=r_(+)(v)^(-p)+r_(-)(v)^(-p), \
     T_(p)(v)=sqrt(v) (r_(+)(v)^(-p)-r_(-)(v)^(-p)).
$
The three rows to set to zero are
$
             sum_T q_T d_T^(-3) (1,T^2,T) ,
$
where $d_T$ denotes actual distance as on page
four. The column of an additive strength at $v$
is $(S_3,v S_3,T_3)$. For now divide the last
row by $xi$. The three entries are then analytic
through $xi=0$, with limiting column
$
             (2Q^(-3/2),2v Q^(-3/2),6v Q^(-5/2)).
$
These functions are independent on the open
interval $(1/4,3/8)$, since $Q,v Q,v$ are
linearly independent polynomials. Take three
of the $v_l$ giving an invertible minor, as
justified on page twenty.

With only odd strengths the first two rows are
$O(abs(xi))$ by cancellation at each level.
The undivided third row is even in $xi$, and
its constant term vanishes by cancellation
between partners. Thus the divided row too is
$O(abs(xi))$. Solving the three equations gives
the desired size for a first choice of the seven
additions. We check that on the affine space of
solutions of these equations we can also avoid
singularity.

#pagebreak()
= Four more independent rows

Use the four Hessian entries of $V$ with indices
$D D,Y D,X D,X Y$ in this order. Up to nonzero
constant factors their columns at $v$ are
$
                    (S_5,v S_5,T_5,v T_5).
$
Together with the three original undivided rows
they span the same row space as the functions
$
             v^j S_5 quad (0<=j<=3), quad
             v^j T_5 quad (0<=j<=2) .                         quad (13)
$
Indeed $S_3=Q S_5-2xi T_5$ and
$T_3=Q T_5-2xi v S_5$. We prove full rank for
suitable levels on the last page.

Here is why this rank suffices. At a point
where the three field rows vanish we have
$
 V_(X X)&=-2 V_(Y D), \
 V_(Y Y)+2 V_(Y D)+8 V_(D D)+4xi V_(X D)&=0 .
$
The first identity follows by differentiation.
For the second multiply the vanishing first
field row by three and use
$d_T^2=T^4-T^2+2-2xi T$ to write it with fifth
powers in the denominators.

With rank seven we may prescribe the four
entries above as $(0,1,0,0)$ while still solving
the field rows. This gives Hessian determinant
two. Thus the determinant polynomial on the
affine solution space is nonzero. A sufficiently
small perturbation there of the first solution
can avoid its zero set and also avoid the origin.
Indeed the solution space has real dimension
four. We may take the perturbation smaller than
$abs(xi)$, so the final additions are still
$O(abs(xi))$, and for small enough displacement
the absolute strengths stay bounded above by
one and below by a fixed positive constant.

#pagebreak()
= Choosing the seven levels

Fix a sufficiently small $xi_*>0$. At this value
the functions (13) are independent. Otherwise
$T_5/S_5$ would be rational in $v$, since $S_5>0$.
Writing $z=sqrt(v)$, this makes
$
        frac(1+T_5/(z S_5),1-T_5/(z S_5))
           =(frac(Q(z^2)+2xi_* z,Q(z^2)-2xi_* z))^(5/2)
$
rational in $z$. After squaring, the right side
has zeros of odd order. In fact $Q(z^2)$ has
four distinct nonzero roots, so the numerator
and denominator inside the power have simple
roots for small enough $xi_*$. They have none
in common. This contradicts the rational identity
which would follow from equality on an interval.

Thus we can choose seven evaluation points giving
a nonzero determinant at $xi_*$. The vectors of
values span the full space by independence.
The determinant is real analytic in those points,
so this requirement holds on an open dense set.
The same holds for the first three points giving
the minor at zero on page eighteen. Both choices
can be made within the open set giving the strict
gap and quartet margins of page sixteen, using
$n=2(m+14)$ and taking $m$ sufficiently large.

For such fixed levels the determinant of the
seven rows is analytic in $xi$ on an interval
containing zero and $xi_*$. It is not identically
zero, so it is nonzero for all sufficiently small
nonzero $xi$. This proves the claim.

The examples therefore persist arbitrarily near
the symmetry plane at regular roots off it. An
argument relying on a positive value at those
lifts would have to use some freedom outside the
full test, for example a smaller list of arcs
or a larger degree of additional poles.
