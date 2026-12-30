#set document(title: "Polynomial jet costs with a calibrated interval of Coulomb strengths")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let jt = link("maxwell-jet-tiers.typ")[jet threshold argument]
#let jc = link("maxwell-jet-clearance.typ")[estimate after adding charges]
#let inv = link("maxwell-jet-invariant.typ")[harmonic jet test]
#let dif = link("maxwell-diffuse.typ")[averaged denominators]
#let sg = link("maxwell-sparse-gap.typ")[sparse gap estimate]
#let ann = link("maxwell-annulus.typ")[annulus estimate]
#let pol = math.op("poly")

= One protected field

Use $n>=4$ distinct real sites $p_i$ in the unit ball in
three dimensions. Every four distinct columns among
$
           P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1)
$
must have least singular value at least $e^(-L)$,
$L>=log(n+2)$. Take signed real strengths with
$max_i abs(q_i)=1$, writing $D_i=-log abs(q_i)$
and using $+infinity$ for zero strengths. Put
$
 F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3), \
 d(x)=min(1,min_i norm(x-p_i)).
$
We count the isolated off-site zeros of $F$ at which
$
  max_(1<=abs(alpha)<=k) d(x)^(abs(alpha)-1)
                  norm([w^alpha] F(x+w))>=e^(-J) .            quad (1)
$
Here $k>=1$ is an integer and $J>=L$.

In the #jt the costs can grow exponentially in a
polynomial in $k$. Here we get polynomial costs
if one interval of intermediate log strengths has
sufficiently few labels, or more generally satisfies
two comparisons of truncated distance sums. Strengths
can resume immediately beyond the interval and be
arbitrarily small. The #sg gives a count without
(1) under different assumptions, including a large
gap. Our estimate below uses (1) at the real starts.

#pagebreak()
= The bound

For $J<=H<=U<R$ put
$
   S={i:D_i<=H}, quad I={i:H<D_i<=R}.
$
Use the bilinear form
$
  B((s,y,t),(u,v,w))=s w+t u-2 y dot v.
$
On nonzero null vectors $Z in CC^5$, so $B(Z,Z)=0$,
write
$
  delta_i=log frac(16 norm(Z),abs(B(Z,P_i))), quad
                  ell_i=min(delta_i,h L),
$
with $h$ a sufficiently large absolute constant.
This includes $delta_i=+infinity$. The $ell_i$
are continuous, nonnegative and projectively defined.

Suppose weights $w_i>=0$ on $S$ satisfy
$
   sum_(i in S) w_i=abs(I), quad
                  max_(i in S) w_i (L+D_i)<=U,                quad (2)
$
and, with $Delta=sum_(i in I) ell_i-sum_(i in S) w_i ell_i$,
$
    Delta>=-U quad "on complex null vectors", \
    Delta<=U quad "on real null vectors".                     quad (3)
$
These are one-sided comparisons as in #dif.

*Theorem.* For some absolute polynomial $P$ with
positive coefficients, if $R>=P(k) U$, put
$
   m=sharp {i:D_i<=P(k) R}, quad B_0=m^(2/3)L+R .
$
Then the count in (1) is at most
$
          exp(P(k)(B_0+sqrt(n L B_0))) .                      quad (4)
$
In particular it suffices to have
$R>=P(k)(H+h abs(I) L)$ with no tests on the sites
beyond the margin. Use weight $abs(I)$ at a maximal
strength and zero elsewhere, taking $U=H+h abs(I) L$.

#pagebreak()
= A large intermediate set

For $L=O(log n)$ and $R<=n^(2/3) log n$, (4) gives
$exp(O(P(k) n^(5/6) log n))$. Thus $k<=n^c$
is allowed for a sufficiently small absolute $c>0$,
subject to $P(k)U<=R$. In the sparse case one can
for instance use $H=J=L$, $abs(I)<=n^(1/2)$ and
$R=n^(2/3) log n$, for all sufficiently large $n$.
No fixed ratio between successive depths in $I$
is required.

Here is an example with $abs(I)$ linear in $n$.
Take $p(t)=(t,t^2,0)$ on $[1/8,1/2]$ and at most
$n$ base parameters separated by $1/(8n)$.
Use some as $S$ at depth zero. Next to each used
for $S$ add a parameter displaced by $n^(-1000)$
inside the interval, to be in $I$ at any depth
in $(H,R]$. The remaining base parameters can
have arbitrary depths above $R$. Give weight one
to each label of $S$.

Indeed the base margin is at least $n^(-10)$
for all large $n$. For four finite columns use
the Vandermonde determinant times the sum of the
parameters, taking rows $1,t,t^2,t^2+t^4$.
With the last column at infinity the determinant
is the three-parameter Vandermonde. The full
margin is at least $n^(-7000)$ by the same argument.
Use $L=7000 log n$ and $J=H=L$.

By the four-column exclusion of the #ann on
the base set, for unit null $Z$ at most three
base pairings have modulus below $n^(-100)$.
Each other pair differs in $ell$ by $O(n^(-900))$
by the mean value bound for the logarithm and
truncation. The exceptional pairs cost at most
$3h L$ in total. Thus $U=(3h+2)L$ works.

#pagebreak()
= Inversion and perturbations

We prove (4) by replacing the score in the #jt.
Write $pol(k)$ for varying bounds by absolute
polynomials with positive coefficients. Reserve a
large integer $a=pol(k)$ and assume $R>=a U$.
Use the two scales
$
                       V=2R/a, quad H_*=2R.
$
We keep $S,I$ and the truncation $h L$ fixed during
sufficiently small perturbations. By the last page
of the #jt we may first work with nonzero generic
normalized strengths and affinely spanning sites
in the unit ball, using margin $e^(-2L)$ and $2J$
in place of $J$ in (1). Use primes for perturbed
depths $D'_i$, with
$
 D'_i<=2H quad(i in S), quad D'_i<=2R quad(i in I),
                  quad D'_i>=R-1 quad(i in {1,...,n} without (S union I)).
$
Use a maximizing label $1 in S$. All terms in (3)
vary uniformly little by continuity on the compact
unit null set. Round each weight down to multiples
of $1/n^2$ and put the deficit at label one.
The change in the sum in (3) is at most $2h L/n$.
Thus (2), (3) still hold with $C U$ in the bounds,
using the new depths. We now use the modified
weights and sites, suppressing primes except in $D'_i$.

Use the complex lifts on page four of the #jt, with
$r_i^2=(x-p_i) dot (x-p_i)!=0$ and bilinear dots. Take
$
  z=(x-p_1)/r_1^2, quad u=z dot z, quad b_i=p_i-p_1, \
  G_i=1-2 b_i dot z+norm(b_i)^2 u, quad s_i=-log abs(G_i).
$
Thus $G_i=v_i^2$, $v_i=r_i/r_1$, $G_1=1$. We have
$norm(z)<=R_0/10^6$, $s_i<=C(L+D'_i)$ on actual lifts,
with $R_0=e^(C_0 L)$ for a large absolute $C_0$.

#pagebreak()
= Compensation on the graph

Use also points of the inverted graph with
$norm(z)<=3R_0$, $G_i!=0$ and
$
               s_i<=C_1 (L+D'_i)+2 quad(i in S union I),       quad (5)
$
for a large fixed $C_1$. Here and below the requirements
on nonzero squares concern the displayed labels only.
Take
$
       Z=(u,z+u p_1,1+2 z dot p_1+u norm(p_1)^2).
$
This is nonzero and null with $B(Z,P_i)=G_i$.
Consequently $delta_i=s_i+c(z)$, where
$0<=c(z)=log(16 norm(Z))<=C L$. Choose $h$ after
$C_0$ so $ell_1=delta_1$ and at most three
$e_i=delta_i-ell_i$ are positive, by the same
four-column exclusion with margin $e^(-2L)$.

Allow $I'$ to equal $I$ or to omit one label $o$
of $I$. Define
$
   T=S union I', quad E=sum_(i in I') e_i, quad
         Lambda=sum_(i in I') s_i-sum_(i in S) w_i s_i .
$
If a label is omitted, the truncated comparison
changes by $-(ell_o-ell_1)$, bounded by $h L$.
Indeed the extra $s_1$ is zero and restores the
balance of masses. The weighted excess on $S$
is at most $C V$, since by (5) and (2) each
$w_i e_i<=C U$ there and at most three contribute.
It follows that
$
    Lambda>= E-C V, quad max_(i in T) (s_i)_+ <= C V + E,     quad (6)
$
using (5) directly on $S$. At real $z$ we have
$Lambda<= E+C V$ as well. The lower inequality
on complex points is the one needed for an upper
bound on the score.

#pagebreak()
= A single score

On $T$ take the core jet of the #jt
$
   f_T (w)=sum_(i in T) q_i
    frac(d_i+u w,(G_i+2 d_i dot w+u w dot w)^(3/2)),
                       quad d_i=z-u b_i ,
$
using the chosen $v_i$ and the frozen strengths.
This agrees with the ordinary field of $T$ in
displacements $w$, multiplied by the fixed $r_1$
at an actual center. Let $sigma$ be one component
of the vector $I(f_T)$ of the #inv for order $k$,
using the least permitted truncation there.
By (6) above and (7) of the #jt, for an integer
$p=pol(k)$,
$
   log abs(sigma)<=p(V+E), quad
    log norm([w^alpha] f_T)<=p(V+E)                           quad (7)
$
through the final order $Q=pol(k)$ of the #jc.
Take
$
     cal(S)=(log abs(u)+log abs(sigma)-2p Lambda)/V,           quad (8)
$
allowing $-infinity$. Equations (6), (7) give
$
 cal(S) <= P_1 (k) - p E/V +
      (min(0,log abs(u))+min(0,log abs(sigma)))/V              quad (9)
$
for a polynomial $P_1$ independent of $a$. This
uses $log abs(u)<=C L$.

When $cal(S)>=-P_2 (k)-2$ for any given polynomial
$P_2$, each of $u,sigma$ therefore has modulus
at least $exp(-pol(k) V)$, and $s_i<=pol(k) V$
on $T$. The coefficients in (7) are bounded by
$exp(pol(k) V)$. The polynomials here may depend
on $P_2$. We will choose $P_2$ separately with
and without a deletion.

#pagebreak()
= Transverse estimates from the score

Freeze a set containing $S union I$. At an actual
solution where $cal(S)>=-P_2 (k)-2$ take any active
subset of the frozen set containing $S union I$.
Suppose
$
          s_i<=2H'+2 quad "on the active labels", quad
                         H'>=H_* .
$
We claim the transverse conclusion (13) on page ten
of the #jt, with log cost $pol(k) H'$, provided
$
         D'_i>=P_3 (k) V quad "on active labels outside " T.   quad (10)
$
Here $P_3$ depends polynomially on $k$ for any fixed
polynomial $P_2$, independently of $a$.

Indeed, by (9) and $x=p_1+z/u$, the sizes of
$x,r_1,1/r_1$ are at most $exp(pol(k) V)$. The first
log bound in the #jc can thus be taken to be
$P_4 (k) V$ by (7), (9) and separation. Among active
labels outside $T$, retain individually those
with $s_i>g L$ for a sufficiently large absolute $g$,
at most three. The remaining added jet through $Q$,
and the individual added strengths, are bounded by
$
                   exp(-P_3 (k) V+pol(k) V)
$
by (10) and the ordinary squared distances $G_i/u$,
as on page nine of the #jt. This includes the
multiplier $r_1$. The loss in the last exponent is
independent of $P_3$. Choose $P_3$ sufficiently large
after $P_4$ and the smallness polynomial in the #jc.

The second log bound there may be $pol(k) H'$ by
the active clearance. The change of coordinates
back to the inverted field is exactly as on pages
nine and ten of the #jt. This proves the claim.

#pagebreak()
= A possible deletion at a real start

Use the small balls and the exception on pages six
and seven of the #jt with $2J$ for the threshold
parameter. We recall the dichotomy. The balls
about the sites have radius $exp(-P_5 (k) J)$ with
$P_5$ a sufficiently large polynomial. Except for
at most $n$ roots in total, a root passing the test
in the ball about $p_o$ has
$
   norm(D F^o (x))>=exp(-P_6 (k) J),
$
where $F^o$ omits label $o$. Indeed if the derivative
of this other field at the center is too small, it
is uniformly small on the ball and its weighted
higher coefficients are negligible. The point
charge at $o$ must then contribute a large
$abs(q_o)/norm(x-p_o)^3$ and expands distances
between any two such roots more than the Lipschitz
constant of the other field.

At all the retained real starts,
$abs(log abs(u))<=pol(k) J$ by decay and the actual
upper bound. Hence $s_i<=pol(k) J$ outside the
respective ball about $p_i$. For a polynomial
$b=b(k)>=2$ to be chosen, delete $o$ from $I$ only
when the start lies in its ball, $o in I$, and
$D'_o>=b V$. Otherwise take $I'=I$.

With a deletion, $E<=pol(k) V$ independently of
$b,a$ since the start lies outside all
other balls and at most three excesses contribute.
The same estimate holds without a deletion with
an additional $C b V$ on the right by (5).
These estimates concern real starts. We keep
the chosen $T$ fixed throughout each continuation,
even when a formerly distant pole becomes close.

#pagebreak()
= Order of the choices

There is a coefficient through order $k$ of $f_T$
of norm at least $exp(-pol(k) J)$, independently of
$a,b$ for sufficiently large $a$. Indeed if the
start is inside a ball whose site is absent from
$T$, use the derivative of $F^o$ above. Every
other missing term has $D'_i>=R-1$ and the start is
outside the ball for that term. If no such ball
contains the start, use (1), since all omitted
terms are evaluated outside their balls. In both
cases the tails to be subtracted through order $k$
are bounded by $exp(-R+pol(k) J)$ by the same
binomial estimate as on page six of the #jt. The
factor $r_1$ preserves the stated lower bound.

The real estimate of the #inv and (7) now give
a component satisfying
$
               log abs(sigma)>=-pol(k)(V+E).
$
Use $Lambda<=E+C V$ at these points. The following
order of choices ensures (10) and avoids any
circular dependence.

+ First, with a deletion, (8) has a lower bound
  $-P_2 (k)$ independent of $b,a$. Obtain $P_3$
  on page seven for this choice and take $b>=P_3$.
  Thus the deleted term meets (10).
+ Without a deletion the lower bound $-P_2 (k)$
  may use this fixed $b$. Take the corresponding
  $P_3$ on page seven.
+ Finally take $a$ large enough for the real tail
  estimates and $R-1>=P_3 (k) V$ for both choices.
  This is possible since $R/V=a/2$.

All choices are polynomial. Thus we may treat the
families separately, with at most $n+1$ choices
for $T$ and at most $exp(pol(k))$ component choices.
Every assigned start has $cal(S)>=-P_2 (k)$ with
the bound of its own family.

#pagebreak()
= Incorporating the compensation

We spell out the changes to pages eleven to sixteen
of the #jt. Take the same four active sets with
scale $H_*=2R$, using depths $D'_i$, and its
constants for the enlarged margin parameter $2L$.
Every active set contains $S union I$. Freeze the
largest set and use (5) as the third block of
the cutoff, in the form
$
          (e^(-C_1 (L+D'_i))/G_i)_(i in S union I)
$
for large $C_1$. On actual lifts this block has
norm less than $10^(-6)$. The parameters $g,h$ can
be taken large enough for the previous exclusions.

In the notation of those pages use $cal(S)$ as the
score, including in the rounded value $S_0$.
Use a positive integer $M$ divisible by $n$ between
$10^6 n c_0 M_0$ and $2 dot 10^6 n c_0 M_0$.
Write $A'$ for the current active set. Replace
the function in (17) there by
$
  Y=C' product_(i in A') G_i^(-2 M^2 c_(j(i)) b'_i)
          (u sigma)^(a M^2 X)
          product_(i in I') G_i^(2p a M^2 X)
          product_(i in S) G_i^(-2p a M^2 X w_i) .            quad (11)
$
All exponents are integral by rounding and the
choice of $M$. The active squares are nonzero.
Since $H_* /V=a$, the same choice of normalization
gives
$
   log abs(Y)=M^2 H_* (Z'-c_l), quad
                    Z'=Theta+X(cal(S)-S_0).
$
The constant $C'$ absorbs all additive terms
independent of the point. The symbol $Z'$ denotes
the affine expression called $Z$ in the #jt.

#pagebreak()
= Exits and derivative costs

All rounding errors in (16) of the #jt are at
most the old bounds. The at most three nonzero
rounded slopes and $S_0$ take at most
$exp(pol(k) L)$ combined choices, since
$log M<=L+O(1+log(A+1))$ with $A$ the active
threshold multiplier there. By (9) the range of
$cal(P)=Psi+X cal(S)$ above $-X P_2 (k)$ is
$pol(k)$ after $A$ is fixed polynomially.
The same tangent inequality shows on actual lifts
$
 Z'>=-10^24 c_l quad ==> quad cal(S)>=-P_2 (k)-2
$
and on the exit collar the gain in $cal(P)$ is
at least $1/3$ over every assigned start. This
uses only the score bound and the identity for
$log abs(Y)$. Thus the conclusion of page seven
is available at every required restart.

On $norm(A_0)<=3$ the third cutoff block ensures
(5), and the active bounds of page seven hold
with $H'=H_l H_*$. Put $d'=M^2 X$ and
$Y_0=abs(Y)^(1/d')$. As there, $abs(Theta)<=C X$
since there are at most three slopes. By (9),
$abs(S_0)<=pol(k)$ and $H_* / V>=1$ give
$
  Y_0<=3^(1/d'), quad
  Y_0<=exp(pol(k) H_*)min(1,abs(u),abs(sigma)).
$
The latter holds at zeros as well. Logarithmic
derivatives of (11) away from zeros cost at most
two reciprocal factors of $u,sigma$ through order
two. They are absorbed for ordinary derivatives
by $Y_0^2$, since $Y_0^(d'-2)<=3$. At zeros use
continuity or the identically zero function on
a branch.

#pagebreak()
= The rest of the count

The number of factors in (11) is $O(n)$ and the
absolute exponents plus one have logarithms
$O(L+pol(k)+log(A+1))$. The remaining derivative
bounds are the same as on pages fourteen and
fifteen of the #jt, by (7), (5), active clearance
and Cauchy on the branch charts. Thus ordinary
derivatives through order two cost
$
                 exp(pol(k) H'+C log(A+1)).
$
Where $Z'>=-10^24 c_l$ on these charts, the formula
for $Z'$ yields $cal(S)>=-pol(k)$ directly.
Use (9) for the logarithmic derivatives with the
same cost. These estimates persist on smaller
charts as there. In particular the polynomial
multipliers of $H'$ are independent of $A$.
In (21) there the $M^2$ in $log abs(Y)$ cancels
against its reciprocal in the profile exponent. Enlarging $M$ has no
effect on the lower bounds used to launch the tests.

Consequently pages sixteen through twenty-five
of the #jt apply, using page seven above for the
three transverse lists and the new score for the
exit induction. The number of levels is polynomial
and the active sets, sign averages and scale choices
are unchanged. The extra union over $T$ costs at
most $n+1$, absorbable since $L>=log(n+2)$.
This gives (4) for the generic data with the
number of frozen labels in place of $m$.

For the perturbations at the start of the proof,
each frozen label has $D'_i<=2 A H_3 R$. Thus it
has original $D_i<=4 A H_3 R$ for sufficiently
small changes. The regularization and persistence
argument of the last page of the #jt applies to
any finite selection of isolated starts, including
for original zero strengths. Taking $P(k)$ large
enough for $a$, $4 A H_3$ and the final polynomial
cost proves (4). The argument still requires (1) and a
calibrated interval in the sense of (2), (3).
