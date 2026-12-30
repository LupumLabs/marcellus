#set document(title: "One equilibrium per active weak site, up to a core error")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 15.5pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.8pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let ann = base + "Annulus/"
#let wt = ann + "WeakTail/"
#let dist = math.op("dist")
#let dom = ann + "Dominant/"

= Counting the active tail

Fix $n$ sites $p_i in RR^3$ with real strengths $q_i$. Write $R$
for the number of nondegenerate equilibria, $A$ for the number of
all equilibria off the sites, and
$
 D(k) = 2^k dot (k-1)(9(k-1)(k-2)+16)/8.
$
Choose a core $T$ of $m$ sites containing a marked site $o$ of
maximum magnitude $Q=abs(q_o)>0$. Use the marked scale $M$
on page two. Write $N$ for the number of nonzero charges outside
$T$. Zero strengths are permitted. The corresponding positions
stay excluded from the domain.

*Theorem.* Suppose that for every $i in.not T$,
$
      abs(q_i) (2 M)^(336000 (17+128 D(m+13))) <= Q.
$
Then
$
  N - D(m+10) &<= R <= A \
              &<= N + (D(m+10)+1) D(m+14)/2.
$

#link(ann+"WeakTail.lean")[Lean proves the estimate] for both
signs, with no lower bound on the strengths or Hessian determinants.
In the #link(base+"Challenge/Annulus/WeakTail.lean")[challenge convention]
$N=n-m$. For fixed $m$ the leading coefficient is exactly one.
Both the additive error and the required power in the gap still
grow exponentially in $m$.

#pagebreak()
= What the mark buys

Take $M>=max(8,n)$ bounding all $norm(p_i)$. Use columns
$P_i=(1,p_i,norm(p_i)^2)$ and $P_infinity=(0,0,1)$.
On every list $S$ of up to four distinct labels, possibly
including infinity and always containing $o$, require
$
 max_(i in S) abs(c_i) <= M norm(sum_(i in S) c_i P_i)_infinity
$
for arbitrary complex coefficients. This
#link(ann+"WeakCore/Scale.lean")[condition] passes to subsets
containing $o$ and to larger $M$. For general-position integer
sites of coordinate height at most $H>=n>=4$ one may take $M=H^50$.

*Finiteness without a gap.* Normalize all strengths by $Q$.
Given a finite sample of distinct exact roots, enlarge $M$ until
their norms are at most $2 M$ and their mutual distances are
at least $1/(2 M)$. The
#link("maxwell-probes.typ")[ten-probe estimate] at this larger
scale gives at most $D(n+10)$ points. The field is zero, so
every positive tolerance works.

This uniform bound on every finite subset implies
#link(ann+"Probe/Finite.lean")[finiteness of the full set].
Consequently every equilibrium is isolated. The enlargement
is used only for this argument. In particular the charge
gap in the theorem is evaluated at the original scale.

#pagebreak()
= A single test for all exceptions

Work at $L=2M$ and put
$
 K=L^14000, quad B=K^(17+128 D(m+13)).
$
Every tail charge has magnitude at most $Q/B^24$. For each tail
site $i$ take the closed ball $U_i$ of radius $1/(8 L)$ about
$p_i$. By #link(wt+"Geometry.lean")[separation] these balls
have mutual distances at least $1/(2 L)$. Each is contained
in the radius-$2 L$ ball. All other sites have distance greater
than $1/(2 L)$ from it.

Let $G_i$ be the field with site $i$ deleted. Call $i$
exceptional if $norm(G_(i)(x)) < Q/B^4$ anywhere in $U_i$.
Choose one such $x_i$ per exception. At that point the field
$F_T$ of the core alone satisfies
$
 norm(F_(T)(x_i))/Q
 &<= B^(-4)+4 L^3 B^(-24) <= B^(-1) \
 &<= K^(-16) (K^(-128))^(D(m+13)).
$
The first step #link(wt+"Comparison.lean")[removes the other tail terms].
The bound uses $B>=8 L$ and $n<=L$.

All the $x_i$ now test one field. Apply the
#link(ann+"Probe.lean")[separated small-field estimate] to
the normalized core at scale $L$. The
#link(wt+"Exceptions.lean")[exceptional set] $E$ has
$abs(E)<=D(m+10)$, independently of the number of tail sites.

#pagebreak()
= One regular root in each good ball

For $i in.not (T union E)$, $G_i$ has magnitude at least $Q/B^4$
throughout $U_i$. An inactive charge gives no equilibrium in
this ball. When $q_i != 0$, solve the single-site force equation
for the displacement at a fixed background value. This gives
the fixed point equation
$
 x = p_i - "sgn"(q_i) sqrt(abs(q_i)/norm(G_(i)(x)))
                           frac(G_(i)(x),norm(G_(i)(x))).
$
The displacement has norm at most $B^(-10)$, which fits in
$U_i$. Its #link(dom+"Step.lean")[derivative] has operator
norm at most $1/2$ there. For example the derivative of the
background costs at most $4 n Q (2L)^3$. Differentiation of
the inverse single-site map costs at most
$sqrt(abs(q_i)) norm(G_i)^(-3/2)$. Their product is at most
$32 L^4 B^(-6)$.

The #link(dom+"Fixed.lean")[contraction theorem] gives a unique
fixed point. The displacement is nonzero and the single-site
force has invertible derivative there. The derivative of the
fixed point residual is invertible by the contraction bound.
Together these give a regular equilibrium of the original field.

The balls are disjoint. Thus we have found at least
$N - D(m+10)$ regular roots, and counted at most $N$ roots in
the union of these good balls. The
#link(wt+"Lower.lean")[lower estimate] needs no perturbation.

#pagebreak()
= What is left outside

First count a finite sample of regular equilibria outside the
good balls. A point lies in at most one exceptional ball.
For every other tail label $i$, the triangle inequality gives
$
 dist(x,p_o) <= dist(x,p_i) + 2 L < L^4 dist(x,p_i).
$
Consequently both opposite signed lifts pass the distance
cuts at every omitted site after we retain the core and the
possible exceptional label.

Use the #link("maxwell-core-signs.typ")[weak-core argument]
with only these $abs(E)+1$ choices, including the case of no
exceptional label. Retain the same set of at most thirteen
auxiliary labels. Each choice costs at most $D(m+14)$
simple lifts by #link(ann+"WeakCore/Regular.lean")[the localized bound].
This #link(wt+"Exterior.lean")[charges] twice the remaining
regular count to the budget
$
                 (abs(E)+1)D(m+14).
$

*Passing to all roots.* Apply the one-site regularization
theorem to the original finite set. An arbitrarily small move
of $p_o$ keeps every charge fixed and preserves the marked
bounds at $L=2M$. It realizes at least the original count by
regular roots. Redo the good-ball and exterior estimates on the
moved system. The exceptional labels may change. Their upper
bound and $N$ are unchanged, proving the
#link(wt+"Upper.lean")[asserted upper estimate].

For comparable charges the core may have to contain all sites.
Removing that restriction remains the central problem.
