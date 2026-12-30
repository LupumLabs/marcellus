#set document(title: "Sharpness of the signed window for monic coordinates")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.74in), numbering: "1")
#set text(size: 13.3pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let refs = link("maxwell-reference-signs.typ")[the reference sign argument]
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let bound = link(base+"Sheet/Monic/Window.lean")[#raw("Monic.signed_bound")]
#let tight = link(base+"Bidegree/Signature.lean")[#raw("NoEscape")]
#let sgn = math.op("sgn")

= A sharp limit for the signed window

The signed estimate in #refs has order $2^n n^(5/2)$.
We show that this order is sharp for the hypotheses of
#bound. We keep the actual softened distance equations
of distinct sites, with a multiplier of degree only one in
the test ratios. We choose different force equations and
use majority as a sign test. This is a paper proof.

Take a set $E$ of $m$ test labels, an anchor $a$ outside
$E$ and a set $T$ of $s$ other labels. Put $n=s+m+1$
and $A=3s+1$. The first
block consists of $u,x_1,x_2,x_3$ and $w_l$ for $l in T$,
the second of $v_i$ for $i in E$. Our real polynomial system
$F$ and multiplier $H$ satisfy the following hypotheses.

+ The rows for $u$ and the $w_l$ have bidegree at most
  $(2,0)$, the three rows for $x$ at most $(A,3)$, and
  those for $v_i$ at most $(1,2)$.
+ Every pair of perturbations within these degrees satisfies
  #tight. The full real zero set $Z$ is finite and simple.
+ $H$ has bidegree at most $(100 n+100,27)$ and is nonzero
  throughout $Z$. The test set satisfies $n<=3m$.

*Claim.* For every odd $m>=3$ and $s=m$ there is such
a system with
$
   abs(sum_(z in Z) sgn(H(z) det D F(z)))
   = 2^(s+2) A^3 binom(m-1,(m-1)/2) >= 2^n n^(5/2).
$
We compare this example with the agreement test at the end.

#pagebreak()
= The equations and all real roots

Take unit softening and anchor site $p_a=0$. Choose the
other sites distinct, nonzero and of norm less than
$1/(4m)$. They may span three dimensions. Put
$
       D_i=u+norm(p_i)^2+1-2x dot p_i .
$
Keep the graph rows
$
  u-norm(x)^2, quad w_l^2-D_l D_a, quad D_i v_i^2-D_a
$
for the respective indices. For the three rows corresponding
to $x_1,x_2,x_3$ use
$
                  P(u), quad Q(x_2), quad R(x_3)
$
with monic polynomials of degree $A$, each having $A$
distinct real roots. Take the roots of $P$ in $(3,4)$
and those of $Q,R$ in $(0,1)$. These rows satisfy the
degree restrictions on page one.

For every triple of roots there are exactly two choices
$
                  x_1=plus.minus sqrt(u-x_2^2-x_3^2) .
$
Both are nonzero. All $D_i=d_i^2$ now come from the
distances $d_i=norm((x,1)-(p_i,0))>=1$. For every such
spatial point and every independent choice of signs on
$T union E$, there is one real solution with
$
           w_l=sigma_l d_l d_a, quad v_i=sigma_i frac(d_a,d_i) .
$
This exhausts $Z$. In particular its cardinality is
$2^(s+1) A^3 dot 2^m$.

Uniformly over these solutions,
$
    abs(v_i-sigma_i)=frac(abs(d_a-d_i),d_i)
                       <= norm(p_i)<frac(1,4m).
$
Thus the sign of $sum_(i in E) v_i$ is the majority
sign on $E$, since the sum of an odd number of signs
has modulus at least one.

#pagebreak()
= The projective boundary

Homogenize in the two blocks using coordinates $c,b$
respectively, with exactly the assigned degrees.
In particular set
$
     D_i^* = u + c(norm(p_i)^2+1)-2x dot p_i .
$
At a homogeneous real zero the graph gives
$
     c u=norm(x)^2, quad w_l^2=D_l^* D_a^*,
                    quad D_i^* v_i^2=b^2 D_a^* .
$
The three other equations are the degree $A$ homogenizations
of $P,Q,R$ times $b^3$.

If $c!=0$, divide the first block by $c$. Every $D_i^*$
then becomes a strictly positive squared distance.
Consequently $b=0$ would force $v=0$, impossible for a
projective representative.

If $c=0$, realness forces $x=0$, hence every $D_i^*=u$.
If $u=0$, all the $w_l$ vanish as well, leaving a zero
first block. Thus $u!=0$, and again $b!=0$ by the last
graph equations. But the row from $P$ now gives
$u^A b^3=0$, impossible. This excludes the entire real
boundary, including simultaneous escape.

This verifies the compactness requirement for arbitrary
perturbations $F+tau U+tau^2 W$ within the row degrees.
Indeed otherwise there are $tau -> 0$ and real affine
zeros with norm tending to infinity. Homogenize each
perturbing row to the same assigned degrees and
normalize the two real homogeneous representatives to
unit length separately. Pass to a convergent subsequence.
One homogenizing coordinate vanishes in the limit, and
continuity gives a real projective zero of $F$ there.
The contradiction gives a common closed ball for all
sufficiently small $tau$, for each fixed $U,W$.

#pagebreak()
= Majority and the determinant

Keep the order $u,x_1,x_2,x_3,w,v$ in both rows and
columns. The first four rows use only the first four
variables. Their determinant is
$2 x_1 P'(u) Q'(x_2) R'(x_3)$. The remaining diagonal
block has entries $2 w_l$ and $2 D_i v_i$. In particular
every real root is simple. Use
$
 H=x_1 P'(u) Q'(x_2) R'(x_3)
               (product_(l in T) w_l) (sum_(i in E) v_i).
$
It never vanishes on $Z$ and its bidegree is at most
$(1+3(A-1)+s,1)=(10s+1,1)$. The signed contribution
is exactly the product of the signs on $E$ times their
majority sign.

Write $m=2h+1$. Reversing every sign on $E$ preserves
this contribution. The sum over those signs is therefore
$
   2 sum_(k=0)^h (-1)^k binom(m,k)
                      =2 (-1)^h binom(2h,h)
$
by Pascal's identity. The $2^(s+1) A^3$ choices of the
first block give the claimed formula. For $h>=1$,
$binom(2h,h)>=frac(4^h,2 sqrt(h))$ by induction from $h=1$.
The ratio of successive central coefficients divided by
four is $(2h+1)/(2h+2)>=sqrt(h/(h+1))$. Since
$n=4h+3$ and $A>=n$, the stated lower bound follows.

== What the example leaves open

The force equations used here are independent of the
signs. In particular there are only $2 A^3$ all-positive
solutions. Even with an arbitrary fixed assignment of
each test label to a reference or the anchor, a detector
requiring agreement with the assigned sign accepts at
most $2^(s+1) A^3$ solutions. Indeed the first block then
determines all test signs. A stronger physical estimate
could exploit the agreement condition, the Coulomb force
equations or both.
