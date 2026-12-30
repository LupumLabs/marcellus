#set document(title: "Nearly reversed triples of reflected levels")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pt = link("maxwell-parabolic-triples.typ")[triples of levels]
#let kvan = link("https://www.math.stonybrook.edu/~roblaz/Reprints/Lazarsfeld.PCMI.Short.Course.MI.pdf#page=10")[Lazarsfeld, Theorem 2.2]
#let ord = math.op("ord")

= Nearly reversed triples

Place $n=6m$ real charges of magnitudes in
$[n^(-A),1]$ at the points $(T,T^2,0)$ given by
$
          T=plus.minus sqrt(c_g+rho e_g v), quad
          v in {0,1/2,1}, quad 1<=g<=m .
$
Here $A>=1$, $1/4<=c_g<=3/4$, $1<=e_g<=2$.
Require gaps at least $n^(-A)$ within each of
the two lists of centers and width factors.
Take $rho=n^(-B)$ with $B$ sufficiently large
after $A$. Suppose sums of four distinct
parameters have modulus greater than $n^(-L)$
except at two opposite pairs, with $L>B$
fixed.

*Theorem 1.* For sufficiently large $n$, the
number of isolated real off-site solutions of
$
         sum_T q_T frac(x-(T,T^2,0),norm(x-(T,T^2,0))^3)=0
$
is $n^(O_(A,B,L)(1))$. If some opposite pair
has nonzero charge sum, this counts all real
solutions, including local complex multiplicity
off the plane of the sites.

All normalized triples can be identical to
their reversals and the charges can have
arbitrary signs. In #pt there was an obstruction
to interpolation when the odd strengths also
matched in reverse order after normalization.
Here the different widths allow even this
case.

The proof is on paper. We give an extension
using a test for proximity to a projective
involution. This leaves an exception for
sufficiently close matches in that test.

#pagebreak()
= Assumptions in general

Use pages three through five of #pt, dropping
both its condition (2) and the replacement
(4). We recall the setup. The $n$ distinct
parameters are in $[-1,1]$, on levels
$u_l=T^2>=n^(-A)$ with one or both sites present
and $n^(-A)<=abs(q_T)<=1$. Group some levels
in triples
$
    u_(g i)=c_g+h_g v_(g i), quad
       (v_(g 0),v_(g 1),v_(g 2))=(0,t_g,1), \
  h_g=rho e_g, quad n^(-L)<=rho<=n^(-B_0), quad
                t_g,1-t_g,e_g,1/e_g>=n^(-A).
$
Two levels outside a common triple have gap
at least $n^(-A)$. With $E$ the set of complete
levels outside the triples and $N=1+abs(E)$,
require $N<=c_* n$ with $c_*$ sufficiently
small as specified below.

Use one of the two quartet assumptions of #pt.
Test four distinct labels $I$ of sum at most
$n^(-L)$ in modulus. Either all such quartets
consist of two complete levels, and $delta=1$,
or require for all other tested quartets
$
      min_(epsilon in {plus.minus 1}^I)
           abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta
$
with $C N h_* log n<=delta<=1$, where $h_*$
is the maximum gap of $arccos T$ including
the endpoints $0,pi$.

Fix $0<epsilon<=1/2$ and $D>=A$. The letters
$P_0,P$ denote changing polynomial bounds in
$n$ with powers depending on $A,epsilon$ and
on $A,epsilon,D,L$ respectively. Take $B_0$
sufficiently large after $A,epsilon$, then
$L>=B_0$ fixed and the mesh constant $C$
sufficiently large after the fixed data.

#pagebreak()
= The projective test

Use $q_(l,plus.minus)=d_l plus.minus b_l$
with absent charges filled in by zero. Call
a triple *tested* if all its levels are
complete and every $abs(d_l)<n^(-D)$. For
such levels put
$
     beta_l=abs(sqrt(u_l)b_l)^(2/3), quad
     alpha_(g i)=beta_(g i)/e_g .
$
These and their reciprocals have bounds $P_0$.
Indeed the opposite charges must have different
signs, with $abs(b_l)>=n^(-A)$.

For each two tested groups indexed $g<h$
write $a_i=v_(g i), b_j=v_(h j)$ locally for
their normalized positions. Put
$
   Delta=c_h-c_g, quad chi=frac(h_h-h_g,Delta), quad
         L_(0)(U,V)=U+V-1+chi U V .
$
For $j=2-i$ put
$
     l_i=frac(alpha_(h j),alpha_(g i)), quad
     d_i^*=L_(0)(a_i,b_j), quad
     e_i^*=1+chi b_j-l_(i)(1+chi a_i) .
$
Use
$
       mu=max_i max(abs(d_i^*),abs(e_i^*)) .
$
Our condition for this pair is
$
                         mu>=rho^(3/2-epsilon) .               quad (1)
$
In the original variables $z=c_g+h_g U$,
$w=c_h+h_h V$ the equation $L_0=0$ is
a symmetric bilinear relation. Indeed after
multiplying by $h_g h_h$ the two linear
coefficients are $h_h-chi c_h=h_g-chi c_g$.
It defines a projective involution since
$abs(chi)<=P_0 rho$ and $1+chi!=0$. It exchanges
the four endpoints in reverse pairs. A zero
$mu$ means it matches also the middle points
and has all the prescribed slopes $-l_i$ in
normalized coordinates.

#pagebreak()
= Estimate and examples

*Theorem 2.* Assume (1) for all pairs of
tested triples. For sufficiently large $n$
the bound in Theorem 1 becomes
$
                      n^(O_(A,epsilon,D,L)(N/delta)).           quad (2)
$
The same conventions on isolation and
multiplicity apply, using nonzero sum at
any level, including a singleton. The bound
is subexponential if $N log n=o(n delta)$.

A sufficient condition independent of strengths
is that for every two triples
$
             abs(t_g+t_h-1+chi t_g t_h)>=rho^(3/2-epsilon).
$
In particular if $t_g+t_h=1$, this condition
holds when $abs(e_g-e_h)>=n^(-A)$ for any
fixed $epsilon<1/2$ and sufficiently large
$B_0$. Thus Theorem 1 follows with $epsilon=1/4$
and an increase of $A$ by one for the gaps.
Even when $h_g=h_h$ the test allows exactly
reversed positions if some required slope
differs from one by at least the right side
of (1). If all these slopes are one and the
shapes exactly reversed, the test fails.

In Theorem 1 one can take evenly spaced
width factors in $[1,2]$, $A>=5$, independent
uniform centers on $[1/4,3/4]$ and $L=B+10$.
The hypotheses hold with probability tending
to one. The center gaps fail with probability
$O(n^(2-A))$. As on page six of #pt, cancel
any opposite pairs in an unintended quartet.
In some participating center the derivative
of the sum has modulus at least a constant
times $rho$, with fixed sign. Indeed a nonzero
net number of signs gives a constant bound,
and otherwise the center has two opposite
signs from distinct levels. Conditioning and
a union bound costs $O(n^(4+B-L))$.

#pagebreak()
= The improvement in the local argument

At a contact we have a monic quadratic
$
                     R(v)=(v-z)(v-w)
$
with the roots near two different levels.
Only a rational function of these roots is
needed to change the proof of #pt. We will
sum over both assignments, so the result is
a rational function of the coefficients.

Between groups use $U,V$ from page three and
the orientation $z$ near $u_(g i)$, $w$ near
$u_(h j)$. We need weighted jets at all nine
corners $(a_i,b_j)$. The direction to high
order is given by the exact equation
$
          R(u_(h j))=frac(beta_(h j),beta_(g i)) R(u_(g i)).
$
The limiting obstruction in #pt occurs when
three such directions are tangent to the line
$U+V=1$ through three corners.

We use the exact involution instead and
rescale its defining function by the small
number $mu$. On the three corners the required
jets will see three affine graphs over this
line. We prove their joint interpolation by
a dual argument. Coefficient growth in the
transverse directions is paid for by degree
loss in each variable. This makes a correction
for one pair of groups small at all the other
contacts.

For the moment take the two groups to be
tested. We treat untested triples and the
variation of the input charges after proving
the interpolation estimates. Write
$
              alpha_i=alpha_(g i), quad gamma_j=alpha_(h j)
$
in the local notation. They are positive
with bounds $P_0$ in both directions.


#pagebreak()
= Exact corner coordinates

At $(a_i,b_j)$ put
$
  x=U-a_i, quad v=V-b_j, quad
  G_(i j)=u_(h j)-u_(g i), quad l=gamma_j/alpha_i .
$
The normalized evaluations are
$
  frac(R(u_(g i)),h_g G_(i j))=x(1+h_h v/G_(i j)), \
  frac(R(u_(h j)),-h_h G_(i j))=v(1-h_g x/G_(i j)).
$
Thus the exact direction on page five is
$
                v=-frac(l x,1+tau x), quad
                  tau=frac(h_h l-h_g,G_(i j)).
$
Use $x$ and $v+l x/(1+tau x)$ for the
ordinary corners. At the three reverse corners
$j=2-i$ we can instead use $x$ and
$
        Y=L_(0)(U,V)-f_(i)(x), quad
        f_(i)(x)=L_(0)(a_i+x,b_j-frac(l_i x,1+tau x)).
$
Here $Y$ differs from the previous second
coordinate by the unit $1+chi U$. With
weights two and five on the first and second
coordinate, the ideal of zero jets is unchanged.

The following identity will keep all errors
uniform after dividing by $mu$,
$
   f_(i)(x)=d_i^*+e_i^* x
             -frac(l_i h_h e_i^* x^2,G_(i j)(1+tau x)).        quad (3)
$
Indeed the coefficient of $x^2/(1+tau x)$
in the substitution is
$l_(i)(tau (1+chi a_i)-chi)$.
The definition of $chi$ gives
$
           G_(i j)(tau(1+chi a_i)-chi)=-h_h e_i^*.
$
All these coordinates and their local inverses
are bounded by $P_0$ on disks of radii $1/P_0$
by the gaps. In (3) the remainder after division
by $mu$ is $O(P_0 rho)$ on such disks.

#pagebreak()
= Degree losses

Choose an integer $Q>=20$ divisible by four
with $epsilon(Q-2)>=2$. Put
$
               k=1000 Q, quad s=5k, quad d=3s-1.
$
The jet in any indicated coordinates $x,Y$
consists of $[x^p Y^r]$ for $2p+5r<=4s$.
Our cleared correction has bidegree at most
$(d,d)$ in $U,V$. Define
$
  m_q=cases(
       2 & quad q=2,
       frac(3q,2)-2 & quad q=Q-2,
       floor(frac(3 q,2)) & quad "otherwise"
  ) quad (0<=q<=Q).
$
We use $m_q$ as the loss in *each* degree.
In particular
$
   1+m_q-(3/2-epsilon) min(q,Q-1)>=epsilon .                  quad (4)
$
For $q=2$ the left side is $2epsilon$, for
$q=Q-2$ it is $epsilon(Q-2)-1$, and in other
cases it is at least $1/2$.

At small $mu$ we take independent polynomials
$S_q$ of bidegree at most
$(d-q-m_q,d-q-m_q)$ and use the sum
$
    P(U,V)=sum_(q=0)^Q
          mu^(-min(q,Q-1)) L_(0)(U,V)^q S_(q)(U,V) .              quad (5)
$
Here $P$ with arguments is a polynomial. Our
goal is to take arbitrary jets of (5) at all
nine corners with bounded coefficients of the
$S_q$ for bounded prescribed data. A large
coefficient of $P$ can then occur only in a
term of correspondingly lower degree, as in
(4).

First we prove a univariate interpolation
statement on $U+V=1$. We then treat data away
from this line by a residual surface estimate.

#pagebreak()
= Interpolation over one line

Use $a=(0,t,1)$ with $0<t<1$. Take three affine
functions
$
                 g_(i)(X)=D_i+E_i (X-a_i)
$
with $D_0=D_2=0$ and
$max_i max(abs(D_i),abs(E_i))=1$. We claim
that the polynomial
$
           sum_(q=0)^(Q-1) C_(q)(X) Z^q, quad
                  deg C_q<=2(d-q-m_q)                         quad (6)
$
gives arbitrary jets in
$
          x=X-a_i, quad y=Z-g_(i)(X), quad
               2p+5r<=4s, quad r<Q
$
at the three points, with $p,r$ the exponents
of $x,y$.

Suppose a linear functional on these jets
annihilates all choices in (6). Call its
coefficients $b_(i p r)$, using zero outside
the indicated range. Put
$
              M(X)=product_i (X-a_i)^(2s+1).
$
Represent the coefficients at each $r<Q$ by
$
    B_(r)(X)=M(X) sum_(i,p) frac(b_(i p r),(X-a_i)^(p+1)).
$
These are polynomials of degree less than
$6s+3$, the degree of $M$. At each $a_i$ the
polynomial $B_r$ is divisible by
$(X-a_i)^ceil(5r/2)$ by the bound on $p$.

For each $q<Q$ let $N_q$ of degree less than
$6s+3$ be given by
$
    N_q equiv sum_(r=0)^q binom(q,r) g_i^(q-r) B_r
                            mod (X-a_i)^(2s+1)                quad (7)
$
at each $i$, using the Chinese remainder
theorem. This is the change of coefficients
for $Z^q=(y+g_i)^q$ locally.

#pagebreak()
= Low degrees on the dual side

Apply the functional to $C_(q)(X) Z^q$. By
(7) it sums the finite residues of
$
                     frac(C_q N_q,M) dif X .
$
Thus the coefficient of $X^(-1)$ at infinity
in the rational function vanishes for each
$C_q$ of the allowed degree. Taking consecutive
monomials in $X$ gives
$
         deg N_q<=6s+1-2(d-q-m_q)=3+2q+2m_q .                 quad (8)
$
In particular the first three degrees are
bounded by $3,7,11$ and the general bound
is $5q+3$.

Invert the binomial change (7). At each $a_i$,
$
       ord_(a_i) sum_(l=0)^q binom(q,l)(-g_i)^(q-l) N_l
                                   >=ceil(5q/2).              quad (9)
$
Indeed this gives $B_q$ modulo the same
power in (7), and $ceil(5q/2)<=2s+1$.
If $N_0=0$ then all $N_q=0$ by induction.
For $q>=1$ the total required order
$3ceil(5q/2)$ exceeds (8), using the special
bound for $q=1$. In that case all $B_q=0$,
so the functional is zero.

Assume $N_0!=0$. Now
$
                         N_0 N_2-N_1^2=0 .                    quad (10)
$
In fact its degree is at most fourteen. At
each $a_i$, subtract the square of
$N_1-g_i N_0$ from
$
               N_0 (N_2-2g_i N_1+g_i^2 N_0).
$
This gives the same difference, vanishing
to order at least five by (9). The three
points force the identity.

#pagebreak()
= The affine obstruction

Write $f=N_1/N_0$. We have
$
                         N_q=N_0 f^q quad (q<Q).
$
This holds through $q=2$ by (10). Suppose
it holds up to $q-1$, where $q>=3$. At a node
$a_i$ the expression of (9) is
$
                  N_q-N_0 f^q+N_0 (f-g_i)^q .
$
Multiply by $N_0$. The last term becomes the
product of $N_(0)(f-g_i)$ and $N_(0)(f-g_i)^(q-1)$.
Its order is at least $ceil(5q/2)$ by (9)
at indices one and $q-1$. Thus
$
                      N_0 N_q-N_1 N_(q-1)
$
has that order at every $a_i$. Its degree is
at most $5q+6$ by (8), smaller than
$3ceil(5q/2)$ for $q>=3$. This proves the
induction.

The reduced denominator of $f$ to the power
$Q-1$ divides $N_0$, so $f$ is a polynomial.
Using $q=Q-2$ in (8) gives $deg N_q<=5q-1$,
hence $deg f<=4$. Now (9) at $Q-1$ shows
that $f-g_i$ has order at least three at
each corresponding $a_i$, since $deg N_0<=3$.
As the $g_i$ are affine, $f''$ vanishes at
three points and must be zero. Thus $f$ is
affine and agrees with every $g_i$. It vanishes
at zero and one, a contradiction to the unit
normalization. This proves surjectivity in (6).

The fixed degree loss exception at $q=2$ made
(10) possible. The other exception at $Q-2$
removed a possible degree five in this last
step.


#pagebreak()
= A residual surface estimate

Use the two-triple jet problem on page seven
of #pt, now with
$
        b_(2-i)=1-a_i, quad gamma_(2-i)=alpha_i
$
exactly. In coordinates $U,V$ the second
coordinate for the jet is
$V-b_j+(gamma_j/alpha_i)(U-a_i)$, equal to
$U+V-1$ at the reverse corners. Write
$H=U+V-1$. We claim that
$
        H^Q S_Q, quad deg_(U,V) S_Q<=(d-Q-m_Q,d-Q-m_Q)
$
gives arbitrary jets through weight $4s$ at
the six ordinary corners, and the jets with
$Q<=r$ through that weight at the three reverse
corners. Here degrees are bounded separately.
Indeed $H$ is a unit at ordinary corners. For
$S_Q$ we therefore need the original jets there
and jets through $4s-5Q$ at reverse corners.

We recall pages eight through fifteen of #pt.
Use the four blowups at each point with weights
two and five read on the last exceptional curve.
Let $E_1,...,E_4$ be total transforms over each
point and $J$ the pullback of $(1,1)$. Put
$
    B=4E_1+4E_2+2E_3+2E_4, quad
                       D_*=15J-sum B .
$
For every irreducible curve downstairs of
bidegree sum $h$ other than the line $H=0$,
its strict transform $C'$ satisfies
$
                     D_* dot C'>=h/40 .
$
Indeed the equality analysis in #pt leaves
only precisely this line, and the large degree
estimate there still holds. The line has
multiplicities $(1,1,1,0)$ at each reverse
corner and no others, giving intersection
zero. Its multiplicities follow by blowing
up the coordinate axis $H=0$.

#pagebreak()
= Positivity after subtraction

Take the divisor
$
  L'=k D_*+(1-Q-m_Q)J+
          frac(Q,4) sum_("reverse") B
                 -sum (6 E_1+4 E_2+2 E_3+E_4).
$
Every strict transform other than $H=0$ has
positive intersection. Indeed the last sum
costs at most $39h/2$, including the coordinate
lines by their separate calculation on page
fourteen of #pt. Also $k/40=25Q$ and
$m_Q=3Q/2$. On the strict transform of $H=0$
the intersection is
$
          2(1-Q-m_Q)+3(10Q/4-12)=5Q/2-34>0 .
$
Over a point put $k'=k-Q/4$ at reverse corners
and $k'=k$ elsewhere. The strict exceptional
curves have intersections $2,1,1,2k'+1$ as
in #pt. The square of $L'$ is at least
$
  2(15k+1-Q-m_Q)^2
      -9 ((4k+6)^2+(4k+4)^2+(2k+2)^2+(2k+1)^2)>0 .
$

Thus $L'$ is nef and big. By Kawamata–Viehweg
vanishing on the blown up surface $X$ (#kvan),
$
                        H^1(X,K_X+L')=0 .
$
The divisor $K_X+L'$ is $(d-Q-m_Q)J$ minus
the sum of the divisors
$
          (4k'+5)E_1+(4k'+3)E_2+(2k'+1)E_3+2k' E_4 .
$
Their final exceptional coefficients are
$20k'+17$. As on page fifteen of #pt, pushing
down the corresponding ideals, using the
degree-one Leray injection and the ideal exact
sequence gives arbitrary jets through $20k'$
in the indicated bidegree. This is precisely
the residual estimate.

The same argument on pages seven through
fifteen there applies unchanged with our
larger $k$ in both original interpolation
lemmas away from their stated obstruction.

#pagebreak()
= Rescaling the actual map

Suppose (1) holds and $mu<=n^(-C_0)$, for
$C_0$ sufficiently large after $A,epsilon$.
We first work at the original strengths.
For (5) evaluate all nine jets of page six.
Scale the output as follows.

- At reverse corners multiply each coefficient
  in transverse order $r$ by $mu^min(r,Q-1)$.
- At all other corners multiply every coefficient
  by $mu^(Q-1)$.

The scaled linear map from the $S_q$ has a
right inverse of norm at most $P_0$. We prove
this by comparing with a triangular matrix.
All comparisons use maximum norms and the
sizes here are fixed in terms of $epsilon$.

First take the reverse corners with $r<Q$.
This part of the scaling amounts to substituting
$
             L_0=mu Z, quad Z=frac(f_(i)(x),mu)+y.
$
The variable $y$ now measures $Y/mu$ for
page six. Thus $U=a_i+x$ and
$
             V=frac(1-U+mu Z,1+chi U).
$
By (3) replace $frac(f_(i)(x),mu)$ by
$
          g_(i)(U)=frac(d_i^*,mu)+frac(e_i^*,mu)(U-a_i),
$
and replace $V$ in the $S_q$ by $1-U$.
These changes cost $O(P_(0)(rho+mu))$ in the
jet matrix by Cauchy estimates on inverse
polynomial disks. The term with $q=Q$ has
an extra factor $mu$ and can be discarded at
this accuracy. This leaves exactly (6), with
$
                        C_(q)(U)=S_(q)(U,1-U).
$
Every indicated $C_q$ can occur, by restricting
forms on the product to the line, or simply
by representing $U^j$ as $U^a (1-V)^(j-a)$
there within the degree bounds. The unit
normalization holds by page three.

#pagebreak()
= The rest of the map

In the remaining rows every input column in
(5) has net power of $mu$ at least zero after
scaling. All entries are bounded by $P_0$.
For the column $S_Q$ the net power is zero.
Its matrix is within $O(P_(0)(rho+mu))$ of the
residual problem on page eleven. Indeed,
$
   b_(2-i)=1-a_i+O(P_(0)(rho+mu)), quad
   gamma_(2-i)=alpha_i+O(P_(0)(rho+mu))
$
by page three. Set these equalities exactly
in the comparison, replace $L_0$ by $H$,
and drop the terms with $tau$ in the second
coordinates on page six. All replacements
have the asserted accuracy on fixed inverse
polynomial disks. At reverse corners we are
taking the actual $Y$ derivatives here with
the scaling constant $mu^(Q-1)$, independent
of their order.

Thus the comparison map is triangular. First
use (6) for the low orders, then the residual
map for the rest, retaining the bounded
lower left block. Each diagonal map has a
right inverse with norm at most $P_0$ by
the compact semialgebraic argument on page
fifteen of #pt. In the first block the affine
functions are normalized, with zero values at
the two endpoints for the corresponding
nodes. In the second block use the positive
weights and the exact reverse relations. The
required sizes and gaps depend only on $A$,
and all degrees only on $epsilon$. The same
bound therefore holds for a right inverse
of the triangular matrix.

All powers here are independent of $C_0,B_0$.
Take $C_0$ and then $B_0$ large enough to
invert the perturbation by a Neumann series.
This proves the asserted bound for the scaled
map, also giving bounded $S_q$ for ordinary
bounded data since $mu<=1$.

#pagebreak()
= Other pairs of groups

If $mu>n^(-C_0)$ and $B_0$ is sufficiently
large after $C_0$, then
$
    max(abs(t_g+t_h-1),max_i abs(l_i-1))
                                   >=n^(-C_0)/2 .
$
Use one polynomial $P(U,V)$ of bidegree
$(d,d)$ instead of (5). There is no output
scaling. Use the original two-triple lemma
of #pt for the linear coordinates, with
these bounds on the reverse data. All changes
to the coordinates of page six cost
$O(P_0 rho)$ in this matrix since $tau,chi$
are $O(P_0 rho)$, using also that the second
coordinate in reverse corners is multiplied
by $1+chi U$. This gives a right inverse with
bound $P_0$ for the exact map by the same
perturbation argument.

We make the same case apply to any pair
involving an untested triple. On levels
that are complete with $abs(d_l)<n^(-D)$,
use the weights on page three regardless of
the triple. Elsewhere in the triples choose
$alpha_(g i)$ freely in $[1,2]$ and set
$beta_(g i)=e_g alpha_(g i)$. Indeed only
small even parts at complete levels will
require their actual slope in the argument.

Choose each free $alpha$ at distance at least
$n^(-3)$ from all prescribed and all previously
chosen values. This is possible by deleting
intervals of total length $O(n^(-2))$. Thus
for any pair with an untested group some
$abs(l_i-1)>=1/P_0$. Fix $C_0$ sufficiently
large for this use as well.

All fixed-size inverses so far use the
original strengths. The next step assembles
the rational function for the entire list.


#pagebreak()
= A symmetric rational function

Use
$
     T_(g)(z)=frac(z-c_g,h_g), quad
                  M_(g)(U)=product_i (U-v_(g i))^s .
$
For groups $g<h$ take
$
     F_(g h)(z,w)=
        frac(P_(g h)(T_(g)(z),T_(h)(w)),
                      M_(g)(T_(g)(z)) M_(h)(T_(h)(w)))
$
with polynomial (5) or the unscaled polynomial
of page fifteen. Use one term $F_g$ of the
same form with both groups equal to $g$,
and a symmetric polynomial of bidegree at
most $(d,d)$ in that case. We set
$
 cal(B)=1+sum_g F_(g)(z,w)
               +sum_(g<h)(F_(g h)(z,w)+F_(g h)(w,z)).         quad (11)
$
This is rational in the monic coefficients
of $R$, with no poles except possibly on the
lines $R(u_l)=0$ of the participating levels.
Indeed one can clear by the product of
$R(u_l)^s$ to obtain a symmetric polynomial
in the roots. There is no singularity from
choosing roots even at a double root.

Between groups take the jet of
$
                         M_(g)(U) M_(h)(V) cal(B)
$
with $x,Y$ as on page six, assigning $z$ to
group $g$ and $w$ to group $h$. Within a
group use the same clearing with both groups
equal and take the three unordered contacts.
Choose one orientation of the roots there,
using the same formulas of page six with two
different levels of the one group.

In all cases require these jets through weight
$4s$ to be zero. The diagonal part of the
cross-group system from its own oriented
$F_(g h)(z,w)$ is exactly the map solved above.
We check the remaining parts.

#pagebreak()
= Within a group

The monic normalized quadratic within group
$g$ is
$
             A(v)=frac(R(c_g+h_g v),h_g^2)
                              =(v-U)(v-V).
$
A polynomial of degree at most $d$ in its
coefficients gives a symmetric polynomial
of bidegree at most $(d,d)$ in $U,V$.
For two different levels $a_i,a_j$ in this
group use coordinates
$
            A(a_i), quad A(a_j)-frac(beta_j,beta_i) A(a_i)
$
where $beta_i,beta_j$ are the assigned weights.
The one-triple lemma of #pt gives a right
inverse with bound $P_0$ for the simultaneous
jets at the three contacts in these coordinates.

This still holds using the normalized root
coordinates of page six. Indeed the first
coordinate is $x$ times a unit and the second
is the indicated second coordinate there
times a unit by the formulas for the two
evaluations, with $G_(i j)=h_(g)(a_j-a_i)$.
Here use $l=beta_j/beta_i$, $tau=(l-1)/(a_j-a_i)$
and the ordinary choice $v+l x/(1+tau x)$.
These formulas have bounds $P_0$ for the units
and reciprocals on inverse polynomial disks.
Both changes and inverses preserve the ideal
of functions with zero weighted jet by
substitution, with $P_0$ costs for the fixed
orders.

This proves the diagonal assertion for $F_g$.
On each of these within-group charts all
normalized variables for group $g$ are bounded
by $P_0$. On each cross-group chart the
same holds for its indicated active variables.
All remaining root and group combinations
have normalized variables of modulus at least
$1/(P_0 rho)$ by the separation in the
hypotheses. These estimates hold throughout
disks of radii $1/P_0$ in the stated local
coordinates.

#pagebreak()
= Interactions between groups

Consider the map from all the input polynomial
coefficients to all required jets. For the
small-$mu$ pairs these are the coefficients
of $S_q$, and the outputs are scaled as on
page thirteen. Other inputs and outputs are
unscaled. Every nondiagonal term, including
a reversed assignment of two different groups
to the roots, has at least one inactive
normalized variable from page seventeen.

On the disks used there, after the local
clearing, any active denominator in this
term has been removed. The other variable,
say $V'$, is inactive and
$
              1/abs(V')<=P_0 rho .
$
For a term from (5) with coefficient norm
at most one, the contribution of this variable
has decay at least $abs(V')^(-1-m_q)$ by the
degree loss. If both are inactive the other
one has decay as well. Including the input
scaling, the resulting bound is
$
       P_0 rho^(1+m_q) mu^(-min(q,Q-1))
                                          <=P_0 rho^epsilon
$
by (1), (4). An unscaled polynomial instead
gives $P_0 rho$. Thus all nondiagonal entries
are $O(P_0 rho^epsilon)$ by Cauchy estimates,
also after any output scaling since it costs
at most one. There are $O(n^2)$ groups of
equations and all sizes per group are fixed.

Take $B_0$ sufficiently large, still after
only $A,epsilon$. A right inverse of the
diagonal map has norm at most $P_0$. Composition
with this inverse and a Neumann series now
give a right inverse for the simultaneous
scaled equations with bound $P_0$. The
right hand sides from the one in (11) are
bounded by $P_0$ after the stated clearings
and scalings.

The estimate uses degree loss in *both*
variables even when just one group is
inactive. An unweighted inverse estimate
alone would not give this conclusion.

#pagebreak()
= Moving the input

Use the perturbation of the charges on page
sixteen of #pt with the same definition of
the amplitude $sigma$. We are now in the
case $sigma>0$. Move each prescribed $beta_l$
as there by the holomorphic power $2/3$ of
the relative odd strength, keeping the free
ones fixed. Keep the original positive $mu$
in the scalings and the choices of maps.
In particular the polynomial $L_0$ is unchanged.
Use the exact varying second coordinates of
page six for the jets.

On inverse polynomial input disks all entries
and their first input derivatives are bounded
by $P$. Indeed the weights and their reciprocals
have polynomial bounds. The powers of $1/rho$
and of $1/mu$ where used cost fixed polynomials
by the lower bounds. All orders in the jets
are fixed and their defining functions are
holomorphic on inverse polynomial disks
after clearing. This also follows directly
from the coordinate formulas and Cauchy
estimates. Thus by taking smaller inverse
polynomial radii we retain all right inverse
bounds up to a fixed factor. More explicitly,
if $B$ is the original scaled right inverse
and $A'$ the varying map, take
$
                          B(A'B)^(-1)
$
with $norm(A'B-I)<1/2$. This gives holomorphic
coefficients in (11) and still costs $P_0$ for
the input polynomials before the factors in
(5). Taking still smaller disks for use in the
count costs only $P$ in the density estimate
of #pt.

The freedom at a level with $abs(d_l)>=n^(-D)$
is justified by using $K>D$ in the exclusion
on page eighteen there. Such a level cannot
participate in any case requiring the real
slope estimate. Neither can a singleton.

#pagebreak()
= Bounds away from the contacts

We verify (15) of #pt for (11). Recall its
quadratic $R(v)=v^2+(1-2Y)v+D$, with $Y,D$
now position coordinates. At physical points
$D=X^2+Y^2+Z^2$. Write
$
       S=max(1,abs(X),abs(Y),abs(D)), quad
                d_*=min_T abs(R(T^2)-2X T)/S
$
here for the distance parameter called $d$
there. The letters $z,w$ continue to denote
the two roots.

At physical points
$
             R(u_l)=u_l+(Y-u_l)^2+X^2+Z^2>=S/P_0 .
$
Indeed for bounded $D$ use $u_l>=n^(-A)$ and
for large $D$ use $abs(Y)<=sqrt(D)$. Both
root distances to $u_l$ are then at least
$1/P_0$ since their product is $R(u_l)$ and
each is $O(S)$ by the quadratic root bound.
Thus both variables in every correction are
inactive. By page eighteen,
$
                       abs(cal(B)-1)<=P_0 rho^epsilon<1/2 .
$

On the selected lifts of pages seventeen and
eighteen there, every $abs(R(u_l))>=S d_* /2$
and all but at most two are at least $S/P$.
All actual coefficients in (11) cost at most
$P$. A fraction in an individual root can be
bounded by a constant times this cost times
$
                 product_i max(1,abs(T_(g)(z)-v_(g i))^(-s))
$
for its group. This uses the degree bound
when the variable is large. For an exceptional
level, the cost from one or both assigned
roots is at most $P d_*^(-s)$ by the product
and the upper root bound. For the other
levels the same argument costs $P$ in total
within each term, since there are at most
six levels per term. Hence
$
                       abs(cal(B))<=P d_*^(-2s).
$

#pagebreak()
= Contact decay and the count

In the case of (13) on page nineteen of #pt
both active levels belong to triples and have
the prescribed moving weights. The roots are
within $P d_*$ of the respective levels by
(12) there and separation. Thus $abs(x)<=P d_*$
in our contact coordinates. The second
coordinate has modulus at most $P d_*^(5/2)$
by (13) there, since it differs from the
linear combination of the two evaluations
by a unit and normalization with cost $P$.
This holds also in one triple by page seventeen.

The cleared function is bounded by $P$ on
the local disks and has zero jets through
weight $4s$ by construction. Therefore its
modulus is at most $P d_*^(2s+1/2)$ by Taylor
expansion and Cauchy estimates as on page
twenty-four there. There are two small factors
in the cleared denominator, each with reciprocal
at most $P/d_*$ before the power $s$. All
other reciprocals cost $P$. We obtain
$
                         abs(cal(B))<=P sqrt(d_*).
$
This completes the estimates replacing (15)
there.

Use pages twenty-five through thirty-nine of
#pt with this rational function, our fixed
$s$ and $c_*=1/(100000 s)$. The nonreal
argument uses the separation between triples,
the normalized gaps and real strengths, with
no restriction on relative shapes or slopes.
The cutoffs and averaging require only the
three bounds just proved, holomorphic variation
and disk radii bounded below by inverse powers.
All these conditions hold. The site-plane
bound and the isolated-real bound in the
exact opposite case are unchanged. This
proves (2).

The small factors in the proof still rely
on tight triples. In particular we have no
estimate here for the general parabolic array.
