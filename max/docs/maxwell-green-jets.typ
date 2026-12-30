#set document(title: "Jet tests throughout a Coulomb Green domain")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.1pt, lang: "en")
#set par(leading: 0.74em, spacing: 1.04em)
#show heading: set text(fill: rgb("#18494a"))
#let gc = link("maxwell-green-charts.typ")[Green domain estimate]
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let jt = link("maxwell-jet-tiers.typ")[jet argument]
#let tr = link("maxwell-tiers.typ")[tier argument]
#let inv = link("maxwell-jet-invariant.typ")[harmonic jet test]
#let jc = link("maxwell-jet-clearance.typ")[clearance lemma]
#let td = link("maxwell-transfer-depth.typ")[depth comparison]
#let grad = math.nabla
#let Re = math.op("Re")
#let Im = math.op("Im")
#let diam = math.op("diam")
#let pol = math.op("poly")
#let dc = $frac(Delta,2pi)$
#let card = math.op("card")

= Jet tests throughout a Green domain

The #gc puts many physical equilibria in one
component where the sum of their Green functions
is large. We ask what this entails for the jets of
the field *at other points of the component*.

*Result.* A single successful jet test anywhere
in such a component forces a small bound on its
spatial diameter. This includes points far from
the real locus and allows arbitrary signs for
the continued distance roots. We also bound a
weighted integral of the negative logarithm of
the field on the set of successful tests.

The test uses derivatives of a few partial sums
of the field. We give the precise alternative
at points close to the null cone of the inverted
position. For real charges on real charts the consequence
is smallness of the low derivatives, with weights
near the sites.

We use the subharmonic sign tests of the
#jt. We check their application to *small* field
on the polar curve with the original charges.
A stopping argument transfers the tests from
a complex point back to the physical starts.
It uses a ball in the spatial variable, without
an inverse function radius on the polar curve.

These are paper results. We do not exclude the
possibility that the test fails throughout
a large component.

#pagebreak()
= Setup

Use $n>=4$ real sites $p_i$ of norm at most one
in three dimensions. Suppose the least singular
value of any four distinct columns among
$
                 (1,p_i,norm(p_i)^2), quad (0,0,1)
$
is at least $e^(-L)$, $L>=log(n+2)$. The nonzero
charges may be real or complex. Normalize
$abs(q_1)=max_i abs(q_i)=1$ and write
$D_i=-log abs(q_i)$. Let $N$ count distinct real
equilibria off the sites for
$
       F_"phys" (x)=sum_i q_i (x-p_i)/norm(x-p_i)^3 .
$
In the notation of the #pa put
$
 b_i=p_i-p_1, quad u=z dot z, quad d_i=z-u b_i, \
 v_i^2=G_i=1-2b_i dot z+norm(b_i)^2 u!=0, quad v_1=1, \
 C_i=(d_i,z times b_i), quad H=sum_i q_i C_i/v_i^3, \
                         s_i=-log abs(G_i).
$
Products are bilinear and norms Hermitian.
Work on the normalization $Y$ of the polar curve
of that estimate. Take one start $P$ per real
equilibrium over $z=(x-p_1)/norm(x-p_1)^2$,
$v_i=norm(x-p_i)/norm(x-p_1)$.

Use a regular $1<r<2$, $Omega={norm(H)<r}$ and
$
 g(Q)=sum_P G_Omega (P,Q), quad
                    lambda=log frac(r,norm(H)) .
$
Use positive Green functions with singularity
$-log abs(t)$ in a local parameter at the pole
and value zero between components. Then
$g<=lambda$ by page four of the #gc.

#pagebreak()
= The test

Use an integer $k>=1$ and a real $J>=L$.
Write $pol(k)$ for changing upper bounds by
absolute polynomials in $k+2$. Take integers
$a>=2$, $N_0>=1$, both $pol(k)$, and form
$
 R_j=a^j J, quad T_j={i:D_i<=R_j} quad (1<=j<=N_0), \
                         H_*=R_(N_0) .
$
Use the jet in $w$ at zero of
$
 f_T (w)=sum_(i in T) q_i
     frac(d_i+u w,(G_i+2d_i dot w+u w dot w)^(3/2)),
$
with the roots continued from the actual $v_i$.
For $I$ use the polynomial vector of the
#inv at order $k$, with its least allowed
truncation order. Thus its entries are the same
jet polynomials at real or complex points. Put
$
 S=frac(log abs(u),J)+sum_(j=1)^(N_0)
        frac(log norm(I(f_(T_j)))_infinity,R_j) .            quad (1)
$
The norm in (1) is the maximum of the component
moduli. Use $log 0=-infinity$. Call the test
successful if
$
                          S>=-P_0 (k),                        quad (2)
$
where $P_0>=2$ is a fixed polynomial. We choose
it large enough for the real implication below.

This is the maximum over the component choices
of (6) in the #jt. We will specify the order
of all choices. In particular the same test
works for all the components under consideration.

#pagebreak()
= Diameter bound

There are choices as above and a sufficiently
large absolute polynomial $p=p(k)>=1$ with the
following bounds. Use
$
 m_*=card {i:D_i<=P_8 (k) H_*}, quad B=m_*^(2/3) L+H_*, \
                  E=exp(p(B+sqrt(n L B))), \
          R=e^(C L), quad rho_*=exp(-p H_*) ,
$
where $P_8$ is the fixed polynomial on page twelve,
$card$ means cardinality and $R$ is taken large
enough for $norm(z)<=R/10^6$ on $overline(Omega)$.
There is a regular level $b<=p H_*$ with $b>=1$
specified below.

*Theorem.* Let $F>b$ and take $U=g$ or $U=lambda$.
If the test succeeds at any point in the closure
of a component $C$ of $lr({U>F})$, then
$
   min(rho_*,diam_z C)<=12 R exp(-(F-b)/E) .                quad (3)
$
Here $diam_z$ uses only the three complex spatial
coordinates. When the right side is less than
$rho_* /2$, this component also contains at most
$E$ physical starts. The boundary of $C$ need
not be regular.

In particular, if a component containing a
physical start reaches two sufficiently small
squared distances, the test fails everywhere
on its closure once the right side in (3)
is sufficiently small. We quantify this below.

The level required in (3) depends only on the
number of sites, the margins and the test.
No upper bound on the logarithmic charge
depths or on $N$ is used.

#pagebreak()
= Two potential estimates

Choose $b$ regular for both $g$ and $lambda$.
Use either row of the table
$
  mat(
    V, l, nu;
    {g>b}, g-b, sum_P delta_P;
    {lambda>b}, lambda-b, dc log norm(H)
  ) .
$
Here and below a Laplacian used as a measure
includes the conformal area element. In both
cases $l$ is the potential of $nu$ in $V$.
The measure in the second row includes every
multiplicity of the minimum vanishing order of
the field entries on the curve, and may have
a continuous part.

At *each* point $Q in V$ satisfying (2) we have
$
     integral_V min(1,G_V (P,Q)) dif nu(P)<= E .             quad (4)
$
A packet $cal(P)$ specifies one open half-plane
through zero for each $v_i$. For any one such
packet and any smooth subharmonic function
$0<=w<=1$ on a neighborhood of $overline(V)$
on the normalized curve, we have
$
 integral_(V inter cal(P) inter {S>=-P_0 (k)}) l dc w <= E .    quad (5)
$
For example take $w=norm(z)^2/R^2$. We may also
use a translated or anisotropically scaled
logarithm of a norm, regularized to be smooth,
dividing by its oscillation and shifting into
the unit interval.

The truncation in (4) is necessary at a pole.
There is no truncation of $l$ in (5).

#pagebreak()
= Size of the parameters

Choose $k,J$ as above. The test and the estimates
have
$
                  H_*<=exp((k+2)^C) J                        quad (6)
$
for an absolute $C$. For example take
$
 L=O(log n), quad J=n^(2/3)L, quad
              1<=k<=(log n)^c
$
for sufficiently small fixed $c>0$. Then
$b<=n^(2/3+o(1))$ and $E<=exp(n^(5/6+o(1)))$.

Use a regular $F$ between $exp(n^(9/10))$ and
twice that value. For either $U$, *every*
component of $lr({U>F})$ with diameter in $z$
at least $exp(-n^A)$ for any fixed $A>0$ fails
the test on its whole closure, for large $n$.
Indeed $F/E$ exceeds any fixed power of $n$.
This applies to nonreal points as well.

If $N>=exp(n^(19/20))$, Theorem 2 of the
#gc supplies such a component
containing a piece in a ball about a real point,
with at least $N e^(-O(L))$ starts and projected
area at least $e^(-O(L))$ in one coordinate.
There is an interval of length $e^(-O(L))$ in
the projection of that piece on a real or
imaginary coordinate, by connectedness and the
area bound. The area estimate alone imposes no
comparable lower bound for the radius of a disk
of regular values, or for the separation of the
projected starts. For instance an open unit
disk punctured on an arbitrarily fine finite mesh
remains connected with the same area. This only
illustrates the limitation of the area datum.

#pagebreak()
= Basic bounds on the graph

We record the hypotheses for applying the two
rows of the table. On $norm(H)<=2$,
$
        norm(z)<=R/10^6, quad s_i<=C_2 (L+D_i) .               quad (7)
$
This is (4) of the #pa. Use large enough absolute
$C_2$ and $R$. Throughout $norm(z)<=3R$ at most
three $s_i$ exceed $(g_0-1)L$ for a suitable
fixed large integer $g_0$, by the four-column
estimate there. This assertion allows zero
squared distances, interpreted as infinite depths.

The set $norm(H)<=2$ on the normalized curve
is compact and $H=0$ is finite there. Thus in
the second row $nu$ has the indicated point
masses plus a smooth density near each zero.
Indeed after removing the common power of
a local parameter the tuple is nonvanishing.
These facts give the Green representation
on page five by subtracting the potential and
solving the homogeneous Dirichlet problem.

For either $V$ let $mu$ be the outward flux of
$-l$ divided by $2pi$. The packet bound is
$
                        mu(cal(P))<=(1+b)e^(C L) .          quad (8)
$
Use pages four and five of the #gc for $g$, and
(4) on page five of the #td for the field level.
The latter bounds the full flux at small radii.

#pagebreak()
= How the sign tests are used

We detail the following input from the #jt,
with the changes for a small residual. Use a
*disk packet* specifying
$
               abs(v_i-w_i)<=abs(w_i)/8, quad w_i!=0
$
except at up to $D_*$ free indices, where
$D_*=ceil(pol(k)(B+sqrt(n L B)))$ with a fixed
sufficiently large polynomial. Allow all labels
to be free if this exceeds $n$.

On the normalized curve, for each input disk
packet there is a continuous nonnegative test
$h$, subharmonic on a neighborhood of $overline(V)$,
such that

+ $h>=1$ throughout the packet there wherever
  $S>=-P_0 (k)-1$,
+ its supremum and the number of disk packets
  needed to cover its positive set are at most
  $
                   M=exp(pol(k)(B+sqrt(n L B))) .            quad (9)
  $

Every disk packet is covered by $4^(D_*)$
packets of open half-planes. Hence for any
such test,
$
            integral_(partial V) (h+h^2) dif mu <= E         quad (10)
$
by (8), taking the polynomial in $E$ sufficiently
large. We use varying absolute polynomials in
(9) and only one final polynomial in the theorem.

We next verify the input, including the dependence
of the threshold $b$ and all applications of the
field equations. We do not use the trace or
perturbation argument for moving charges.

#pagebreak()
= Choosing the cores

Fix a component $sigma_j$ of $I(f_(T_j))$ for
each $j$. Let $S_sigma$ denote (1) with those
component moduli. As on page five of the #jt,
there is a polynomial $P_1 (k)$ bounding the sum
of positive parts in (1) and in $S_sigma$ under
(7), independently of $a,N_0$.

Indeed write $s(T)=max_(i in T)(s_i)_+$.
Binomial expansion and the #inv give upper bounds
$
                       exp(pol(k)(L+s(T)))
$
on both the components and the coefficients of
the jet through the order in the #jc. In summing
the logarithms use
$
 sum_j frac(L+s(T_j),R_j)
 <=(g_0+1)sum_j frac(L,R_j)
      +sum_(i:s_i>g_0 L) s_i sum_(j:R_j>=D_i) 1/R_j .
$
The last sum has at most three terms before
the geometric summation. Also $abs(u)<=R^2$.

Choose $P_0$ sufficiently large as specified
for real points at the end. If
$
                     S_sigma >= -P_0 (k)-4 ,                 quad (11)
$
then $abs(u)>=exp(-pol(k) J)$ and the sum of
the negative parts in magnitude is bounded by
$P_0+P_1+4$. For any prescribed polynomial
$P_6 (k)>=1$ there is a $j$ with
$
 s(T_j)<=R_j/P_6, quad abs(sigma_j)>=e^(-R_j/P_6)             quad (12)
$
provided the following choices are made.

#pagebreak()
= A transverse estimate at a restart

Use $a>10(C_2+g_0+1)P_6$ and
$N_0>3+P_6 (P_0+P_1+4)$. A label witnessing
failure of the first bound in (12) must have
$s_i>g_0 L$ and cannot witness a later failure
by (7). This and the bound on negative parts
prove (12). Take $P_6$ and then $a$ sufficiently
large as polynomials in $k$ for the estimates
below. Take the least permitted $N_0$. These
choices give (6).

For any active set $I'$ containing $T_(N_0)$
with $s_i<=2H'+2$ on $I'$, $H'>=H_*$, put
$
     cal(F)=sum_(i in I') q_i C_i/v_i^3
$
and let $f$ be its first three components.
Under (11), each of the lists
$
 cal(F), quad (G_o,d_o times f), quad (G_o,G_s)              quad (13)
$
has the minor of page ten of the #jt, for
distinct extra sites outside $I'$. More precisely
for some $K_0=pol(k)$ and $Q=10^6 (K_0+2)^2$,
there is a real orthonormal two-frame in the
$z$ coordinates on which the Taylor matrix through
order $Q$ of monomial multiples of that list
has a minor of size $binom(Q+2,2)-K_0$ and
modulus at least $exp(-pol(k) H')$. Use all
multipliers through degree $Q$. The frames and
the minors may differ between the lists.

#pagebreak()
= The ordinary chart used in (13)

For clarity the coordinates in the #jc require
no real center. At a point of (11) take
$
 x=p_1+z/u, quad r_1^2=1/u, quad r_i=r_1 v_i .
$
Then $(x-p_i) dot (x-p_i)=G_i/u$ and $f_T (w)$
is the ordinary field at $x+w$ for the continued
roots, multiplied by the *constant* $r_1$.
These formulas do not require any equation for
the full field. All of $norm(x),abs(r_1),abs(1/r_1)$
are bounded by $exp(pol(k)J)$.

Apply the #jc at the core of (12), using as
individual added poles the at most three
$i in I' without T_j$ with $s_i>g_0 L$.
The other added terms together have jet through
the required order bounded by
$
                         exp(-R_j+pol(k)J)
$
by (7) and their ordinary squared distance lower
bound $e^(-C L)$. The same upper bound holds for
each added amplitude $r_1 q_i$. The two logarithmic
bounds on pages two and three of that lemma
are $P_7 (k)(J+R_j/P_6)$ and $pol(k)H'$, respectively,
with $P_7$ fixed before $P_6,a$. This uses
(12), the core coefficient bounds, and the
active clearance $s_i<=2H'+2$.

Take $P_6$ large after $P_7$ and that lemma's
polynomial, then $a$ large, using $J<=R_j/a$.
The inversion and the unit ratio of moving to
constant $r_1$ have the bounds on page nine of
the #jt. This gives exactly (13).

#pagebreak()
= Size of the residual

Follow pages eleven to seventeen of the #jt.
Choose a sufficiently large polynomial integer
$A=A(k)$ as there. With an absolute integer
$H_0>=10^30 (g_0+C_2+1)$ use
$
 H_(l+1)=ceil(100(C_2+1)A H_l) quad (0<=l<3), \
 I_l={i:D_i<=A H_l H_*}, quad I_*=I_3 .
$
Here $l$ indexes the tiers. Choose $b$ regular
for both potentials between $2 A H_3 H_*+3$
and $2 A H_3 H_*+4$. This is within $p H_*$
for the final polynomial. Throughout a neighborhood
of either $overline(V)$ we have
$
                       norm(H)<e^(-A H_3 H_*) .             quad (14)
$
We apply the construction to this open small
field range on the normalization, using the actual
roots there with fixed $q_i$.

By (7) some $l$ has $s_i<=H_l H_*$ for $i in I_l$.
Witnesses to failure are distinct as on page
eleven there, with at most three available.
In this tier take $I'=I_l$, $H'=H_l H_*$,
$epsilon=e^(-A H')$. Every inactive strength
has modulus at most $epsilon$.

The sign construction on the active graph uses
$m_* = card(I_*)$, so $P_8=A H_3$ on page four.
One may always replace $m_*$ by $n$ in $B$.
We explain the
restart mechanism and where (14) suffices in
place of the full equations.

#pagebreak()
= The cutoff and the score

Use the potential $cal(P)=Psi+X S_sigma$ of
page twelve of the #jt. To recall the parameters,
take $M_0=pol(k)$ an integer at least $10H_3$
bounding $t_i=s_i/H_*$ on $I_*$ by (7), and
put
$
 c_l=(10^4 M_0^2)^(3-l), quad
 Psi=sum_(i in I_*) c_(l(i))(t_i-g_0)_+^2, \
                       X=10^30 c_0 M_0^2 ,
$
where $l(i)$ is the first tier including $i$.
Then $0<=Psi<=3 c_0 M_0^2$. Round the active
positive parts and $S_sigma$ as there for
assigned starts with $cal(P)>=-X(P_0+1)$.
The parameter called $M$ there is an integer
of order $10^6 c_0 M_0$. There are at most
$exp(pol(k)L)$ choices of tier and rounding.

The cutoff tuple $A_0$ of page thirteen there
uses only active variables. It includes $z/R$,
the inverse active squares scaled by $e^(-2H')$,
the additional inverse core bounds from (7)
and a holomorphic monomial realizing the rounded
tangent to the score. Its exponents are integral
since $H_* /R_j$ and $H_* /J$ are integers.

By (16) to (19) there, on the supported region
of a local test, condition (11) holds, and
$cal(P)$ rises by at least $1/3$ above the
assigned values on the collar
$1/200<=norm(A_0)<1/100$. These bounds use
(7) and the square remainder for $Psi$, with
$P_2$ there replaced by $P_0+1$.

#pagebreak()
= The contact terms

Write $J'$ for the inactive labels with
$s_i>=g_0 L$. Put $lambda_i=q_i/v_i^3$ and
$
             W_D=(and.big_(i in D) C_i) and cal(F)
$
for $D subset.eq J'$, with $W_emptyset=cal(F)$.
In the proof on pages twenty-two and twenty-three
of the #jt the expansion becomes
$
 cal(F)=-sum_(i in J') lambda_i C_i+O(e^(C L) epsilon) .   quad (15)
$
In fact every omitted term outside $J'$ has
this bound even after summation. The full
field in (14) also fits the error for *every*
tier. For at least two labels in $J'$, the
column estimate on page twenty-two of the
#tr uses only geometry and (7). Hence
$
 abs(lambda_i)<=e^(C L)(norm(W_D)+epsilon)
                    quad (i in J' without D)                 quad (16)
$
in that case. There is no requirement on an
individual column at its vertex.

Use $d=0,1,2$ for the number of selected inactive
contacts, and scales $T_d=Z_d' H'$ of page
seventeen of the #jt. The $Z_d'$ are successively
large polynomials in $k$, with $A$ large after
$Q Z_2'$. In particular $e^(C L) epsilon$ is
negligible even at the last threshold. These
choices are possible as stated on page nineteen
there. The extra costs from $A$ in the derivative
estimates are logarithmic.

#pagebreak()
= Launches and changes of stage

At stage $d$ use the open restrictions
$
 s_i>g_0 L quad (i in D), quad
            norm(W_D)<2 e^(-2 Q T_d), quad card(D)=d .
$
The profile (21) on page eighteen of the #jt
uses one coordinate of each $W_(D without {i})$
in addition to a minor in (13). At profile
at least $e^(-T_d)$ these products have norms
at least $e^(-T_d)$. By (15), (16),
$
 abs(lambda_i)>=e^(-2 T_d), quad
 abs(G_i)<=(2n epsilon e^(2 T_d))^(2/3) quad (i in D) .
$
Indeed the unselected terms in $J'$ are negligible
by (16) or absent. Thus the relevant list of
(13) has norm at most $e^(-Q T_d)$ here, and a
positive contribution cannot reach $s_i=g_0 L$
for $i in D$.

On exit with $norm(W_D)>=e^(-2 Q T_d)$ some
new $i in J' without D$ has
$abs(lambda_i)>=e^(-3 Q T_d)$ by (15).
Use the same rule at a start above threshold.
These are exactly the comparisons for passing
to a later stage, including skipped stages.
The bounds on each new omitted product use
(16) or the preceding exit for a singleton.
For three contacts the terminal balls on page
twenty-three there still separate the chosen
branches from their ball boundaries. Their
lower bounds for the three $abs(lambda_i)$
follow by (15), (16) with the same error, and
the inverse bounds for the three squares use
only the geometry.

#pagebreak()
= Subharmonicity on the polar curve

For the other stages use pages eighteen to
twenty-one of the #jt, with the candidate
construction on pages thirteen to twenty-one
of the #tr. We specify the transfer.

+ The two scalar certificates and the nearby
  candidate require the list bound just checked,
  the profile lower bound and the Taylor estimates
  on the active graph. They are pointwise in the
  actual center. Neither vanishing of $H$ nor
  differentiation of a solution identity is
  used in translation or contraction.
+ The auxiliary curve and the strip carrying
  the inactive signs are built on the active
  graph, with the same fixed active coefficients.
  Thus the energy and trajectory bounds are
  unchanged, at cost (9). At launch at most
  three inactive signs have to be omitted for
  $s_i>=g_0 L$. This uses (7) at the original
  scale $L$, not clearance at $H_*$.
+ Where a candidate contributes, it is unique
  on the specified local active branches with
  the margins on page fourteen of the #tr.
  The projection to its curve parameter is
  regular at the candidate. Consequently the
  candidate and the transported signs depend
  holomorphically on the actual point in $Y$,
  by composition with that parameter. The
  parameter need not have nonzero derivative
  on $Y$. The square root used for the transport
  is the one near one of the ratio of the squared
  distances.

The boundary margins there give continuity and
subharmonicity after zero extension, including
at points above singularities of the polar curve.

#pagebreak()
= Gluing the tests

The band and contact inductions on pages
twenty-one to twenty-three of the #jt now use
the same maxima and sums. The only comparisons
at the actual centers involving the field
equations were (15) and its consequences above.
The active cutoff and the profile give (11)
at every required restart. The number of free
indices stays within the same allowance. Each outgoing disk
packet uses the new discarded labels as its
free set, with new disks on the active indices.

Finally use the induction on page twenty-four
there from level $-X(P_0+1)$ in steps $1/10$,
with zero above the available range. Its number
of steps is $pol(k)$ by the positive part bound
and the bound for $Psi$. At a given level the
next tests on the outgoing packets, scaled by
twice the bound on the local test, dominate
on the collar by the rise in $cal(P)$.
Taking the maximum inside and the background
alone outside gives (9) after the induction.

The initial packet here may be any disk packet.
The phase selection on page eight of the #tr
uses only the relative disks, the free allowance
and the bounds on the frozen denominators.
Sum over the component choices in $S_sigma$.
Their number is at most $exp(pol(k))$ by the
size bounds on pages ten to thirteen of the
#inv and the polynomial number of cores.
This proves the input on page eight above.

In particular the use of the #jt ends before
its two sign averages. We have used no generic
strength or affine spanning hypothesis. Only
the fixed polar curve and (7), (14) were needed
for the underlying family.

#pagebreak()
= Jensen comparison

Fix either row of the table on page five.
For a test $h$ as on page eight let $theta$
be the harmonic extension of its boundary values
to $V$. By comparison and the flux formula,
$
    theta>=h, quad
    integral_V theta dif nu
          =integral_(partial V) h dif mu <= E .             quad (17)
$
Indeed $mu$ is the harmonic measure integrated
against $nu$ by Green's identity. We can use
smaller polynomials in this upper bound than in
the final $E$.

For any continuous subharmonic $a$ on a neighborhood
of $overline(V)$,
$
     integral_V l dc a
     =integral_(partial V) a dif mu-integral_V a dif nu .
$
This is the one-point Jensen formula in $V$
integrated with respect to $nu$, using symmetry
of the kernel and Tonelli for the positive part
given by the potential.

Let $w$ be as on page five and $D=2-w$.
A local computation for smooth $h$ gives
$
 Delta (h^2/D)
 = frac(2,D) norm(grad h+(h/D)grad w)^2 \
   + frac(2h,D) Delta h+frac(h^2,D^2) Delta w
 >= frac(h^2,4) Delta w .
$
The inequality still holds in distributions by
local convolution of $h$ in plane coordinates
and uniform convergence on compact sets. Thus
(10) gives $integral_V l h^2 dc w<=4E$.

#pagebreak()
= The angular packets

To deduce (5) it suffices to cover the portion
of the packet under consideration by $e^(C L)$
disk packets. Then sum the last bound and enlarge
the final polynomial. The same proof with (17)
also gives
$
           nu(V inter cal(P) inter {S>=-P_0 (k)})<=E .
$
For the covering, mesh $norm(z)<=R$ by complex
balls of radius $e^(-C' L)$ for a sufficiently
large absolute $C'$. At each center except
for at most three labels the squares are at
least $e^(-g_0 L)$ in modulus. Their reference
roots continue with relative variation less
than $1/100$ on the doubled ball. Leave the
exceptional labels free.

As on page sixteen of the #pa and page five
of the #gc, a given packet meets at most
$n^C$ lists of signs on the reference roots
per ball. In detail write the requested
half-plane as $Re(alpha_i v_i)>0$ with
$abs(alpha_i)=1$. Where the real part for an
oriented reference root can change sign,
its imaginary part after this rotation has
constant strict sign on the ball. So the signs
required are determined by signs of
$
                         Im(alpha_i^2 G_i) ,
$
with equality excluded on such a label.
These are real affine tests on $(z,u) in CC^4$.
The hyperplane arrangement bound in eight
real variables gives the claimed number. Using
the reference values at the center with each
list of signs gives the desired disk packets.

#pagebreak()
= A spatial neighborhood of success

Suppose (2) holds at $Q in V$. Fix maximizing
components there. By page nine we have
$
 abs(u)>=e^(-pol(k) J), quad
             abs(sigma_j)>=e^(-pol(k) R_j) .
$
On $T_(N_0)$ all squares at $Q$ have modulus at
least $exp(-C H_*)$ by (7). Include also every
other label with $s_i<=g_0 L$ at $Q$, so at
most three are left out.

On a ball in $z$ of radius $4 rho_*$ about
$z(Q)$ the included roots continue with relative
variation less than $1/100$. This follows from
the gradient bounds $e^(C L)$ on $G_i$ on
$norm(z)<=3R$, for a sufficiently large polynomial
in $rho_*$. The same continuation first works on
a larger ball of radius $exp(-C' H_*)$.
On its half the first derivatives of $u$ and all
the chosen $sigma_j$ are at most $exp(pol(k) H_*)$
by the binomial bounds on page nine and Cauchy's
estimate. Thus on the smaller ball we can arrange
relative variation at most $1/10$ in each of
these factors.

Since $sum_j 1/R_j<=1/J$, this gives
$
                          S>=-P_0 (k)-1                       quad (18)
$
on the continued branches in that ball. This
claim needs no equation on the other labels.
Shrinking $rho_*$ further by increasing $p$
preserves the conclusions.

#pagebreak()
= The comparison set

Let $W$ be the part of $V$ over the closed
$z$ ball of radius $rho_*$ about $z(Q)$ using
those continued branches. At a left-out label
allow both signs. This is relatively closed in
$V$ and relatively open over the interior of
the ball. Indeed the prescribed signs are locally
constant relative to the reference roots. In
particular the relative boundary of $W$ in $V$
lies over the spatial sphere, even if $z$ is
ramified on the curve.

Use the disk packet centered at the included
$v_i (Q)$ and free otherwise. Get one test
$h>=1$ on the whole of $W$ by (18). Use (17)
with this test. For every $Q' in W$ with
$norm(z(Q')-z(Q))<=rho_* /2$ and any $P in V$,
$
          G_V (P,Q')<=log frac(R,norm(z(P)-z(Q'))) .         quad (19)
$
Take the value infinity for zero displacement.
Otherwise use a complex linear form of norm one
attaining the norm of this particular displacement.
The logarithm with its absolute value as denominator
is nonnegative and superharmonic, with singularity
at least that of the Green pole at $Q'$.
Comparison in the common component proves (19),
allowing other zeros of the linear expression.
There is nothing to prove on different components.

On $V without W$ it follows that
$
                G_V (P,Q')<= theta(P) log(2R/rho_*) .        quad (20)
$
Indeed the estimate holds on the inner boundary
by $theta>=1$ there and (19), and on $partial V$
by zero Green data. Use the maximum principle
on the complement, with both functions continuous
up to its boundary.

#pagebreak()
= Truncation and radial comparison

For (4) take $Q'=Q$. The integrand on $W$ is
at most $theta$, and on the complement use (20).
This costs an additional factor $log(2R/rho_*)$
in (17). A single sufficiently large polynomial
$p$ works in $E$ and $rho_*$, since that factor
is only linear in $p$ and $H_*<=B$.

For (3) suppose $Q$ is in the closure of $C$.
Use the corresponding row in the table. We
have $overline(C) subset V$ since $F>b$. Put
$
               d=min(rho_*,diam_z C) .
$
If $d=0$ the diameter conclusion already holds.
For $d>0$ every $0<t<d/2$ is realized as
$norm(z(Q')-z(Q))$ at some $Q' in C inter W$.
In fact begin at a point in $C$ sufficiently
close to $Q$. Travel inside $C$ to a point
at distance greater than $t$ in $z$, available
by the diameter bound from below. Until the
first hit of radius $t$ the signs are the
prescribed ones, by continuity.

Write $t_P=norm(z(P)-z(Q))$ and $dif m=theta dif nu$.
By (19), (20) and the representation of $l$,
$
 F-b < l(Q') <=
    integral_W log frac(R,abs(t-t_P)) dif m(P) \
       + log(2R/rho_*) m(V without W) .                      quad (21)
$
In particular no measurable choice of $Q'$ as
a function of $t$ is needed.

#pagebreak()
= Diameter and number of starts

For each $t_P$ the mean of the first kernel in
(21) over $0<t<d/2$ is at most
$
                   log(4R/d)+1<=log(12R/d).
$
Indeed the integral of the even decreasing kernel
of the displacement is largest with $t_P$ in
the middle. Equivalently integrate its level
lengths, each maximized there. The second
logarithm is bounded by the same quantity.
By Tonelli and (17),
$
                     F-b<=E log(12R/d) .
$
This proves (3), for the continuous part of the
field measure as well as the poles.

If the right side of (3) is less than $rho_* /2$,
the entire closure of $C$ is in $W$ by the
diameter bound, continuity of signs and
$Q in overline(C)$. In particular
$
                   nu(overline(C))<=m(V)<=E .
$
Each physical start carries mass at least one
for either choice of source. This gives the
claimed count.

The spatial size in the proof is measured in
the ambient complex norm. No multiplicity or
lower derivative bound for the projection back
to $z$ has entered. Nor have we chosen the
physical poles according to the complex center.
They are fixed once, before choosing any levels
or components.

#pagebreak()
= A joint covering in one packet

In fact suppose
$
                    eta=e R exp(-(F-b)/E)<rho_* /2 .
$
For a single angular packet, the $z$ values
of *all* its points with $U>F$ and (2) are
covered by balls with sum of radii at most
$5 eta$.

Use the mesh on page nineteen. In each ball
include all the ordinary sign lists realized
there in the angular packet, using disk packets
on the doubled ball, free on the exceptional
labels. Sum their harmonic majorants (17),
over all balls and lists, to obtain $Theta$
with $integral_V Theta dif nu<=E$, as before
increasing the polynomial once. This sum is at
least one on every comparison set $W$ for the
points in question. Indeed $rho_*$ can be taken
smaller than the mesh radius. Ordinary labels
at the mesh center have $s_i<=g_0 L$ throughout
the doubled ball, by using the margin $(g_0-1)L$
there at the center. Hence they participate in
the continuation on page twenty and retain the
given list, and (18) holds on $W$.

Use the positive measure $dif m=Theta dif nu$.
For each such $Q$, (19) and (20) give
$
 F-b < l(Q)
 <= E log(R/eta) + integral_0^eta m(B_t) frac(dif t,t) ,    quad (22)
$
where $B_t$ is the inverse image of the open
ball of radius $t$ about $z(Q)$. Indeed use
(19) inside $W$ and layer the logarithm above
$log(R/eta)$, using $Theta>=1$ there.
Outside $W$ use (20) with $Theta$ instead.

#pagebreak()
= Consequences for the projection

By (22) some $t in (0,eta)$ satisfies
$
                        m(B_t)>E t/eta .
$
Otherwise the right side of (22) is at most
$E log(R/eta)+E=F-b$. Choose one such ball
per point and take a disjoint subfamily whose
fivefold dilates cover the centers. One can
select successively in dyadic radius classes
from large to small, using maximal disjoint
families subject to the preceding choices.
These families are finite at each scale by
boundedness. Disjointness bounds the sum of
the selected radii by $eta$, proving the claim.

Projecting these balls on one complex coordinate
gives area at most $25 pi eta^2$. Even on the
union over *all* signs we pay at most $4^n$
in this bound or the radius sum. At the parameters
of page six the resulting quantities are smaller
than $exp(-n^A)$ for every fixed $A$. No connectedness
is assumed for this covering conclusion.

Thus the projected area in the #gc cannot
be supplied by a great number of spatially
tiny components on which (2) succeeds throughout.
The whole component conclusion in (3) also
applies when (2) succeeds only at a single
boundary point. The proof of (3) works directly
from one test, without summing over the lists
of page nineteen.

#pagebreak()
= What must be small

Suppose a component $C$ as on page four has
$
       min(rho_*,diam_z C)>12 R exp(-(F-b)/E) .              quad (23)
$
Then at every point of $overline(C)$ either
$
                        abs(u)<e^(-J)
$
or for at least one $1<=j<=N_0$ we have
$
             norm(I(f_(T_j)))_infinity<exp(-R_j/N_0) .
$
Indeed otherwise $S>=-2$. The index can change.
We cannot infer smallness of the ordinary field
derivatives from this complex alternative alone.

In particular take a component containing a
physical start and reaching, even in its closure,
a point with
$
             s_i,s_j>=C_3 L quad "for distinct" i,j .
$
Then $diam_z C>=e^(-C_4 L)$ for sufficiently
large absolute $C_3,C_4$. At a real position
all but at most one of the $G_i$ are at least
$e^(-C L)$ by page six of the #gc. In fact
for $i!=1$ they are squared distances to
$b_i/norm(b_i)^2$ times $norm(b_i)^2$, with
both scale and separation bounded below by
$e^(-C L)$. Use the derivative bound on
$norm(z)<=3R$.

Consequently these simultaneous contacts force
failure of (2) throughout the component and
its closure once the right side of (3) is below
$min(rho_*,e^(-C_4 L))$. This applies to the
field level as well as to the Green sum, with
the same polar rows.

#pagebreak()
= Real implications

Assume (23) and real charges. Take any
$Q in overline(C)$ with $z(Q)$ real and
nonzero. Then $x=p_1+z/u$ is finite, off
the sites, $r_1=1/sqrt(u)$ and $r_i=r_1 v_i$
are real. Let $F_x$ be the ordinary field
with the corresponding signed distances near
$x$. In particular at a physical start this
is $F_"phys"$. Define
$
     d=min(1,min_i norm(x-p_i)), quad
       J_l (f)=max_(abs(alpha)=l) norm([w^alpha] f(x+w)).
$
Here we also take $J_0 (f)=norm(f(x))$.

*Claim.* At every such point,
$
               d^l J_l (F_x)<e^(-J) quad (0<=l<=k) .         quad (24)
$
There is a polynomial $P_4 (k)>=1$ such that
if $d>=exp(-P_4 J)$ the same holds without
the weight. If $d<exp(-P_4 J)$ and $i$ is
the nearest site, then
$
              J_l (F_x^i)<e^(-J) quad (0<=l<k),              quad (25)
$
where $F_x^i$ omits that site.

The unweighted conclusions in these two cases
also hold for a real nonzero position within
$rho_*$ of $z(Q)$ for *any* $Q in overline(C)$,
provided the real position represents a finite
off-site point. Use the continued core signs
from $Q$. The other signs may be arbitrary.
Here $x,d$ refer to the chosen real position.
For (24) with a very close site we require the
real point on the curve as stated above.

#pagebreak()
= How to force success at a real position

First take a real position as in the preceding
claim, including the nearby case. All core signs
continue by (7), by the same square estimates
as on page twenty, even without (2). At the
real position they satisfy (7) with enlarged
absolute constants. In particular $r_1>=e^(-C L)$
since $1/r_1$ is the norm of that position.

Fix a sufficiently large absolute $C_5$ and put
$M=C_5 (k+1)$, $tau=exp(-M J)$. Take $P_4$
sufficiently large after $M$ as below. We show
that if either unweighted conclusion fails with
$e^(-J)$ replaced by $tau$, then every ordinary
core has some coefficient through order $k$ of
norm at least $tau/4$. Here and below $a$ can be
taken sufficiently large after these polynomials.

The contribution of one site $j$ to a coefficient
of order $l<=k$ at distance $r$ has norm at most
$
                       C^(k+1) abs(q_j) r^(-l-2)             quad (26)
$
by Cauchy on a polydisk of radius $c r$.
Thus for $d>=exp(-P_4 J)$ the full omitted
jet has size less than $tau/4$, since the
strengths omitted are at most $e^(-a J)$.
This proves the assertion in that case.
For $d<exp(-P_4 J)$ it gives the same error
for omitted terms *other* than the unique
closest site $i$, as the other distances are
at least $e^(-C L)$. So the assertion follows
for all cores excluding $i$.

#pagebreak()
= When the nearest site is included

Suppose $d<exp(-P_4 J)$ and some background
coefficient of order $l<k$ has norm at least
$tau$. In a core including $i$ the corresponding
coefficient excluding $i$ still has norm at least
$3 tau/4$. If adding $i$ reduces this below
$tau/4$, (26) gives
$
             abs(q_i) d^(-l-2)>=tau/(2 C^(k+1)).
$
Now restrict to the real line through $p_i,x$
with unit direction $(x-p_i)/d$. Along it
the norm of the order $l+1$ coefficient from
$i$ is exactly
$
                    (l+2)abs(q_i)d^(-l-3)
$
by the expansion of $(d+t)^(-2)$. This is
larger than $exp(C'(k+1)L)$ for any required
absolute $C'$ by taking $P_4$ large enough.
The background coefficient on this line is at
most $exp(C(k+1)L)$ by (26) and site separation.
Thus some coordinate Taylor coefficient at
order $l+1<=k$ in the full core has norm at
least $tau/4$, since the sum on restriction
has at most $(k+2)^2$ terms with multipliers
of modulus at most one.

In all failure cases the real point has
$norm(x)<=exp(pol(k) J)$ by (26) and decay,
or by proximity to a site. Hence $abs(u)$ at
this real position is at least $exp(-pol(k) J)$.
The polynomials here and in the core coefficient
lower bound are independent of $a,N_0$.

#pagebreak()
= Finishing the real comparison

Each $f_(T_j)$ at the real position is a real
harmonic gradient multiplied by the constant
$r_1$. Under the failure assumption the result
just proved, the upper bounds on page nine
and (4) of the #inv give
$
        norm(I(f_(T_j)))_infinity>=exp(-pol(k)(J+s(T_j))) .
$
Here the number of entries costs $exp(pol(k))$
in passing to the maximum. Summing as on page
nine, the real score is at least $-pol(k)$
independently of $a,N_0$.

Choose $P_0$ larger by at least two than the
resulting polynomial before choosing $P_6,a,N_0$.
The same relative variation estimates as on
page twenty apply to the maximizing real
components and $u$ on returning to $Q$. Their
lower bounds are all at least $exp(-pol(k)H_*)$
before the variation, by (7). Take $p$ sufficiently
large. This would give (2) at $Q$, contrary
to (23), and proves both unweighted conclusions
with threshold $tau$.

Finally at the actual real points, (14) gives
$norm(F_x (x))<=norm(H)/r_1<tau$ for large $A$.
Thus at a very close site $abs(q_i)/d^2<=2 tau$
by the background conclusion for $l=0$. In
(24) the weighted contribution of this site
is at most $2 C^(k+1) tau$ by (26). For the
background use (25) with threshold $tau$ up
to order $k-1$. At order $k$ use
$d^k exp(C(k+1)L)<=tau$ by the choice of $P_4$.
Taking $C_5$ sufficiently large proves (24).


#pagebreak()
= How many starts are affected

For any $F>b$ regular for both functions and
satisfying
$
          12 R exp(-(F-b)/E)<min(rho_*,e^(-C_6 L))
$
with sufficiently large absolute $C_6$, all
but at most
$
                           (1+F)e^(C L)                       quad (27)
$
physical starts lie in components satisfying
(23) for both choices of level function.
Indeed Theorem 1 of the #gc gives this many
exceptions at each level. The projected area
there gives diameter at least $e^(-C_6 L)$
for every occupied component in the conclusion
of that theorem. Sum the two exceptions.

For example the regular level can be taken
within one unit above
$
             b+E log(24 R e^(C_6 L)/rho_*) .
$
The bound (27) is then $exp(pol(k)(B+sqrt(n L B)))$.
At the parameters on page six this is at most
$exp(n^(5/6+o(1)))$. Thus even *one* success
anywhere on the closure of the corresponding
component, for either choice, can occur for
only this many starts.

This last conclusion is conditional as a bound
on the full count. Large components may carry
many starts while all their points on the
normalized curve fail (2). The area comparison
supplies no ordinary real jet lower bound, and
we have no such implication from the complex
alternative on page twenty-six.
