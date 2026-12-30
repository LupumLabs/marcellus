#set document(title: "Normal equations for suppressing small Coulomb charges")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let am = link("maxwell-active-minors.typ")[active pole argument]
#let ap = link("maxwell-ambient-packing.typ")[ambient packing theorem]
#let aw = link("maxwell-active-witnesses.typ")[stationary witness estimate]
#let cb = link("maxwell-convex-bands.typ")[convex band proof]
#let ct = link("maxwell-contact-transfers.typ")[contact transfers]
#let ds = link("maxwell-deep-suppression.typ")[high precision cutoff]
#let ee = link("maxwell-exit-exceptions.typ")[exit estimate]
#let ep = link("maxwell-euler-probes.typ")[Euler tests]
#let fp = link("maxwell-folded-priority.typ")[folded priority proof]
#let pa = link("maxwell-polar-area.typ")[polar area proof]
#let pj = link("maxwell-pair-jensen.typ")[boundary comparison]
#let rd = link("maxwell-ruling-data.typ")[ruling estimates]
#let sc = link("maxwell-signed-core.typ")[small core theorem]
#let intt = math.op("int")
#let ii = math.upright("i")
#let card = math.op("card")

= Suppression at lower depths

Consider arbitrary signed charges with sites
of inverse polynomial four-column margins.
We improve the cutoff $exp(-n^beta)$ for
uniformly small contributions at high
Green levels, allowing every fixed $beta>0$ up to one.
This gives a subexponential count with
a small core at these cutoffs.

We keep the true pole in the normal
equation even when projecting to its cone
would lose too much accuracy. At up to two
other contacts we first let their field
coefficients vary freely. We solve for these
coefficients with the normal variable. This
turns their remaining singular equations into
scalar equations with analytic coefficients
and an explicit first-order differential test.

We use these operations both to start the
analytic sign test and to change its local
equations. We give a paper proof.

#pagebreak()
= Data

Take $n>=4$ sites $p_i$ in the real unit
ball of dimension three. Fix $A>=1$.
For any four distinct labels require least
singular value at least $(n+2)^(-A)$ for
the corresponding columns among
$
             (1,p_i,norm(p_i)^2), quad (0,0,1)
$
with zero middle block at infinity.
Take complex strengths $0<abs(q_i)<=abs(q_1)=1$.
Use bilinear products and Hermitian norms.
Write
$
  ell=log(n+2), quad D_i=-log abs(q_i), \
 b_i=p_i-p_1, quad k_i=norm(b_i)^2, quad
                           y_i=b_i/k_i quad(i!=1), \
 z in CC^3, quad u=z dot z, quad
                   C_i=(z-u b_i,z times b_i), \
 G_i=1-2b_i dot z+k_i u=v_i^2!=0, quad v_1=1, \
      s_i=-log abs(G_i), quad lambda_i=q_i/v_i^3, \
 W_i=lambda_i C_i, quad H_I=sum_(i in I) W_i .
$
Write $H$ for the full field.

Use the normalized polar curve and
$Omega={norm(H)<r}$ with regular $1<r<2$
as in the #pa. Choose one mark on it for
each distinct off-site real equilibrium $x$
with
$
               z=frac(x-p_1,norm(x-p_1)^2), quad v_i>0 .
$
Take the sum $g$ of positive Green functions
in $Omega$ with unit log poles at the marks.
Use the polar and marks of the #ee throughout.
A packet specifies an open half-plane
through zero for every root.

#pagebreak()
= The suppression theorem

Fix $0<beta<=1$ and $m>=1$. Suppose
$
 0<d<beta/2, quad xi=1-beta+2d , \
 zeta=max(2/3,xi), quad
             frac(1+zeta,2)<alpha<1 .                     quad (1)
$
Take $n$ sufficiently large in terms of the
fixed parameters, including the margins.
Use $C$ for changing constants depending
only on these parameters. Put
$
                 B=ceil(exp(n^(0.005))) .
$

*Theorem.* On every connected subset of
$ {g>=exp(n^alpha)}$ of diameter at least
$exp(-n^m)$ in $z$,
$
  n^beta<=D_j<=B quad ==> quad
                         abs(lambda_j)<exp(-2n^d) ,          quad (2) \
         D_j>=n^beta quad ==> quad
                         norm(W_j)<exp(-1.5 n^d) .           quad (3)
$
In particular for $S={i:D_i<n^beta}$,
$
                         norm(H_S)<exp(-n^d) .               quad (4)
$
These conclusions hold at all but
$exp(2 n^alpha)$ marks by using a regular
level in $[exp(n^alpha),2exp(n^alpha)]$.
Indeed for smaller components meeting
a mark every root but at most one stays
in the right half-plane up to the boundary,
by separation at the real point as on
page three of the #am. Apply (1) of the #ee
with at most $4n+1$ packets.

#pagebreak()
= Range of parameters

One can always take $alpha<1$, since
$xi<1$. Equivalently (1) asks, for the
stated range of $d$, that
$
                max(5/6,1-beta/2+d)<alpha<1 .
$
For example at $beta=1$ one can take
$d=0.45$, $alpha=0.96$. At $beta=1/4$
one can take $d=0.10$, $alpha=0.99$.
For every fixed $beta$ a suppression
exponent arbitrarily close to $beta/2$
from below is possible.

The #sc used $beta>5/6$ and $d<beta-5/6$.
Here the exterior roots in the analytic
model are allowed to be much smaller than
the root being tested. In particular
we cannot replace all the squares by
their values on one cone. We will keep
the true squares on every sheet where
their relative sizes are needed.

The #ds still has a separate advantage
when the cutoff in log depth exceeds
$n$ by large powers of $log n$, giving
precision beyond $n$ in the logarithm
there.

*Count.* Under (1), fix $alpha<rho<=1$.
For some fixed $delta_0>0$, if
$card S<=n^(delta_0)$ then the total
number of real equilibria is at most
$
                              exp(n^rho) .                    quad (5)
$
Indeed repeat pages eight through eighteen
of the #sc at the level just used with (4)
in place of (7) there. We detail the
parameter checks at the end.

#pagebreak()
= Main scales

Take a fixed $epsilon>0$ small enough that
$
 xi+50epsilon<1, quad d+50epsilon<beta, \
                  frac(1+zeta,2)+50epsilon<alpha.
$
This is possible since $xi>=2d$.
Define
$
 A_0=n^(d+epsilon), quad A_1=n^(d+2epsilon), \
 D_0=n^(d+3epsilon), quad tau=n^d, \
 R=n^(1+d+22epsilon), quad T=n^(1+d+20epsilon), \
 X_0=n^(xi+25epsilon), quad X=X_0+n^(2/3)ell, \
              lambda=frac(1+zeta,2)+30epsilon .
$
The last exponent will pay for a test
costing $O(ell^C sqrt(n X))$ in the log
on each of $O(n^epsilon)$ blocks
of levels. In fact
$
 ell^C sqrt(n X)=o(n^(lambda-epsilon)), quad
                        epsilon+lambda<alpha .              quad (6)
$
Also $X_0=o(n)$ and $T$ dominates
$n A_1$. Here $X_0$ can be much larger
than the depth $D_j$ to be tested. The separation $T=o(R)$ lets us
truncate strengths once before building
the analytic models.

We will use a further depth $K$ between
$n^(d+5epsilon)$ and $n^(d+15epsilon)$.
The *coarse* tests only need charts with
radii $e^(-C K)$ even though some retained
squares can cost $X_0$ in negative log.
Only the *raw* tests at much higher
precision will need the smaller charts
of radii $e^(-C X_0)$.

#pagebreak()
= Level comparisons

Fix the connected set in the theorem.
At each lower level use the component
containing it. By the #pa and #ee, in
$overline(Omega)$,
$
   norm(H)<=r e^(-g), \
   norm(z)+max_i (abs(G_i)+norm(W_i))<=n^C, \
                       -C ell<=s_i<=D_i+C ell .              quad (7)
$
Throughout the component above
$exp(n^alpha/2)$, all terms with $D_i>B$
satisfy $norm(W_i)<e^(-n^2)$ by the #aw.
Use exactly page four of the #sc with
field exponent two. This application
uses $alpha>5/6$ and the stated diameter.
We have $R=o(n^2)$ by the scale choices.

Between $exp(n^alpha/4)$ and $exp(n^alpha)$
use regular levels with successive ratios
at least $exp(2 n^lambda)$. Given two
such levels $F<F'$, a point of $g>=F'$
will be called exceptional if some packet
has probability at least $exp(-n^(lambda-epsilon))$
on exit from $ {g>F}$. By (5) of the #ee,
the exceptional projections lie in balls
of total radii at most
$
                      exp(-exp(n^lambda/2)).
$
We may include the exceptional balls
of the #pj at $theta=0.005$, $rho=0.82$,
allowing total radii $exp(-exp(n^0.4))$.
Indeed $lambda>5/6$. We can replace any
point of the closed upper component by a
nonexceptional interior one within $2e^(-4B)$
in $z$, following a path of displacement
$e^(-4B)$ as on page five of the #am.
This changes depths for $D_i<=B$ by at
most $e^(-2B)$ by (7).

#pagebreak()
= Vertex control

For $j!=1$ with $D_j<=B$, throughout
the component above $exp(n^alpha/2)$,
$
                       s_j<=2D_j/3+C_1 ell .                 quad (8)
$
Indeed take a threshold $2D_j/3+C_2 ell$
for sufficiently large $C_2$. Above this
threshold the bound on $W_j$ makes
$norm(C_j)$ small. By (7), (8) on page
seven of the #ap, we are in an inverse
polynomial ball about $y_j$ so small
that all other squares stay in disks
avoiding zero on its closure. Here we use
$G_i (y_j)=k_i norm(y_i-y_j)^2$ for
$i!=1,j$, with inverse polynomial lower
bounds. Along any path there all other
roots stay in single half-planes.

If the threshold is exceeded by two,
replace using two levels between
$exp(n^alpha/4)$ and $exp(n^alpha/2)$.
Stop Brownian motion from the replacement
on reaching the lower level or the
threshold. Harmonicity of $s_j$ and (7)
give level exit probability at least
$1/(2B)$, since the starting excess is
at least one and the maximum excess
at most $2B$. These exits cost only four
packets. This contradicts nonexceptionality
and proves (8).

Fix now $j$ with $n^beta<=D_j<=B$
violating (2) at a point of our connected
set. Thus (8) holds and
$
                   s_j>=2D_j/3-2 n^d
$
somewhere on the set. We construct
a cap at this label.


#pagebreak()
= A cap near a maximum

Take $floor(n^epsilon)$ blocks of
four regular levels between $exp(n^alpha/2)$
and $exp(n^alpha)$ as on page six, possible
by (6). The maxima of $s_j$ on the
successive closed components vary by
$O(n^d)$ in total. Thus some block has
variation $O(tau n^(-epsilon))$. Denote
its levels by $F_0<F_1<F_2<F_3$, the open
components by $V_l$, and the maxima by
$m_l$. Write $m_*=m_1$. In particular
$
                   m_*=2D_j/3+O(n^d).
$
Work on the closed cap
$
           Q in overline(V_1), quad s_j>=m_*-tau .           quad (9)
$
For every $i!=j$ with $D_i<=B$ we have
$
               s_i<=C ell^9+C(1+D_i) n^(d-beta) .          quad (10)
$
Use the replacement of page six for
$F_0,F_1$. As on pages six and seven
of the #am, if both depths are above
$K'=C_0 ell^9$, apply (6) of the #pj on
their component above $K'$ in $V_0$.
For the two upper bounds use
$m_0$ and $max(K'+1,2D_i/3+C ell)$ by (8).
Thus
$
 s_i-K'<=frac(C(1+D_i),m_0-K')
                    (m_0-s_j+2/B)+2/B
$
at the replacement when the second upper
bound is at least $K'+1$ as chosen.
Now $m_0-K'>=D_j/2$ and $m_0-s_j<=2tau$
there. The errors from replacement are
negligible. This proves (10), including
the other cases directly.

#pagebreak()
= Truncation and clearance

Use the lists
$
      I={i!=j:D_i<=R}, quad I_0={i!=j:D_i<=D_0} .
$
The anchor belongs to both. Throughout
(9), by (10),
$
 s_i<=X_0/2 quad (i in I), quad
             s_i<=o(A_0) quad(i in I_0), \
                    norm(H_I+W_j)<=e^(-0.9R) .               quad (11)
$
Indeed $R n^(d-beta)=n^(xi+22epsilon)$
and $D_0 n^(d-beta)=o(A_0)$. For omitted
labels through $B$, $s_i=o(D_i)$ uniformly.
Use (7) and page six for the others.
For $i in I$ with $s_i>C_3 ell^9$ and $C_3$
large, we will use the stronger comparison
$
                 D_i>=c s_i n^(beta-d)                      quad (12)
$
from (10), with $c>0$ fixed. In particular
fixed powers of an inverse root in a field
term get absorbed by its coefficient once
the root becomes small enough.

Choose a point $Q_0 in V_2$ nonexceptional
for $F_1,F_2$, with
$
       s_j>=m_*-o(tau), quad norm(z-y_j)>=n^(-C).           quad (13)
$
To see this, start in $V_3$ with depth
$m_*-O(tau n^(-epsilon))$ or larger, using
replacement for $F_2,F_3$. If inside the
small ball of page seven, stop at its
boundary, on leaving $V_2$ or when
$s_j=m_*-tau n^(-epsilon/2)$.

#pagebreak()
= The open region

The last stop has probability $o(1)$ by
harmonicity and $s_j<=m_*$ throughout
$overline(V_2)$. Level exits in the closed
ball have probability $o(1)$ by the four
packets. Thus some point in $V_2$ meets
the lower bounds of (13), and the further
replacement for $F_1,F_2$ proves (13).

Choose a real orthonormal frame with
$
                y=(Z_1-ii Z_2)/2, quad Z=z-y_j
$
having $abs(y)>=n^(-C)$ at this point,
by signed permutations. Let $U$ be the
component through $Q_0$ of the open set
in $V_1$ with
$
             s_j>m_*-tau, quad abs(y)>e^(-A_0) .             quad (14)
$
Its closure lies in (9). Define on it
$
 h=frac(s_j-m_*,4tau)+frac(log abs(y)-C_4 ell,4 A_0) .       quad (15)
$
Here $C_4$ is large enough by (7).
We have $-1<=h<=0$ and $h>=-o(1)$ at
$Q_0$. On the internal boundary in $V_1$
we have $h<=-1/4$.

Our task on $overline(U)$ is to obtain
a nonnegative continuous test bounded by
one and subharmonic inside. For
$
                       E=C ell^C sqrt(n X)
$
we need value at least $e^(-E)$ at $Q_0$
and positive values only in $h> -0.1$
and in at most $e^E$ windows. A window
specifies angular distance at most $pi/5$
from a direction for each root. The test
will use the actual roots, including those
outside the lists in (11).

#pagebreak()
= Two free coordinates

Use the following coordinates on the actual
space $overline(U)$,
$
 w=e^(D_j/3) v_j, quad t=frac(Z_3,2 y)-l y, quad Y=(y,t), \
 nu(r)=(1-r^2,ii(1+r^2),2r), quad e_*=(1,-ii,0), \
 hat(z)=y_j+y nu(t+l y), quad
     z=z(Y,w)=hat(z)+frac(e^(-2D_j/3) w^2,4 k_j y)e_* .
$
Here $abs(l)<=e^(-C_5 A_0)$, $C_5$ sufficiently
large, with one choice made later for the
entire region. The formula follows from
$G_j=k_j Z dot Z$ and the given $y,t$.
We have
$
   lambda_j=omega w^(-3), quad omega=q_j/abs(q_j), \
   abs(log abs(w))<=C(n^d+ell), quad norm(Y)<=e^(2 A_0) .     quad (16)
$
Use (8), (9) for the first bound.
The difference of $z$ from $hat(z)$
costs at most $e^(-D_j/2)$, also through
two derivatives in these coordinates
on neighborhoods of radii $e^(-C A_0)$.
This follows from the formulas,
$D_j>=n^beta$ and the lower bound on $y$.

Use hats for evaluation on the cone
$hat(z)$. Write $hat(s)_i=-log abs(hat(G)_i)$,
allowing infinity. For all labels
$
                   abs(v_i^2-hat(G)_i)<=e^(-D_j/3) .         quad (17)
$
Whenever $min(s_i,hat(s)_i)<=n^(d+20epsilon)$
we have $abs(hat(s)_i-s_i)<=e^(-D_j/4)$
and can choose $hat(v)_i^2=hat(G)_i$
by $abs(hat(v)_i/v_i-1)<=e^(-D_j/4)$.
This comparison includes $I_0$ by (11).
We will use the true squares for the
deeper contacts.

#pagebreak()
= Squares and rows

The hatted squares are polynomials of
bounded degree in $Y$, including
$hat(G)_j=0$. They and their derivatives
through any fixed order cost $e^(C A_0)$
in the box enlarged by one. At actual
centers the hatted positions, columns
and squares have polynomial bounds by (7).
Throughout the box at most three squares
have modulus below $10 delta$, with
$delta=n^(-C_6)$ sufficiently small.
Indeed the normalized null projection
on page four of the #pa gives this even
when the position is large. At actual
centers the columns of any two or three
such contacts have least singular value
at least $n^(-C)$ by page six there.

For $i!=1,j$ we have
$
       hat(G)_i=k_i norm(y_j-y_i)^2+y alpha_i (t+l y)
$
where $alpha_i$ is quadratic with polynomial
coefficient bounds. Thus near an actual
center with $abs(hat(G)_i)<=delta$,
$
                    abs(partial_y hat(G)_i)>=n^(-C) .         quad (18)
$
Use the inverse polynomial constant term,
the polynomial bound on $abs(y)$ and
the choice of $C_5$ in the differentiated
second term. The estimate persists on
a ball of radius $e^(-C A_0)$.

Write $P_j$ for real reflection across
$b_j^perp$. As on pages two and three
of the #rd use the fixed row
$
 L(c,d')=frac(1,2)e_* dot P_j c, quad
                            L hat(C)_j=y .                   quad (19)
$
Indeed $hat(C)_j=y(P_j nu,nu times b_j)$.
At each center the position correction in
(16) keeps $abs(L C_j)>=e^(-2 A_0)$.

#pagebreak()
= An auxiliary cube root

Use a sheet coordinate $w_0$ defined by
$
               w_0^3=frac(-omega y,L hat(H)_(I_0)) .          quad (20)
$
At each actual center it has a unique
choice close to $w$. More precisely
$
                 abs(w_0/w-1)<=e^(-D_0/2) .                  quad (21)
$
Indeed (12) or (10) for all $D_i>D_0$
in $I$ gives $norm(W_i)<=e^(-0.99D_i)$.
Replacing the retained $z$ by $hat(z)$
on $I_0$ costs at most $e^(-D_j/4)$ by (11), (16).
Use (11), (19) and the lower bounds for
$abs(lambda_j y)$ from (16). This gives
(21) by taking the closest cube root.

The functions $hat(v)_i$ for $i in I_0$
and $w_0$ extend around the center on a
bidisk of radius $e^(-C A_0)$ with size
and first two derivatives at most
$e^(C A_0)$. They are bounded below in
modulus by $e^(-C A_0)$ there as well.
Use (11) and (20) in a smaller bidisk.
Continuation on overlapping disks of
matched sheets is unique. In particular
the three choices in (20) remain distinct.

The extra coordinate records which local
branch to take in a normal equation. It
also recovers (15) to error smaller than
every inverse polynomial by replacing
$s_j$ there by $2D_j/3-2 log abs(w_0)$.
The replacement is pluriharmonic on
these disks. No model coordinate derived
from an omitted weak sign is needed.


#pagebreak()
= Freeing up to two coefficients

Choose $K$ from
$
        n^(d+5epsilon), quad n^(d+10epsilon), quad
                             n^(d+15epsilon)
$
so that at $Q_0$ no $hat(s)_i$ on $I$
belongs to $[K n^(-epsilon), K n^(3epsilon)]$.
This works by the three disjoint intervals
and page twelve, since $j$ already occupies
one of the three contacts. Define
$
 b_0=K n^epsilon, quad f_0=K n^(2 epsilon).
$
We will use $f_0$ at launch. We always have
$
 A_0=o(A_1), quad A_1=o(K), quad K=o(b_0), \
             n f_0=o(T/ell^C), quad K=o(X_0)
$
for every fixed log power in this comparison.

Take a set $D subset.eq I$ of at most two
labels with $hat(s)_i>=K/10$ on $D$.
In particular $D$ misses $I_0$. Use a row
matrix $N$ consisting of $L$ and $card D$
coordinate rows on $CC^6$. In a fixed
order on $D$ form
$
           Delta_D=det N[hat(C)_j,(hat(C)_i)_(i in D)] .
$
We include the row choice in the index
$D$ when specifying functions. Some
choice has $abs(Delta_D)>=e^(-C A_0)$.
Indeed use the column bound of page twelve
and (19). Eliminate the first row in
the other columns by the first column.
The remaining columns have least singular
value at least $n^(-C)$ since their original
coefficients other than the first have
unit norm for a unit combination. Take
a coordinate minor and multiply by $y$.

#pagebreak()
= Legal equations

Call this recipe legal at an actual
center if the conditions of page fourteen
hold and
$
  abs(Delta_D)>=e^(-A_1), quad
                  hat(s)_i<=K quad (i in I without D) .      quad (22)
$
Use the closed convention. Some recipe
is always legal. For the raw regime also
use $D=emptyset$ everywhere, now allowing
$s_i<=X_0$ in place of the hatted
square bound, by (11).
All sums below take place on local sheets
at the actual center.

Take variables $w'$ and $mu_i$ for
$i in D$, writing $U'=(w',(mu_i)_(i in D))$.
Define at $z'=z(Y,w')$
$
 cal(B)_D (Y,U')=& H_(I without D) (z')
                   +omega(w')^(-3) C_j (z') \
              &+sum_(i in D) mu_i C_i (z') .                 quad (23)
$
At the center the initial values are $w$
and $lambda_i$ for $i in D$. Thus the
vector has norm at most $e^(-0.9R)$ by
(11). Use the roots from that center.
Solve
$
            N cal(B)_D=0, quad U_D=(w_D,(rho_i^D)_(i in D)) .
$
There is a holomorphic solution in $Y$
on a bidisk of radius $e^(-C K)$,
or $e^(-C X_0)$ for the raw regime.
At the center
$
           norm(U_D-(w,(lambda_i)_(i in D)))<=e^(-0.8R).
                                                               quad (24)
$
Use this solution near the specified
initial values. Write
$
   z_D=z(Y,w_D), quad g_i^D=G_i (z_D), quad
                        F_D=cal(B)_D (Y,U_D) .
$

#pagebreak()
= Uniform implicit estimates

Here are details with two separate costs.
Use $K'=K$ or $X_0$ according to regime.
On a bidisk of radius $e^(-C K')$ and with
$U'$ within $e^(-C K')$ of the initial
values, every undeleted square stays
within a tenth in relative value of its
central value. Use (11), (16), (17),
(22) on the two ranges. Take one branch on this
whole neighborhood. The field, coefficients
and their derivatives through any fixed
order in (23) cost $e^(C A_0)$, for constants
that can depend on the order. Indeed on a
square of depth $O(ell^9)$ use the formulas
directly. On smaller squares use (12) to
absorb the fixed powers of the reciprocal
by $abs(q_i)$. This also bounds all initial
$lambda_i$ on $I$. Each derivative of $z'$
involving $w'$ still costs only $e^(-D_j/2)$.

The columns of the $U'$ derivative of
$N cal(B)_D$ at the center are therefore
$
          N[-3 omega w^(-4) hat(C)_j,(hat(C)_i)_(i in D)]
                            +O(e^(-D_j/3)) .
$
Its inverse has norm at most $e^(C A_1)$
by (16), (22). Use a ball in $U'$ of
radius $e^(-C_7 A_1)$ in the coarse
regime, $e^(-C_7 X_0)$ in the raw regime,
with $C_7$ sufficiently large. The first
choice works even with this enlargement
since the only dependence of $z'$ on $U'$
has derivative at most $e^(-D_j/2)$,
and $K=o(D_j)$.
After multiplying by the central inverse
the derivative stays within $1/4$ of the
identity by the second derivative bound.
Take the parameter bidisk sufficiently
small after $C_7$. Contraction with (11)
then gives a unique solution and (24).
Implicit differentiation gives bounds
$e^(C A_1)$ on fixed derivatives of
$U_D,F_D,g_i^D$ there. In particular
$g_i^D$ and $hat(G)_i$ differ through
two derivatives by at most $e^(-D_j/3)$.

#pagebreak()
= Matching the solutions

In the contraction argument we may
shrink the uniqueness radius by any
fixed power, adjusting bidisk sizes.
We can also allow a fixed enlargement
of a chosen uniqueness ball by using
the derivative margin. In particular
on the same bidisk, for two such
arguments $U',U''$ in this ball,
$
 norm(U'-U'')<=e^(C A_1)
              norm(N(cal(B)_D (Y,U')-cal(B)_D (Y,U''))) .   quad (25)
$
For $D=emptyset$ the bounds hold on the
smaller raw bidisk without (22).

In the coarse regime the centers for a
given legal recipe use
only the sheets on $I without D$ and
the cube choice. Indeed any two actual
centers sufficiently close in $Y$ at
distance $e^(-C K')$ with those sheets
matched give the same germs wherever
used on smaller overlapping disks.
The initial $w$ values are within
$2e^(-D_0/3)$ plus $e^(C A_0)$ times the
displacement by (21). The initial $lambda_i$
for $i in D$ have modulus at most
$
                         exp(-c K n^(beta-d))
$
by (12), after decreasing $c$. These
differences fit well inside the uniqueness
ball since $A_1=o(D_0)$ and $A_1=o(K)$.
Ordinary root choices agree by (17).
Thus (25) gives the required agreement. In the raw regime
match on the actual projected sheets on
page thirty-two below.

At each actual center, for every $i in I$
including deleted indices, $g_i^D$ has relative change at
most $e^(-0.7R)$ from the actual $G_i$,
by (24), (11) and $X_0=o(R)$. With roots
matched there we consequently have
$
     norm(F_D), quad
      abs(rho_i^D-q_i (g_i^D)^(-3/2))<=e^(-0.6R) .          quad (26)
$
The second estimate uses $i in D$.
For either estimate use the fixed
derivative bounds or (12).

#pagebreak()
= The differential tests

For a scalar $g$ write
$
            cal(L)_g r=g partial_y r+frac(3,2) (partial_y g) r .
$
It kills $q g^(-3/2)$ on ordinary disks.
Our probes for a legal recipe are
$
               F_D, quad U_i^D=cal(L)_(g_i^D) rho_i^D
                                            quad(i in D).
$
The latter functions extend analytically
even through zeros of $g_i^D$, using the
solution of (23). For $f>=b_0/2$ let
$norm(dot)_f$ denote supremum on the
closed $y$ disk at fixed $t$ of radius
$e^(-f)$ about the center, using maximum
norm in vectors. Set
$
 M_D (f)=max lr((
   norm(F_D)_f, max_(i in D) e^(-f) norm(U_i^D)_f )) .
$
An empty second list contributes zero.
We use this formula also at raw precisions
with $D=emptyset$. All these log suprema
are nonincreasing and convex in $f$,
by three circles. A zero supremum gives
$-infinity$ throughout the applicable range.

Choose a fixed large constant $C_8$ after
the estimates on pages sixteen and seventeen
and the comparisons below. With sufficiently
large $C_9$ put
$
 W_D=&400 sum_(i in I without D)
                 (log abs(hat(G)_i)-C_9 ell)-100 K card D \
       &+ C_8 (log abs(Delta_D)-C_9 ell) .
$
Here and below $W_D$ with a recipe subscript
denotes a weight. The determinants are
polynomially bounded at actual centers.
Thus $-C n K<=W_D<=0$. These weights are
pluriharmonic on the indicated sheets
with local Lipschitz bound $e^(C K)$.
Use weight zero for the raw test.

#pagebreak()
= Changing the list

Consider two legal recipes $D subset.eq J$
including the case of the same list with
different rows. In this section both are
coarse unless specified. Write $r_f=e^(-f)$,
$Delta=n^(-5)$. We claim
$
             M_J (f+Delta)<=e^(C A_1) M_D (f).              quad (27)
$
The constant is independent of $C_8$.
The same holds for $D$ raw when the
whole disk fits well within the raw
charts, say $f>=n^epsilon X_0/2$.

Indeed, for $i in J without D$, let
$lambda_i (z')=q_i G_i (z')^(-3/2)$ on
the ordinary branch of (23) for $D$.
Introduce
$
                E_i=rho_i^J-lambda_i (z_J).
$
Insert $(lambda_i (z_D))_(i in J without D)$
as additional arguments in $U_D$, getting
$tilde(U)_J$. Then
$
             cal(B)_J (Y,tilde(U)_J)=F_D .
$
We can use (25) for $J$ at these arguments
since $r_f$ is much smaller than the
chart radius, and (24) and the derivative
bounds give closeness to the initial
values. Therefore on the disk
$
  norm(U_J-tilde(U)_J)+norm(F_J)+sum abs(E_i)
                               <=e^(C A_1) norm(F_D) .         quad (28)
$
Use (25) first and then the derivative
bounds for (23) and the added ordinary
terms. Conversely, using $U_J$ restricted
to $D$ and (25) for $D$ gives
$
      norm(F_D)<=e^(C A_1)(norm(F_J)+sum abs(E_i)) .         quad (29)
$
Indeed the field at these arguments
differs from $F_J$ by the sum of the
$-E_i C_i (z_J)$.

#pagebreak()
= Bounds for the Euler terms

For $i in J without D$ we have
$
                      U_i^J=cal(L)_(g_i^J) E_i .
$
For $i in D$, (28) bounds
$abs(rho_i^D-rho_i^J)+abs(g_i^D-g_i^J)$
by $e^(C A_1) norm(F_D)$.
Cauchy's estimate on the disk at
$f+Delta$ costs $C/(r_f Delta)$ for
a first derivative. Thus
$
  r_f norm(U_i^J-U_i^D)_(f+Delta)
                    <=e^(C A_1) norm(F_D)_f                 quad (30)
$
by the product rule. This also holds
with $U_i^D=0$ for the additional indices,
by the equation above. Equations (28)
and (30) give (27).

We will need an inverse comparison with
some control on the central values of the
$E_i$. On the ordinary disk for $D$,
$g_i^J$ varies by less than a tenth in
relative value for $i in J without D$.
Indeed these squares have depth at
most $K$ or $X_0$ up to negligible error
and we used a smaller disk. Integrate
$
     partial_y ((g_i^J)^(3/2) E_i)
                             =(g_i^J)^(1/2) U_i^J
$
on radii. With superscript $c$ for the
center, it follows that
$
 norm(E_i)_f<=C abs(E_i^c)
                       +C e^(s_i) M_J (f) .             quad (31)
$
Use (29) and (30) now to obtain
$
 M_D (f+Delta)<=e^(C A_1)
      lr((sum abs(E_i^c)+e^s M_J (f))) ,                     quad (32)
$
where $s=max({0} union {s_i:i in J without D})$.
For an empty difference just use $s=0$. For coarse $D$ one can replace
$s_i$ in (31), (32) by $hat(s)_i$, increasing
the constants by (17).

#pagebreak()
= The two ranges

Define
$
        Lambda=frac(T,100 ell), quad gamma=10^(-10) ell^(-4) .
$
Use the following scores in their ranges,
including endpoints,
$
 & b_0<=f<=n^(2epsilon)X_0, \
 & quad P(f)=max_D (log M_D (f)+W_D) , \
 & n^epsilon X_0<=f<=4T, \
 & quad P^0 (f)=log M_emptyset (f) .
$
The first maximum uses all legal recipes.
In the second we use the raw regime.
Both ranges have length ratios bounded
by powers of $n$ and they overlap.
Throughout the coarse range even its
upper endpoint times any fixed power of
$ell$ is $o(gamma Lambda)$. We also have
$
                  n K+X_0=o(gamma Lambda).
$
These follow from the scale choices,
including $xi+50epsilon<1$.

For either choice of score and precision
denote its value by $P'(f)$. Take
$
 Z=max lr((c_0 T/10,max_(f,"choice")
                     (P'(f)+Lambda log(f/b_0)))) ,           quad (33) \
               c_0=epsilon/1000 .
$
Every score is at most $C A_1$ by the
chart bounds, so $Z<=0.04 T$ for large
$n$. Within twice the lower endpoint
$b_0$ the expression in the inner
maximum is at most $C A_1+Lambda log 2$.
For $f>=2T$ in the raw range it is
negative by (26) and the derivative
bound $e^(C A_1)$ on the small disk.
Hence every maximizer reaching the
floor uses interior overall scales.


#pagebreak()
= Three comparisons

Suppose $b$ is in one range and
$0.99 b,1.01 b$ stay in the overall
interval. In that range use also the
same formula at either neighbor outside
the range, on the available disks.
Then throughout the actual space,
for each $f=b,0.99 b,1.01 b$,
$
             P'(f)+Lambda log(f/b_0)
                            <=Z+o(gamma Lambda) .             quad (34)
$
Only the range changes need checking.
For a coarse test beyond its upper
endpoint use (27) with raw input at
$f-Delta$. The loss is at most
$C A_1+O(Lambda Delta)$ in the expression
on the left. For a raw test falling below
its own lower endpoint, apply (32) at
$f-Delta$ with raw $D$ and any legal
coarse $J$. The central values cost at
most $e^(-0.6R)$ each by (26).
Thus the log score is at most
$
         max(-0.5R,P(f-Delta))+O(A_1+X_0+n K).
$
Here $f-Delta$ remains in the coarse
range. All errors fit (34).

We next give the estimates when one
coarse test nearly wins. They apply
both to proving continuity of (33)
and to the construction of the sign test.
Use numbers $H_0,psi$ with
$
           abs(H_0)<=C T, quad abs(psi)<=10^(-6) Lambda
$
at an actual point. Suppose
$
 Q(f)=H_0+P(f)+psi<=2 gamma Lambda-Lambda log(f/b)
                                                               quad (35)
$
at the three precisions, and
$Q(b)>=-40 gamma Lambda$. These are
the hypotheses for the next comparisons.

#pagebreak()
= Consequences of a large score

For any recipe within one log unit of
winning at $b$,
$
 log M_D (1.01 b)-log M_D (b)
                                  <=-0.009 Lambda, \
                      log M_D (b)>=-C T .                    quad (36)
$
This follows by subtraction, using the
same weight. In particular by convexity
$
          log M_D (b+log 2)<=log M_D (b)-c Lambda/b .
$
Here $c>0$ is absolute and $Lambda/b$
grows faster than $A_1$ if
$n^(1+d+20epsilon)/ell$ dominates
$b A_1$. In fact
$
        b A_1<=n^(xi+d+29epsilon)=o(Lambda)
$
by (1) and the choice of $epsilon$.
Thus $norm(F_D)$ at the center is
$o(e^(-C A_1)) M_D (b)$ for every fixed
$C$. This comparison will allow insertion
of a deletion.

We also have
$
                        H_0>=0.3 Lambda .                    quad (37)
$
In fact $M_D (b/2)$ is bounded by
$e^(C A_1)$ since $b/2$ still dominates
the log chart cost. Convexity and (36)
give $log M_D (b)<=C A_1-0.45 Lambda$.
Use $W_D<=0$ and the lower score bound.

Finally if $log M_D (b)>=-C T$, then
$
            log M_D (b+Delta)>=log M_D (b)-o(1).             quad (38)
$
Interpolate between $b-1$ and $b+Delta$
using the upper bound at $b-1$ and
$T Delta=o(1)$. These arguments are
valid also if some components vanish
identically since the vector supremum
is positive.

#pagebreak()
= Guarding all choices

For every recipe within one of the
maximum as on page twenty-three we claim
$
 abs(Delta_D)>e^(-A_1/2), \
 hat(s)_i>K/5 quad(i in D), quad
                   hat(s)_i<K/2 quad(i in I without D).       quad (39)
$
First change only the rows to a choice
with determinant of modulus at least
$e^(-C A_0)$. At worst $C A_1$ in log
is lost in $M_D$ by (27), (38), taking
the original recipe for $J$. The
determinant weight would more than
compensate if the first inequality failed.
Choose $C_8$ large after these estimates.

If $i in D$ has $hat(s)_i<=K/5$, remove it
from $D$ and choose any good rows as on
page fourteen. The new recipe is legal.
Again the log loss in $M_D$ is at most
$C A_1$, whereas the weight gains
$
              100K-400(hat(s)_i+C_9 ell)-O(C_8 A_1)
                         >=19 K .
$
This proves the second assertion.

If $i$ is undeleted with $hat(s)_i>=K/2$,
insert it to form $J$. This is allowed by
page twelve and the second assertion.
Use good rows. In (32) the central term
$abs(E_i^c)$ is at most
$e^(C A_1) norm(F_D)^c$ by (28).
Thus (36), (38) and $A_1=o(Lambda/b)$
allow absorption of this term even
after the prefactor of (32). We obtain
$
             M_D (b)<=e^(hat(s)_i+C A_1) M_J (b).
$
The weight gains $400(hat(s)_i+C_9 ell)
-100 K-O(C_8 A_1)$, a contradiction.
This proves the guard.

#pagebreak()
= Continuity and comparison

The inner maximum in (33) above its
floor uses recipes strictly inside
their legal regions. Indeed if the
maximizer uses the coarse range take
$
       H_0=-P(b), quad psi=0
$
and apply (34), (35), (39). This choice
satisfies the size bound by the endpoint
estimates and (33). For raw maxima there
is no legality boundary. The finite
recipe list, closed convention and compact
scale intervals give upper semicontinuity,
using the charts with continuous branches
from pages sixteen and seventeen, also at
the edges of legality. At positive suprema
the coordinates and scores for a fixed
recipe and scale vary continuously.
The guard gives lower semicontinuity
above the constant floor. Thus $Z$ is
continuous. One can equally use strict
legality in (33).

At a coarse near point satisfying (35)
and its lower bound we need a particular
choice of probes on a whole chart.
Take any list $J$ with
$
   {i in I:hat(s)_i>=K-ell} subset.eq J
                      subset.eq {i in I:hat(s)_i>=K/2}.
$
Use *any* legal choice of rows for $J$.
Then
$
              log M_J (b)>=-H_0-psi-100 gamma Lambda .        quad (40)
$
Indeed take a winning $D$. By (39),
$J subset.eq D$. Use (27) with these
roles exchanged and (38) for $D$.
The lower bound before the comparison
was $-H_0-psi-40 gamma Lambda$ since
$W_D<=0$. The loss $C A_1$ fits the
difference. This also covers the case
of just changing rows.

#pagebreak()
= Reading a pole near a radial disk

Use the constants
$
     sigma=10^(-4), quad eta=10^(-5), quad kappa=10^(-7)
$
of the #fp. We show at the same near
point that for every $i in I$,
$
          s_i>=(1-eta)b
                       ==> D_i>=H_0-sigma Lambda .           quad (41)
$
Choose a legal recipe deleting $i$, for
example delete all labels of depth above
$K/2$ in hatted coordinates and choose
good rows. Take $f=(1-2eta)b$. The bound
(35), convexity between $0.99 b$ and $b$,
and $f+n K=o(gamma Lambda)$ imply
$
        log norm(U_i^D)_f
           <=-H_0-psi+(2gamma-200 eta log 0.99)Lambda
                      +f-W_D
           <=-H_0+0.3 sigma Lambda .                        quad (42)
$
For the last inequality use
$abs(psi)<=10^(-6)Lambda$.

The analytic function $g=g_i^D$ has
central modulus at most $2e^(-(1-eta)b)$
by (24) and the relative estimate on
page seventeen. Its radial
derivative has modulus at least $n^(-C)$
by (18). On the disk of radius $r_f$
it has a simple zero at displacement
smaller than $r_f/10$, with
$
                 g=x h_1, quad
       e^(-C A_1)<=abs(h_1)<=e^(C A_1),
$
where $x$ is displacement from the zero.
Indeed compare with the linear term on
the circle of radius $r_f/10$. The bound
on second derivatives $e^(C A_1)$ gives
the displayed bounds by the divided
difference formula. Here $eta b$ dominates
$A_1$.

#pagebreak()
= Recovering the coefficient

The identity
$
      h_1^(1/2) U_i^D=
              (x partial_x+3/2)(h_1^(3/2) rho_i^D)             quad (43)
$
uses a consistent branch on this disk.
Every power $x^p$ on the right receives
a multiplier $p+3/2$. Use Cauchy on
$abs(x)=r_f/2$ and sum at the original
center. This gives
$
          abs(rho_i^D)<=e^(C A_1) norm(U_i^D)_f .
$
By (24) this bounds the actual
$abs(lambda_i)$ up to $e^(-0.8 R)$.
Since $abs(G_i)<1$, (42) now gives (41).
This is the required clearance implication.

For later use, the same estimate from
(43) holds throughout $abs(x)<=r_f/4$
with an increased constant. In both
arguments $g$ can vary holomorphically
with the angular variable. We apply the
estimate fiber by fiber. There is no
need for a continuation of $q_i/g^(3/2)$
through its pole.

The scalar equation in (43) is why we
used normal variables for the other
columns. Direct restriction of the true
field to a graph obtained by solving just
one row can have small branch radius in
the presence of another pole. The
functions in (43) are available on a
larger disk even for two such poles,
and each equation can be inverted
independently.

We next verify that the scores have
enough initial size at (13).


#pagebreak()
= Large data at launch

For a suitable tilt $l$ on page eleven
we have at $Q_0$
$
                         Z>=epsilon T/200 .                  quad (44)
$
Use first coordinates $y,t'=t+l y$
without the tilt. At $Q_0$ use the
recipe deleting every $i in I$ with
$hat(s)_i>=K$. Choose good rows as on
page fourteen. The solution in these
coordinates is the same for all tilts
after change of variables. This follows
from the equations and uniqueness,
since the center and the rows are fixed.
A disk at constant $t$ through the center
uses the direction $(1,l)$ in $(y,t')$,
including in the derivative of the Euler
probe for this tilt.

Put $r'=e^(-f_0)$. We claim that for some
tilt at $Q_0$,
$
                       log M_D (f_0)>=-C n f_0 .              quad (45)
$
Suppose all the suprema are smaller
with sufficiently large constant $C'$ in
place of $C$. For each deleted $i$,
$hat(s)_i>K n^(3epsilon)$ by the choice of
$K$. Hence $abs(g_i^D)$ at the center
is much smaller than $r'e^(-C A_1)$
by page sixteen. Use (18) on each of the
tilted disks. The inversion (43) applies
with $r'$ in place of $r_f$ and shows
$
          abs(rho_i^D)<=exp(-C' n f_0+f_0+C A_1)
$
throughout the concentric disk of radius
$r'/10$. Here $f_0$ accounts for the
normalization of the Euler probe.

#pagebreak()
= Using the graph lower bound

Subtract the terms with $rho_i^D$ from
$F_D$ on these disks, using $rho_i^D$ as
defined on page fifteen. This gives the
true field for the list
$ {j} union (I without D)$ on the graph
$z_D$, with norm at most
$
                          exp(-C' n f_0/2).
$
For $j$ the root is $e^(-D_j/3) w_D$
and is nonzero by contraction. Every
other indicated square is nonzero by
the ordinary chart estimates.

The union of the smaller tilted disks
contains a complex ball of radius
$e^(-C f_0)$ in $(y,t')$. Indeed take
displacement in $y$ near $r'/20$ and
in $t'$ of modulus at most
$r'e^(-C_5 A_0)/100$. Each point there,
with $y$ displacement within $r'/100$ of
the specified value, uses an allowed tilt.
All restrictions agree on this set.

The spatial map recovers $y$ and
$Z_3=2y t'$ exactly from $z_D$. Its
derivative therefore has second singular
value at least $e^(-C A_0)$ there. For
example use the bounded linear forms for
$y,Z_3$ and the inverse derivative of
this explicit parameter map. Some pair
of spatial coordinates has a two by two
minor at least $e^(-C A_0)$ in modulus.
By the derivative bounds of page sixteen
and quantitative inversion on a smaller
ball, the image thus contains a holomorphic
graph over two such coordinates of radius
$e^(-C f_0)$. All constants are independent
of $C'$. This contradicts Theorem 1 of
the #ap, proving (45).

#pagebreak()
= Setting the priority

In applying the graph theorem the sites
have margin log cost $O(ell)$ and the
anchor is retained. We used no bound
on the reciprocal of the $j$ square.
The spatial dependence of this square
can be kept at full accuracy in (23).

Fix the tilt just obtained. The cost
in (45), including the weight $W_D$,
is $o(T)$, while the bonus at $f_0$ is
$
            Lambda log(f_0/b_0)=epsilon T frac(log n,100ell).
$
This proves (44). We now apply the
convex construction with
$
                phi(h)=h+h^2/4, quad Phi=Z+T phi(h).
$
Thus $Phi>=c_0 T$ at $Q_0$ by (13),
(15), (44) for sufficiently large $n$.
Where $h<=-0.1$ we have $Phi<0$ by
the upper bound on page twenty-one.

Use pages seven through ten of the #cb.
Take successive bands $[p,p+gamma Lambda)$
from $p=c_0 T$ past the upper bound,
and a grid of $h_0$ on $[-1,0]$ with mesh
at most $ell^(-4)$ and $O(ell^4)$ points.
Use grids of ratio $exp(gamma/10)$ in
both scale ranges, starting at their
lower endpoints, stopping within range,
keeping $b$ with both neighbors inside
the overall interval. Every maximizer
needed when $Phi>=c_0 T$ rounds down
to a kept point of its own range by
page twenty-one. The log score cannot
decrease under this rounding.

#pagebreak()
= The one-band task

Fix a band, a kept $b$ in its regime,
and $h_0$. On the relative open set
$
    Phi<p+1.5gamma Lambda, quad abs(h-h_0)<ell^(-2)           quad (46)
$
use
$
 H_0=Lambda log(b/b_0)-p+T phi(h_0)+gamma Lambda/5, \
                  psi=T phi'(h_0)(h-h_0).
$
Then (35) holds throughout this set,
using $P^0$ for $P$ throughout the raw
regime. Indeed (34) applies and
$
        T phi(h)=T phi(h_0)+psi+T(h-h_0)^2/4 .
$
Also $abs(H_0)<=C T$ and
$abs(psi)<=10^(-6)Lambda$. Call a point
near if $Q(b)>=-40gamma Lambda$.

We claim for each input window a continuous
test in $[0,1]$ on (46), subharmonic in
local evaluations on $U$, with
$
 "value" >= exp(-E_0) quad "on input where" Q(b)>=0, \
 "positive only at" Q(b)>-20gamma Lambda \
              "and within" exp(E_0) " output windows", \
                 E_0=C ell^C sqrt(n X) .                    quad (47)
$
Here the windows refer to all true roots
on the actual space. We give the details
of the reduction to the #fp with the
modifications of pages three to six of the
#cb. In particular the equations determining
our probes are nonlinear in the retained
strengths. We check where the additive
form in that proof is used and supply the
corresponding estimates.


#pagebreak()
= Projecting onto retained sheets

If the coarse near set is empty use zero.
Otherwise by (37) retain
$
              cal(P)={i in I:D_i<H_0-sigma Lambda}
$
in the coarse regime, and take $cal(P)=I$
in the raw regime. Thus $I_0 subset.eq cal(P)$.
Use a superscript $p$ for projection.
At *every* point of (46) solve
$
 z^p=z(Y,w^p), quad (v_i^p)^2=G_i (z^p) quad(i in cal(P)), \
         L(H_(cal(P)) (z^p)+omega(w^p)^(-3) C_j (z^p))=0 .
$
Use the unique solution near the actual
data in a disk of radius $e^(-C_7 X_0)$
in the normal coordinate, with the roots
continued from the actual ones. This is
the raw calculation on page sixteen.
Indeed in the raw regime it is exactly
the raw solution $w_emptyset$. In the
coarse regime the initial error is at
most
$
             e^(-0.9R)+e^(-H_0+sigma Lambda+C X_0)
                                       <=e^(-0.28 Lambda)
$
by (11), (37). All derivative bounds
there persist on the smaller list, with
the same contraction. Since $X_0=o(Lambda)$,
in either regime we have
$
  abs(w^p-w)+max_(i in cal(P)) abs(v_i^p/v_i-1)
                                      <=e^(-0.2 Lambda).
$
This defines continuous projections,
holomorphic on the interior by local
uniqueness. Their relative accuracy on
retained squares can be much higher than
that of the cone projection.

#pagebreak()
= Local domains on the projection

Use $(Y,w^p,(v_i^p)_(i in cal(P)))$ as
the sheet coordinates. By (41), at a near
point of the coarse test, and by (11)
in the raw regime,
$
                  s_i<(1-eta)b quad (i in cal(P)).           quad (48)
$
Throughout a bidisk in $Y$ of radius
$e^(-(1-3 eta/4)b)$ there is a local
continuation with $w^p$ derivatives through
order two bounded by $e^(C A_0)$. Indeed
repeat the contraction of page sixteen
at the projected center, with radius
$e^(-(1-7 eta/8)b)$ in $w^p$. The squares
stay close in relative value since
$eta b$ dominates $A_0$. The suppression
of fixed powers in (12) therefore still
gives the required derivative bounds.
The inverse of the single row derivative
costs only $e^(C A_0)$ as in (19).
Contraction applies by the ratio of the
radii. The shorter continuations used
below are unique and agree on short
triangles by these same disks.

The cube choice $w_0$ from page thirteen
is holomorphic on these sheets. Indeed
use the cone roots on $I_0$ matched in
angle, then the cube choice close to
$w^p$. At actual projections this gives
the original $w_0$ by (21). Replace
$s_j$ in (15) using $w_0$ to form
$hat(psi)$ from $psi$. This is
pluriharmonic with derivative cost
$e^(C A_0)$. It agrees with $psi$ up to
$o(1)$ at *every* actual projection
by (21), before requiring nearness,
since all the multipliers have at most
polynomial size.

#pagebreak()
= Comparing close sheets

For later fiber counts take any two
near projections. Either may move by
continuation up to $10 e^(-V)$ in its
own base coordinates, where
$V=n^C$ is sufficiently large after
the precision powers. Use primes on
the second point. Assume the two $w^p$
are relatively close, within $1/10$,
and that each pair of corresponding
retained roots differs by at most
$pi/2$ in angle. We claim
$
                 abs(w^p-(w^p)')<=e^(C A_0) norm(Y-Y').
$
First, all retained coefficients satisfy
$
   abs(q_i (v_i^p)^(-3)-q_i ((v_i^p)')^(-3))
                     <=e^(C A_0) norm(z^p-(z^p)') .
$
To see this, divide the difference of
squares by the sum of the roots, of
modulus at least the larger root modulus.
After factoring the inverse cubes it
suffices to bound $abs(q_i)$ times the
inverse fifth power of the smaller root
modulus. This is bounded by $e^(C A_0)$
by (12) at the corresponding actual center,
with small relative changes. Thus the
difference of $H_(cal(P))$ has the same
bound. In the projected row equation
$abs(L C_j (z^p))>=e^(-C A_0)$. Factor
the difference of the two inverse cubes
of $w^p$, using their relative closeness.
This gives
$
      abs(w^p-(w^p)')<=e^(C A_0) norm(z^p-(z^p)') .
$
For base distances at most $e^(-C A_0)$
with sufficiently large constant, use
the formula on page eleven and absorb
the term with $e^(-D_j/2)$. For larger
distances the size bounds suffice.

#pagebreak()
= Consequence for matching

In particular for equal $t$ and
$abs(Delta y)<=5e^(-(1-3 kappa)b)$ the
preceding angle and cube hypotheses imply
matching sheets on the connecting segment.
Indeed the bound for $w^p$ places the
second point in the uniqueness disk
of page thirty-three at the first.
The squares change by $o(1)$ in relative
value there by (48). Thus the angle
hypotheses pick the unique continued
signs, and contraction gives the same
$w^p$. We may use a disk centered at
a witness obtained by continuation, with
a factor two reduction in the radii,
since the prior base displacement at
most $10e^(-V)$ is negligible.

This is needed when just two extra
signs in a coarse box can have very small
squares. The position bound divided by
the square size alone would be inadequate
if the two positions came from different
solutions of the row equation.

We will also use the converse elementary
observation. When the retained data
match by continuation on these segments,
the coarse information agrees as local
determinations. In particular for all
$abs(hat(G)_i)>=e^(-2K)$ the hatted
roots can be read by the closest sign
from $v_i^p$. This follows from the
absolute difference $e^(-D_j/3)$ in (17)
and the same comparison on the continued
sheets, using $K=o(n^beta)$. These roots
therefore agree on the larger coarse
charts wherever bounded away from the
threshold. The same holds for $w_0$,
using all the $I_0$ roots. This argument
requires no continuation of the tiniest
roots on the larger disks.

#pagebreak()
= Restricting a nonlinear probe

In the coarse regime use one probe for
$F_D$ with weight $W_D$ and one for each
$U_i^D$ with weight $W_D-f$ at precision
$f$. Write $A$ for any of these probes.
Use $A^p$ for the following analytic
function. Keep the same $D,N$ and solve
(23) with $I without D$ in its right side
replaced by $cal(P) without D$. Use the
solution near the initial variables of
page fifteen. Use all the free columns
of $D$, including any off $cal(P)$.
This gives the restricted $F_D$ or Euler
expression by the original definition.

On a bidisk of radius $e^(-C K)$ at any
legal center we have
$
 norm(A^p)<=e^(C K), quad
          norm(A-A^p)<=exp(-H_0+sigma Lambda+C K) .           quad (49)
$
Indeed any omitted ordinary summand is
bounded by this last expression by (22)
and its coefficient, also through two
derivatives after increasing $C$.
The omitted sum has the same type of
bound, smaller than $e^(-0.29 Lambda)$
by (37). Hence (25) and the contraction
argument apply with the new equations
and the solutions differ by the same
bound as in (49). Cauchy on a smaller
bidisk handles differentiation in
$U_i^D$, using a further $O(K)$ in the
log cost.

The restricted functions agree on small
overlaps with matching retained data when
the recipe is the same. Indeed page
seventeen applies with $w_0$ and the
retained undeleted signs only. In
particular (49) holds for each actual
choice of the omitted signs separately,
with one common restricted function.

#pagebreak()
= High Taylor terms

Here we check pages seven through ten
of the #fp. Use
$
             mu=Lambda/b, quad k=ceil(110 sigma mu)
$
in the coarse regime. Write
$B_k (A)$ for the function of $v$ obtained
by taking $A(y+v,t)$ minus its Taylor
polynomial in $v$ through order $k-1$.
Then on $abs(v)<=e^(-b)$,
$
 norm(B_k (A-A^p))<=exp(-H_0-8 sigma Lambda) .
$
Indeed use (49) with Cauchy on the larger
chart. The gain is $k(b-C K)$ in log
up to a bounded loss and
$
        k b=(0.011+o(1)) Lambda, quad k K=o(gamma Lambda).
$
The full Taylor polynomial we removed
is small as well, by (35) at $1.01b$.
Its norm is bounded by
$
  k exp(-H_0-psi-w'(1.01 b)
       +(2 gamma-log 1.01)Lambda+0.01 b k)
     <=exp(-H_0-0.009 Lambda)
$
where $w'$ is the individual weight.
Indeed $abs(w')=O(n K+b)=o(gamma Lambda)$.
Thus for every legal probe,
$
 abs(norm(A)_b-max_(abs(v)<=e^(-b)) norm(B_k (A^p)))
                       <=exp(-H_0-7 sigma Lambda) .           quad (50)
$
This is valid at every actual point of
(46). The high Taylor terms let us forget
the omitted signs even when the whole
summand could exceed the target accuracy.

In the raw regime use exact components
of $F_emptyset$ separately. For each,
use its own $Q$ and near set with the
same upper bounds. Take their maximum
in (47). We need neither (49) nor (50).

#pagebreak()
= A common local score

In the coarse case form the score
$Q^*(b)$ by replacing $psi$ by $hat(psi)$
and using the restricted suprema in
(50) for $Q(b)$. Around a near projection
use the recipes legal at its center on
the neighborhoods
$
       abs(Delta y)<e^(-(1+kappa)b), quad
                         abs(Delta t)<20 e^(-V)              quad (51)
$
on the same retained sheets. Here $V=n^C$
is sufficiently large after all fixed
precision powers. On these neighborhoods
$Q^*$ is finite, continuous, plurisubharmonic
and agrees up to $o(1)$ with $Q$ at the
center. It has Lipschitz bound $J e^b$
in $y$ and oscillation $o(1)$ in $t$, with
$J=e^(C K)$. We give details since the
restricted recipes can be different from
the equations used on actual points.

For any probe take as reference the larger
of $norm(A)_b$ at the center and
$
       exp(-H_0-psi-w'(b)-50 gamma Lambda).
$
On the disk enlarged by the factor
$1+n^(-C')$ the norm of the full $A$
is at most twice this reference, using
$C'$ sufficiently large. Indeed interpolate
log suprema between the original disk and
the larger chart with upper bound $C K$
in log. Their difference with the reference
at the original disk is at most $C T$
from above. The same bound with a factor
three holds for the indicated displacements
in $t$ by Cauchy and increase of $V$.

#pagebreak()
= Agreement of the germs

Differentiate the full Taylor tail on
(51) with respect to the center in $y$.
It costs $n^C e^b$ times the reference by
Cauchy on the slight enlargement. This
uses the estimate separately for the
function and each Taylor term, differentiating
its coefficient of order below $k$ with
one additional derivative and the
factorials included. The difference of
the full and restricted tails has the
same bound by (49) with the gain of page
thirty-seven, allowing a factor $n^C e^b$.
For $t$ changes use the absolute Cauchy
bounds and large $V$ as on page ten of
the #fp.

Consequently, using (50), the weights
and their derivatives, only candidates
within one log unit at the center can
win anywhere on (51). The floor for
the references is below the near
threshold by $10 gamma Lambda$ in log.
These are exactly the estimates of pages
nine and ten of the #fp needed for
the preceding local score assertions.
Plurisubharmonicity follows from taking
suprema of log norms of holomorphic
evaluations, with pluriharmonic weights.

By (39) every possible winner remains
legal at a near center with overlapping
neighborhood on the same sheets. Indeed
changes in the square and determinant
tests in (22) and in the deleted depth
test are negligible at their thresholds,
by the polynomial formulas and $K=o(b)$.
Thus the maxima agree there, by the
agreement after (49). For raw components
use their own near set and the exact
supremum. There is no legality issue.
The proof is the same with $J=e^(C X_0)$
and $K$ replaced by $X_0$, omitting
Taylor deletion. In either case
$log J=o(b)$ and $log J=O(X)$.

#pagebreak()
= Selecting charts

In applying pages eleven through thirteen
of the #fp use the cyclic order of the
#ct restricted to $cal(P)$, and the
retained roots $v_i^p$ at their projected
spatial positions. There are
$O(n^(2/3))$ crossings of any modulus
threshold on this order. Shortcutting
preserves this bound. At actual points
we have polynomial upper bounds on the
squares. Only three can have depths
above $C_6 ell$ and their depths on
$cal(P)$ are bounded by $X_0$ by (11) and the projection.

Thus for each of the cyclic products $W$
there,
$
 log W<=C_(10) X, quad
           log W>=-C' X " permits " exp(O(X)) " windows"
$
on the retained roots for every fixed
$C'$. The total variation cost is
$O(n^(2/3) ell+X_0)$. For the window
bound use the cycle expansion on page
twelve of the #am and the polynomial
number of sector and rounded edge lists
by sign conditions in $z^p$ of fixed degree.
No count involving the degree of (20)
is required. There are at most three
choices over fixed retained data.

At matching near points polynomially
many choices of phases suffice for
$log W>=-C/n$ as on page twelve of the
#fp. Indeed the projection gives the angular
agreement with actual roots. Use
$
            h'=1+Q^*(b)/Lambda+
              frac(gamma,100 C_(10) X)(log W-C_(10) X)
$
on (51). The cyclic term is plurisubharmonic
with Lipschitz cost $J e^b$ there by (48)
and page thirty-three. Use relative root
changes, allowing polynomial factors
for the regularized cyclic weights.
Take as centers near points with
$h'>=1-12 gamma$. At these points
$log W>=-C' X$ by (35) and the comparison
of scores. At matching launches for
this phase choice with $Q(b)>=0$,
$h'>=1-0.02 gamma$.

#pagebreak()
= The coarse coordinates

For the net of centers at spacing
$d_0=e^(-C_(11) K)$ use
$
       (Y,w_0,(chi(e^K abs(hat(G)_i)) hat(v)_i)_(i in cal(P))) ,
$
where the smooth cutoff $chi$ is zero
up to one and one from two on. Set
the product to zero below cutoff, using
the choices on page thirty-five above
it. The coordinate $w_0$ has bounded size
and first two derivatives in the sense
of page thirteen. The number of centers
is at most $exp(C X)$. Indeed use the
window count on page forty and a
mesh of sufficiently small spacing
$e^(-C K)$ in the six real coordinates
of $Y,w_0$. The cutoff roots have Lipschitz
cost $e^(C K)$ in $Y$ within a window
on $v_i^p$, since the hatted angles
agree to $o(1)$ wherever used. Factor
differences of squares when
above cutoff and use the cutoff at
its edges. The range of $Y,w_0$ costs
$e^(C A_0)$.

In a ball of radius $100d_0$ all retained
root choices above twice the cutoff are
fixed, except possibly two, using page
twelve. In more detail, if the square
at the center is above twice the cutoff,
the local branches are separate and
cutoff values distinguish them since
$d_0$ is much smaller than $e^(-K)$.
The two other labels may each have both
signs when relevant. The $I_0$ roots
are in the first group by (11), and
the cube choice is matched by separation.
The same mesh argument now gives $J$
nearby centers. Choose $C_(11)$ sufficiently
large after the bidisk constants used
on the next page. In the raw regime
use $(Y,w^p,(v_i^p)_(i in cal(P)))$ without
cutoff and replace $K$ by $X_0$. The
mesh uses $Y,w^p$ and ordinary branch
bounds $e^(C X_0)$ on the row graph,
by pages sixteen and thirty-two.

#pagebreak()
= A common choice per chart

In a coarse chart about a net point take
$
           D={i in I:hat(s)_i>=3K/4}
$
at that point. Use one choice of good rows
from page fourteen there. These remain
legal and the list satisfies the two
inclusions of page twenty-five throughout
distance $12d_0$ by the threshold slack
and the derivative bounds. This includes
all near points there, even those below
the threshold on $h'$. The weights and
probes needed in (40) are therefore
available.

All undeleted retained signs agree in
this range on the common local branch,
since their hatted squares exceed twice
the cutoff at the net point. The same
holds for $w_0$. Thus by (49) the vector
$A^p$ of *all* restricted components for
this recipe is a single analytic function
on a bidisk of radius $e^(-C_(12) K)$
with upper bound $J$. Use $C_(12)$ large
before $C_(11)$ and shrink for fixed
enlargements of the chart. In particular
the small deleted roots and their choices
are immaterial to this vector.

Use the analytic vector
$
                    B'=frac(e^(-k b),k!) partial_y^k A^p
$
on half the bidisk. At each near point
in range we have, with $epsilon'=0.00014$,
$
      log norm(B')_b>=-H_0-epsilon' Lambda/2 , \
      log norm(B')_f<=-H_0-Lambda log(f/b)+0.9 epsilon' Lambda \
                  quad (f=0.99 b,1.01 b).                    quad (52)
$
In the raw case take instead the fixed
component without differentiation, with
its own near points and with $X_0$
in place of $K$. Indeed by uniqueness
on the raw bidisk all these centers in
range are on one solution sheet, taking
the mesh sufficiently fine.


#pagebreak()
= Derivative estimates

For the lower bound in (52), (40) and
$abs(psi)<=10^(-6)Lambda$ supply a
component with log supremum at least
$-H_0-(10^(-6)+100gamma)Lambda$ before
taking the Taylor tail. Use (50) and
the integral remainder on radii. The
tail is bounded in norm by $norm(B')_b$,
giving the lower bound.

For the upper bounds at the two neighbors,
apply Cauchy with radius $e^(-f)$ to
the full probe on the disk with radius
$2e^(-f)$. The log loss in the enlargement
is $O(T/b)$ by interpolation from the
larger chart, using the score upper
bound at $f$ as reference. Use (35)
and absorb the individual weights of
size $o(gamma Lambda)$. Differentiation
with normalization costs at most
$
                   0.01 k b<=0.000111 Lambda
$
in log. The error from (49) after
differentiation has log upper bound
$
           -H_0+sigma Lambda+C K-k(b-C K)
                         <=-H_0-0.0108 Lambda .
$
These estimates fit the upper bounds of
(52), since $0.9 epsilon'=0.000126$ and
$log(1.01)<0.0100$. Here $T/b=o(gamma Lambda)$.
In the raw case (52) follows from the
score bounds and the component's own
near condition. All log suprema used
as upper bounds on the larger bidisks
are $O(T)$ from above.

This proves the analytic comparisons
needed on a box. We give the remaining
checks for the passage to surfaces, since
both the extra cube choice and the
possibly large values of $t$ enter there.

#pagebreak()
= Counting on a single fiber

In a coarse chart use pages sixteen and
seventeen of the #fp to replace $B'$ by
one scalar analytic function on the chart.
Take random independent polynomial
multipliers of degree $d'=ceil(ell^2)$
in $y$ with coefficients in the unit disk.
The log cost of a uniform bound on the
multipliers is $O(d' A_0)$, and in the
lower estimate on a circle about a given
center the cost is
$
                      O(d'(b+A_0))=o(gamma Lambda) .
$
Indeed division of each root factor by one
plus its root modulus gives this bound
after avoiding the roots on a circle with
radius between twice and three times
$e^(-b)$. Thus the conditional failure
probability is at most $exp(-c d' epsilon' Lambda)$
as there, paying for an $e^(-C T)$ net in
the base coordinates since $d' Lambda/T$
tends to infinity. There is only one analytic
vector in a chart. We obtain (52) with
$epsilon'$ for both errors and the lower
bound at $b-2$. In the raw case take
the same component directly.

Use $R_l=e^(-(1+l kappa)b)$ for integer
subscripts, unrelated to the cutoff $R$.
Jensen's formula on page eighteen of
the #fp gives at all the indicated near
points in a chart
$
    "more than" 0.95 Lambda/b " zeros within " R_(10), \
    "fewer than" 1.05 Lambda/b " zeros within " R_(-10)
$
counting with multiplicities in the fiber.
The comparisons there only use the log
upper bound $C T$, the preceding three
bounds and $T e^(2-4kappa b)=o(Lambda)$.
They apply also when $Lambda/b$ is small.

#pagebreak()
= Witnesses

Use pages nineteen through twenty-two of
the #fp. Take witnesses in open bidisks
of radii $4e^(-V)$ in $Y$ around the
centers selected on page forty,
on their retained sheets including (20).
Their squares on $cal(P)$ still satisfy
$abs((v_i^p)^2)>e^(-(1-eta/2)b)$ by (48).
Near a center the scalar in the preceding
paragraph has a value at least $e^(-C T)$
on its fiber disk of radius $e^(-b+2)$.
It costs $e^(C T)$ in supremum on a bidisk
of radius $e^(-C K)$, using $X_0$ for $K$
in the raw regime. Choose this last radius
with ample room beyond the net size.

Thus the local matching on page twenty
there holds with $V$ sufficiently large.
There are $O(T)$ relevant roots by Jensen.
After Blaschke factorization the unit
has a log lower bound $-C T$ by Harnack.
Outside disks of radius $e^(-1000 T)$
about these zeros there is a lower bound
$e^(-n^C)$ with the power chosen before
$V$. This works also in the raw range
where $b<=4T$. Rouché gives matching to
$e^(-500T)$ for the base changes and
Taylor approximations there. Thus at
witnesses in range the inner count at
$R_8$ remains above $0.90 Lambda/b$
and the outer at $R_(-8)$ below
$1.10 Lambda/b$.

Identify witnesses at equal $t$ within
$R_(-3)$ in $y$ and with matching sheets.
Even at five times this distance the same
comparison works on the short segment
by (48) with the relaxed exponent above,
$eta/2>10 kappa$ and page thirty-three.

#pagebreak()
= The quotient and its representatives

Matched witnesses are in a common chart
in range since their net coordinates
differ by at most $J$ times the displacement.
Their inner lists intersect by the counts,
giving distance below $2R_8$. Thus the
comparison is transitive. The strict gain
and local continuation give a Hausdorff
Riemann surface with coordinate $t$ on
the quotient as on page twenty-one of
the #fp. There are at most $exp(C X)$
points over a given $t$. Indeed in each
chart $O(T)$ roots suffice to meet the
inner lists. In the coarse case split
the at most two small retained signs
in this chart into eight sectors each.
All other retained roots are matched
in angle. The cube choice $w_0$ is fixed
in the chart by page forty-one and both
$w^p$ values are close to it by (21)
and page thirty-two. Witnesses sharing
a root are within $2 R_8$ in $y$. Thus
each sector group sharing that root lies
in one class by page thirty-five. In the
raw case the chart itself fixes the sheet.

Take $K_0,K_1$ as on page twenty-two
there, images of the closed bidisks of
radii $2e^(-V)$ and $e^(-V)$ about the
centers including their limits. They
are compact with $K_1 subset intt K_0$,
using the sheet extensions on page
thirty-three. Choose a relatively compact domain
$O$ containing $K_1$ with analytic
boundary and closure in $intt K_0$.

On this domain apply pages twenty-three
and twenty-four there. Use Taylor
approximations of polynomial degree and
error $e^(-V)$ on the smaller bidisks,
possible by the larger chart bounds.
The projection disks and holomorphic
representatives $Y_D=(y_D (t),t)$ there
obey (18), (19) there, now using $D$
locally for a disk with chart. In
particular for every assigned witness
$
                          abs(y_D (t)-y)<=R_4 .
$
We explain the relevant costs next.

#pagebreak()
= Coordinate and occupation costs

In the projection disk construction all
coordinate ranges have size at most
$e^(C A_0)$. Thus the omitted grid values
for testing oscillation cost $J$ per
root or rescaled difference, where
$J=e^(C K)$ in the coarse regime and
$e^(C X_0)$ in the raw regime. As on
page twenty-three of the #fp, the
polynomial degrees, bounded log inverse
radii $O(V)$ and chart neighbor counts
give at most $J$ disks per chart of
bounded overlap there. In particular
$log J=o(b)$. The matching and block
comparisons use only the base plane
and the two root counts on page forty-five.

Continue retained signs from an assigned
witness to its representative along
the row graph of page thirty-three,
including $w_0$ by (20). This is unambiguous by
the quotient relation. In the net
coordinates of page forty-one the
first two derivative bounds along such
a representative are $J/r_D,J/r_D^2$
for disk radius $r_D$, as on page
twenty-five there. For the new coordinate
use the two-derivative bound on page
thirteen and Cauchy for the base
representative. The raw case uses the
bounds of page sixteen on its larger
sheet disk, including $w^p$ and all
retained roots with cost $e^(C X_0)$.
The same net coordinates
change by at most $J R_4$ between witness
and representative.

Therefore the cutoff and smoothing
on pages twenty-five and twenty-six
there give (20) there with the present
$J,X$. To check occupation, on each
interval of displacement at most
$e^(-C K)$ in the smoothed base, the
$I_0$ roots and cube branch persist
on a larger single bidisk. Their choice
is fixed by continuation and quotient
matching. Thus this interval costs
$J$ possible disks, using the same
argument for the cutoff roots as there.
Use $X_0$ for $K$ in the raw case,
where the whole raw sheet persists
on a larger single bidisk.

#pagebreak()
= The sign test on the surface

The occupation estimate just invoked
uses bounded base size, the inverse
stopping radius and disk potentials.
Here all three costs are bounded by
$J$. In particular the factor $J e^(-b/2)$
in its absorption is negligible. Use the
germ $h'$ of page forty at a
representative, locally with its sheet
choices. The comparison at the *same*
$t$ with any assigned witness has error
at most $e^(-3 kappa b)$ by (51) and the
Lipschitz bounds. The bump average and
boundary argument on page twenty-seven
of the #fp thus apply since also
$J e^(-3 kappa b)=o(gamma)$. We obtain
boundary data in $[0,1]$ of harmonic
mean at least $gamma$ at the launches,
supported where the averaged score
exceeds $1-5 gamma$.

Use every hatted square at the smoothed
base $Y_*$ in the sign test, even at
labels dropped from the surface equations.
At points of the compact part these
positions have polynomially bounded
hatted squares, since a center is within
$O(R_4+e^(-V))$ in the base and the
polynomial derivatives there cost at
most $e^(C A_0)$. The mixed term in
the Laplacian calculation on page
twenty-eight there costs at most
$
           e^(C A_0) sqrt(J) e^(-b/4) cal(R)
                        <=e^(-b/5) cal(R)
$
in its notation. Thus the same two
integrals are bounded by $exp(C X)$
and $C n ell^2$ respectively. The second
bound uses the logarithmic cutoff at
$delta/5$ with polynomial range on the
active part of each square. In particular
$A_0$ does not replace $ell$ there.

#pagebreak()
= History and attachment

As on page twenty-eight of the #fp
the upper Green level for one pole on
$O$ lies over the local section at fixed
$y$. Use $log(e^(C A_0)/abs(t-t(q)))$ for
the comparison at a pole $q$. Level
$2V+O(1)$ suffices with the stated
choice of $V$. Sector words on the base
have polynomial count by sign conditions
for the fixed-degree hatted squares.
Use the Green construction there with
$
        l'=ceil(ell sqrt(n/X))
$
levels per constant log interval and the
cost estimate on page six of the #cb.
Both log costs are bounded by
$
          C ell ( l' X+1+(1+n ell^2/l')/gamma)
                                     <=C ell^C sqrt(n X) .
$
The test on square root choices above
$overline(O)$ is invariant under flipping
any sign at hatted squared modulus
below $delta/4$. This includes the
identically zero square at $j$.

Attach as on pages twenty-nine through
thirty-one of the #fp. Use equal $t$,
distance at most $R_2$ in $y$, and
matching retained data by continuation
along the segment on the projected row
graph of page thirty-three, including
$w^p$ and thus also $w_0$.
For an attachment with even twice the
tolerance, a winning recipe of the nearby
center is still legal by (39). Its
restricted tail and $hat(psi)$ continue
within (51), differing in score by $o(1)$.
At the attached actual point we can use
(50) for its own full probe because the
restricted expression agrees by (49).
The comparison of shifts on page
thirty-three applies there too.

#pagebreak()
= Pullback

Thus $Q(b)$ at the attached point is at
least the nearby center value up to $o(1)$.
For raw components use the component
itself. The cyclic term of $h'$ changes
by $o(gamma)$ by the estimates after (48).
Consequently the attached actual point
is near, using $h'>=1-12gamma$ and the
upper bound on the cyclic term. Its own
scores now agree with the germ. The
scalar comparison on pages forty-four
and forty-five applies since *all* near
points in chart range were included.
Hence the inner lists intersect and
the attachment has distance less than
$2 R_8$. This is the strict slack for
closedness and local continuation there.

At any boundary attachment positive
boundary data would give $h'>1-6 gamma$
at the actual point and hence its own
center in the same class, contradicting
$K_1 subset O$. The surface test thus
pulls back by the rule on page thirty-one
of the #fp. Indeed the true squares and
the smoothed hatted squares differ by
less than $delta/1000$ by page eleven,
the displacement bounds and $A_0=o(b)$.
Above the small cutoff use the closest
direction, below it use the invariance.
The angular loss is less than $1/100$,
and at most three small signs require
separate recording at each endpoint.
At interior attachments the surface
coordinate is the holomorphic $t$.
Use zero outside them, continuous by
closedness and boundary vanishing, and
subharmonic there by nonnegativity.

Taking maxima for the phase choices
and, in the raw case, components, proves
(47). These choices cost at most a
polynomial factor in the list.

#pagebreak()
= Returning to the cap

Apply pages nine and ten of the #cb.
In a band an index given by downward
rounding of the maximizing precision and
a closest $h_0$ gives $Q(b)>=0$.
Indeed the grid error for the bonus is
at most $gamma Lambda/10$, and the tangent
loss $O(T ell^(-8))$ is $o(gamma Lambda)$.
Conversely a positive value of the
corresponding test on (46) requires
$
             Phi>p-21 gamma Lambda, quad
                   abs(h-h_0)<=C ell^(-5/2)
$
by (47) and the tangent identity.
Thus we can extend by zero beyond the
$h$ interval on $Phi<p+1.5gamma Lambda$.

Take maxima within a band and then paste
the bands in descending order as on page
ten there. More explicitly if the current
input test is $U_p$, use the maximum of
the already constructed higher tests for
the input and all output windows of
$U_p$. Include $U_p$ scaled by the
current lower bound on the higher bands
on its open set. In the upper overlap
it is dominated by that maximum. The
value loses at most $exp(E_0)$ per band
as a factor, and the list grows by
at most $exp(C E_0)$ per band including
all choices. This starts with the highest
band using (47) itself. Since there are
$O(ell^5)$ bands, the final log costs fit
$E=C ell^C sqrt(n X)$.

In this way we get the test requested
on page ten, taking the input window
centered at the directions of $Q_0$.
Indeed $Phi>=c_0 T$ there, and every
positive value requires $Phi>c_0 T/2$,
hence $h> -0.1$ by page thirty.

#pagebreak()
= Suppression and the count

By the submean inequality from $Q_0$ in
$U$, some packet has probability at least
$e^(-2E)$ at exit from $V_1$. In fact the
test vanishes at every internal boundary
point, so any positive exit value from
$U$ is at an exit from $V_1$ itself.
The test is continuous on the closure.
By (6) the probability contradicts
nonexceptionality in (13). This proves
(2). The polynomial column bounds from
the spatial range of (7) and the very small terms on
page six give (3). Summing and using (7)
proves (4).

For (5) use $V={g>F}$ at a regular level
between $exp(n^alpha)$ and $2exp(n^alpha)$.
On closures of components of spatial
diameter at least $e^(-n)$ we have (4),
using the theorem with $m=1$. On smaller
components use the packet argument of
page three. On the large ones apply
the #sc from page eight there with
the present $S,d,alpha$. In their
notation take
$
       M=card S+10, quad B'=n^(d/2)
$
using $B'$ in place of their $B$ on
pages eight to twelve. The one possible
omission at a real mark still uses
$G_o^2 f$ and $d_o times f$ there, with
log accuracy at least $B'/2$ by (3) of
that proof and (4) here. The model
without omission has log accuracy at
least $n^d/2$. These are the only field
accuracy inputs to the rest of that
argument.

#pagebreak()
= Precision in the small core argument

The powers in (10) of the #sc and in
its transverse pair and model estimates
are fixed independently of $delta_0$.
Take $delta_0>0$ small enough for
$
                M^C ell=o(B'), quad M^C B'=o(n^d)
$
for all those powers, and
$(1+delta_0)/2<alpha$. The sign transfer
of pages fourteen through seventeen
there uses just the four-column bounds
on the tested roots and the estimates of
the smaller model. In particular there
is no further lower bound for the
strengths on $S$. Page eighteen there
therefore gives the bound
$
           (1+F) exp(C ell^C (M+sqrt(n M)))<=exp(n^rho)
$
as asserted. One may use nonzero complex
strengths directly since the real marks
still have positive distance ratios and
the estimates in that part of the proof
allow complex coefficients. Alternatively
take the real projection of page nineteen
there. Decrease $beta$ slightly for the
real theorem to absorb the factor two,
preserving the strict inequalities in
(1) by continuity.

The estimates are uniform in the depths
outside the core, including depths above
$B$. They control their contributions at
large Green levels. They leave open the
global sign transfer when the number of
charges in $S$ is unrestricted, and in
particular the unrestricted subexponential
count.
