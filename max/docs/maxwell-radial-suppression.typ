#set document(title: "Radial continuation of the normal Coulomb equations")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.67em, spacing: 0.86em)
#show heading: set text(fill: rgb("#18494a"))
#let ns = link("maxwell-normal-suppression.typ")[normal suppression proof]
#let rd = link("maxwell-ruling-data.typ")[ruling estimates]
#let ng = link("maxwell-null-graph.typ")[null graph proof]
#let fp = link("maxwell-folded-priority.typ")[folded priority proof]
#let am = link("maxwell-active-minors.typ")[active pole proof]
#let cb = link("maxwell-convex-bands.typ")[convex band proof]
#let pj = link("maxwell-pair-jensen.typ")[pair comparison]
#let sc = link("maxwell-signed-core.typ")[small core proof]
#let card = math.op("card")
#let ii = math.upright("i")
#let wedge = $∧$
#let grad = math.nabla

= Radial continuation

A small charge can have a significant
term in the field if its distance square
is small enough. In the #ns we study
this question on a curve in the complex
domain. Solving one normal equation can
give a very small graph radius because
the very term being studied is small.

We save on this cost by extending much
farther in the direction of a null ruling.
When this extension would fail, the
analytic test itself has a large value
at a larger precision. A nearly maximizing
test therefore always has the extension.

We give the resulting improvement in
the field precision on paper. The earlier
argument and the #rd are used throughout.
Page references to the former use the
abbreviation *NS*.

#pagebreak()

= Statement

Use the data, margins and surfaces of
NS page two. In particular take complex
strengths $0<abs(q_i)<=abs(q_1)=1$ and
write $D_i=-log abs(q_i)$. The sites are
in the real unit ball, with least singular
value at least $(n+2)^(-A)$ on all sets
of four distinct columns
$
                 (1,p_i,norm(p_i)^2), quad (0,0,1)
$
including sets using the infinity column.
Use
$
  b_i=p_i-p_1, quad k_i=norm(b_i)^2, quad
                y_i=b_i/k_i quad(i!=1), \
  u=z dot z, quad G_i=1-2b_i dot z+k_i u=v_i^2!=0, \
  C_i=(z-u b_i,z times b_i), quad
  s_i=-log abs(G_i), quad lambda_i=q_i/v_i^3, \
         W_i=lambda_i C_i, quad H_E=sum_(i in E) W_i .
$
Write $H$ for the full field and $g$ for
the same sum of Green functions at the
physical marks.

*Theorem.* Fix $m>=1$, $0<beta<=1$ and
$
 0<d<beta, quad
              max(5/6,1-(beta-d)/2)<alpha<1 .                quad (1)
$
Then the conclusions of NS page three
hold. Thus on any connected subset of
$ {g>=exp(n^alpha)}$ of spatial diameter
at least $exp(-n^m)$, for sufficiently
large $n$,
$
 D_j>=n^beta ==> norm(W_j)<exp(-1.5 n^d), \
           norm(H_S)<exp(-n^d), quad S={i:D_i<n^beta} .
$
For $n^beta<=D_j<=ceil(exp(n^(0.005)))$
we have also $abs(lambda_j)<exp(-2 n^d)$.

#pagebreak()

= Consequences and parameters

Thus one can take $d$ arbitrarily close
to $beta$ from below at some $alpha<1$.
For example at $beta=1$ one can take
$d=0.80$, $alpha=0.92$. At $beta=1/4$
one can take $d=0.22$, $alpha=0.99$.
For (1) and $alpha<rho<=1$ the #sc
still gives at most $exp(n^rho)$ real
equilibria if $card S<=n^(delta_0)$ for
sufficiently small fixed $delta_0>0$.
Use exactly NS pages fifty-two and
fifty-three. The improvement concerns
the accuracy of the suppression on the
large components.

Put $ell=log(n+2)$ and
$
 xi=1+d-beta,  quad
                          zeta=max(2/3,xi).
$
Thus $0<d<=xi<1$ and
$alpha>(1+zeta)/2$. Take $epsilon>0$
sufficiently small that
$
   100 epsilon<d, quad xi+100 epsilon<1, \
  d+100 epsilon<beta, quad
                 frac(1+zeta,2)+100 epsilon<alpha.
$
Use the scales
$
 A_0=n^(8epsilon), quad A_1=n^(9epsilon), \
 tau=n^d, quad S_0=n^(d+epsilon), \
 S_1=n^(d+2epsilon), quad D_0=n^(d+4epsilon), \
 T=n^(1+26epsilon), quad R=n^(1+28epsilon), \
 X_0=n^(xi+30epsilon), quad X=n^(3epsilon)X_0+n^(2/3)ell, \
                    lambda=frac(1+zeta,2)+40epsilon .
$
As in NS we will use changing constants
$C$ depending only on the fixed parameters.

#pagebreak()

= The same cap

We detail the modifications to NS. Take
$
 B=ceil(exp(n^(0.005))), quad
          I={i!=j:D_i<=R}, quad I_0={i!=j:D_i<=D_0}.
$
Use NS pages six through ten. Indeed
$R=o(n^2)$, $epsilon+lambda<alpha$,
$ell^C sqrt(n X)=o(n^(lambda-epsilon))$.
In particular NS (8) handles the vertex
with the same threshold. A violation of
the bound on $lambda_j$ gives the cap
NS (9) with
$
               m_*=2D_j/3+O(tau), quad
                       m_*-tau<=s_j<=m_* .
$
By the #pj the bounds NS (10) and (12)
are unchanged. Use NS (11) with $o(tau)$
in place of $o(A_0)$ for the short list since
$
  R n^(d-beta)=n^(xi+28epsilon), quad
                   (1+D_0) n^(d-beta)=o(tau).
$
Use the launch $Q_0$, free coordinate
$y=(Z_1-ii Z_2)/2$ for $Z=z-y_j$,
open region $U$ and harmonic function $h$
of NS (13) through (15). On its closure
$
 abs(y)>=e^(-A_0), quad
       e^(-C tau)<=abs(lambda_j)<=n^C, \
 s_i<=X_0/2 quad(i in I), quad
 s_i<=o(tau) quad(i in I_0), \
                    norm(H_I+W_j)<=e^(-0.9R) .                quad (2)
$
The lower bound on $y$ is inverse polynomial
at launch. Its stronger possible loss at
other points is now of log size $A_0$,
which is much smaller than the loss $tau$
in the coefficient. The barrier $h$ still
has $h(Q_0)>=-o(1)$ and $h<=-1/4$ on the
internal walls.


#pagebreak()

= Coordinates and the row

Take the untilted angular coordinate
$r=Z_3/(2y)$. Use $t=r-l y$ in the
test of tilt $l$, with $abs(l)<=e^(-S_1)$.
Write
$
  nu(r)=(1-r^2,ii(1+r^2),2r), quad e_*=(1,-ii,0), \
  hat(z)=y_j+y nu(r), quad w=e^(D_j/3) v_j, \
  z=hat(z)+frac(e^(-2D_j/3)w^2,4k_j y) e_*, quad
                    lambda_j=omega w^(-3), quad omega=q_j/abs(q_j).
$
Thus $abs(log abs(w))<=C tau$ and
$norm((y,r))<=e^(2 A_0)$. Use hats for
evaluation on $hat(z)$ as in NS. The
absolute comparison NS (17) holds, as
does the relative comparison there up
to depth $n^(d+20epsilon)$. The correction
to $hat(z)$ costs at most $e^(-D_j/2)$
including fixed derivatives in $y,r$ and
the variable $lambda_j$, on any local
branch with $abs(log abs(lambda_j))<=C tau$.
Indeed derivatives in this last variable
only cost fixed powers of its reciprocal
besides the given correction.

Use NS (18), (19) with the present $A_0$,
including the lower bound on
$abs(partial_y hat(G)_i)$ at small squares,
with $t$ fixed for any such tilt. Write
$
 B_j=(P_j nu,nu times b_j), quad
 hat(C)_j=y B_j, quad L B_j=1 ,
$
using $P_j$ for reflection across $b_j^perp$
and $L$ for the row of NS.

#pagebreak()
= Two computations on the cone

Take a legal coarse recipe $D,N$ as
on page eight, including its choice of
rows. In particular $D$ is a set of at
most two exterior labels, without the
anchor, whose coefficients are free.
With hatted roots of the ordinary labels
matched by NS (17), solve
$
 F_D^0=hat(H)_(I without D)+a_D^0 hat(C)_j
                  +sum_(i in D) rho_i^0 hat(C)_i, quad N F_D^0=0.
$
The free variables are $a_D^0,(rho_i^0)_(i in D)$.
This is a linear solve, holomorphic in
$y,r$ on a bidisk of radius $e^(-C K)$
about each legal center. Use also
$
       cal(L)_(i,x) rho=hat(G)_i partial_x rho+
                          frac(3,2) rho partial_x hat(G)_i,
                         quad x=y,r .
$
Here $y$ differentiation holds $r$ fixed.
Write $E_D^0$ for
$
  (F_D^0,partial_r F_D^0,
               (cal(L)_(i,x) rho_i^0)_(i in D,x=y,r)).        quad (3)
$

A separate computation, for later use,
is the short-list coefficient
$
                     c=-L hat(H)_(I_0)/y .
$
At every actual center
$
                     abs(c/lambda_j-1)<=e^(-D_0/2) .         quad (4)
$
Indeed use (19) of NS and (2) here.
By NS (10) terms with $D_i>D_0$ in $I$
cost at most $e^(-0.99D_i)$ at the center.
For the short list use $s_i<=o(tau)$
and $D_j gt.double D_0$ when replacing
the positions by hats. We do not require
$c$ on the first bidisk above.

#pagebreak()
= A radial variation estimate

Use $P_*=n^(d+epsilon/4)$. At a legal
center, each fixed derivative of the
functions in (3) costs at most $e^(C A_1)$
on a bidisk of radius $e^(-C K)$.
Indeed the matrix has inverse bound
$e^(C A_1)$ and we can absorb fixed
powers of ordinary inverse squares by
NS (12). The central values satisfy
$
     abs(a_D^0-lambda_j)+norm(F_D^0)
          +sum_(i in D) abs(rho_i^0-lambda_i)<=e^(-D_j/3)
                                                +e^(-0.8R).
$
Use (2) and page five for the ordinary
terms and columns, then the linear inverse.
In particular $abs(a_D^0)>=e^(-C tau)$
at the center.

Suppose $f$ dominates $K$. At fixed $r$
assume on a radial disk of radius $r_0=e^(-f)$
at the center
$
                          sup norm(E_D^0)<=e^(-P_*) .
$
Then on the concentric half disk
$
 sup abs(y partial_y a_D^0+3a_D^0/2)
                                    <=e^(C f-P_*) .           quad (5)
$
We prove this extension of the #rd
on pages forty-four and forty-five.

For $f<=P_* / C'$ with large fixed $C'$
this implies relative variation of
$a_D^0$ by less than $1/1000$ on the
half disk. Integrate the derivative of
$y^(3/2)a_D^0$ and use $abs(y)>=e^(-2 A_0)$.
For larger $f$ this variation bound follows
by the derivative estimate above alone.
We use $gt.double$ for domination by a
ratio tending to infinity.

#pagebreak()
= Scales for the equations

Use NS page fourteen with
$
 K in {n^(12epsilon), n^(17epsilon),n^(22epsilon)}
$
chosen so that no exterior hatted
depth on $I$ at $Q_0$ is in
$[K n^(-epsilon),K n^(3epsilon)]$.
Put
$
    b_0=K n^epsilon, quad f_0=K n^(2epsilon), \
    Lambda=T/(100 ell), quad gamma=10^(-10)ell^(-4), \
         b_("top")=n^(2epsilon) X_0 .
$
As in NS use $b_0<=f<=b_("top")$ for the
coarse tests, $n^epsilon X_0<=f<=4T$
for the raw tests. At each operative
coarse precision $b$ set
$
                       K_b=b n^(-epsilon/4), quad K_*=10K_b.
$
In particular
$
 n f_0+n K+b_("top")=o(gamma Lambda), \
 frac(Lambda,b_("top"))=frac(n^(beta-d-6epsilon),100ell)
                                            gt.double A_1, \
             frac(Lambda K_b,b) gt.double D_0+K_b,
                     quad K_b gt.double K .                 quad (6)
$
Here $xi<1-100 epsilon$ and $d<1-100epsilon$.

The recipe $D,N$ and its legality are
exactly as on NS pages fourteen and
fifteen with the present $K,A_1$.
The choice of rows and hatted depths
at a center are independent of the tilt.
A deleted label may now belong to $I_0$.
In particular we cannot regard all such
terms as negligible, which accounts
for the two Euler expressions in (3).

#pagebreak()
= When an equation can be followed

Use the following test at a coarse
precision $f$. We also allow $f$ between
$K_b/2$ and $2b_("top")$ for a given $b$.
Call the test good if, for every legal
recipe at the center, at fixed $r=r_c$,
$
       sup_(abs(y-y_c)<=100e^(-f)) norm(E_D^0)
                                            <=e^(-P_*) ,     quad (7)
$
where $(y_c,r_c)$ denotes the actual base
point. Subscripts for a center are
unrelated to the function $c$ of (4).
Also, for $f>=S_0$ always call the test
good, independently of (7). Call all
other tests bad.

For a good test take the bidisk
$
         abs(y-y_c)<=30e^(-f), quad
                        abs(r-r_c)<=4 e^(-S_1).
$
By page seven, for any legal recipe,
$a_D^0$ varies relatively by at most
$1/100$ there. When using (7) apply (5)
with depth $f-log 100$, also using the
derivative bound for the change in $r$.
In the alternate case $f>=S_0$ the
derivative bound alone suffices since
$S_0 gt.double tau$. The same derivative
bounds apply for the other unknowns, in
absolute value. Every undeleted square
stays ordinary on this bidisk by the
legality condition.

Only the first coefficient needs a
relative estimate. The other free
coefficients may be much bigger than
their central values. We will use their
Euler equations to test them at the
required precision.

#pagebreak()
= Solving in the coefficient

On a good disk use (23) of NS with
variable $a'$ in place of $w'$, related
by $omega(w')^(-3)=a'$. Thus at $z'=z(Y,w')$,
$Y=(y,t)$, the equations are
$
 cal(B)_D=H_(I without D) (z')+a' C_j (z')
                               +sum_(i in D) mu_i C_i (z'), \
                N cal(B)_D=0 .
$
Use the branch of $w'$ close in relative
value to the actual value, starting at
$a'=lambda_j$. Solve for
$U_D=(a_D,(rho_i^D)_(i in D))$.

Take $abs(a'-lambda_j)<=abs(lambda_j)/5$
and disks about the hatted linear
solutions of radius $e^(-2 A_1)$ in the
other coefficients. The linear solution
of page six lies well inside by pages
seven and nine. On these disks the
difference between the true and hatted
equations costs at most $e^(-D_j/3)$,
including fixed derivatives. Indeed use
the correction from page five, the
hatted bound $K$ on ordinary depths and
$D_j gt.double K+tau$. The determinant
margin for the linear inverse therefore
controls this perturbation.

Equivalently use the same construction
at any point of the hatted chart where
$a_D^0$ is of modulus at least $e^(-C tau)$
and stays within a tenth of a fixed
nonzero value, selecting any of the three
cube choices. Here the ordinary root signs
used in the true equation are matched
to the hatted ones. This observation
will also be used on disks selected by
the angular data.

#pagebreak()

= Uniform bounds

Multiplying by the linear inverse now
gives a contraction with derivative
smaller than $1/4$ for the fixed point
iteration and ample slack at the edges
of all disks. Thus the holomorphic solution
exists throughout the bidisk, is unique
there in the indicated coefficient disks,
and satisfies
$
               abs(a_D-a_D^0)+sum_(i in D) abs(rho_i^D-rho_i^0)
                                            <=e^(-D_j/4) .
$
The bound $e^(-0.8R)$ on the
difference from the actual coefficients
holds at the center as in NS (24).
The estimate NS (25) holds in these
variables, with cost $e^(C A_1)$.

Write $z_D$ for the resulting spatial
position, $g_i^D=G_i (z_D)$ and $F_D$ for
the residual as in NS. Fixed derivatives
of $U_D,z_D,g_i^D,F_D$ cost $e^(C A_1)$
by implicit differentiation, since all
ordinary derivatives in (23) there have
that type of bound. In particular
$g_i^D-hat(G)_i$ has bound $e^(-D_j/3)$
through two derivatives. These estimates
hold also for the differences from the
corresponding hatted expressions with
cost $e^(-D_j/4)$ by differentiating
the equations. They exclude derivatives of the cube
root itself. The same conclusions with
a bound $e^(C tau)$ on the reciprocal of
$abs(a_D)$ suffice when using that root
in positions.

Agreement for disks about the same
center follows by uniqueness. On short
overlaps, match the ordinary undeleted
roots and the cube root of $omega/a_D^0$.
With $a_D^0$ varying relatively
by less than $1/100$ on the disks,
the two solutions are well inside the
same uniqueness regions. This proves
agreement there as well.

#pagebreak()

= Raw regime and comparisons

In the raw regime take only $D=emptyset$
and the single row $L$, now using all
true ordinary roots on the full list $I$.
Use NS pages sixteen through twenty on
bidisks of radius $e^(-C X_0)$. The
variable $a'$ gives the same comparison
costs $e^(C A_1)$, even though the disk
needed for its uniqueness may be
as small as $e^(-C X_0)$. Indeed (2)
absorbs the inverse row through $y$ and
NS (12) absorbs all powers of inverse
squares from fixed orders of differentiation.
The cube derivative in each spatial
position again comes with $e^(-D_j/2)$
as an upper bound. Here $tau=o(X_0)$.
The raw and coarse solutions for the
same empty recipe agree where both are
used by uniqueness at the center and
continuation on the smaller disks.

Use NS (26) at every center. Take
the same probes as on NS page eighteen
in each tilt separately, with
$
                  U_i^D=g_i^D partial_y rho_i^D+
                      frac(3,2)(partial_y g_i^D)rho_i^D
$
at fixed $t$. The coarse comparison
estimates NS (27) through (32) hold on
the good disks for a given tilt, also
with raw input at
$f>=n^epsilon X_0/2$. Indeed the two
insertions into the implicit systems
stay in the uniqueness regions on the
coarse disks. The normal coefficients
stay close to $lambda_j$ relatively.
A reinserted ordinary term differs from
its central value by at most $e^(-f+C A_1)$
plus $e^(-0.7R)$ by the derivative and
initial estimates.
For a raw disk take the same range
slack as in NS. All subsequent derivative
and integral comparisons in NS use the
new coefficient bounds unchanged.

#pagebreak()

= Choosing the lines

For a positive integer $N=ceil(n^5)$ use
$l=0$ and the $N$ multiples of $e^(-S_1)$
by $N$th roots of unity. This menu is
fixed for the component. Use $M_D (f,l)$
for NS page eighteen with the tilt shown.
Thus on the $y$ disk of radius $e^(-f)$
at fixed $t$, centered at the actual point,
$
 M_D (f,l)=max lr(( norm(F_D)_f,
                      max_(i in D) e^(-f) norm(U_i^D)_f )) .
$
An angle shift in this formula uses
$r-r_c=l(y-y_c)$. The weights $W_D$
of that page are unchanged, as are
the legality conditions NS (22) at
the center. For a good coarse test put
$
          P(f)=max_(D,l) (log M_D (f,l)+W_D) ,
$
and at a bad one put $P(f)=K$. This
exceeds every good value by page eleven.
Use the same raw score $P^0$ as NS
maximized over these tilts, without any
test (7). Neither the bad values nor the
changes between good and bad will be used
as analytic germs. We must justify that
they cannot compete.

Use NS (33) with both scores on their
intervals, taking a supremum at first.
Write $Z$ for this priority, with floor
$c_0 T/10$ and $c_0=epsilon/1000$ as
there. The bounds at both ends and the
upper bound $0.04T$ of NS page twenty-one
are unchanged. Indeed every test costs
at most $K$ from above in log, and
for $f>=2T$ the raw upper bound follows
from (2) and page twelve. Near the two
overlap ends all coarse tests are good
since $S_0=o(X_0)$. Thus NS (34) holds
at all three precisions, by the same
comparisons NS (27), (32).

#pagebreak()
= From a small probe to hatted data

Fix a good precision $K_b/2<=f<=2S_0$.
Suppose for one legal recipe
$
           M_D (f,l)<=e^(-P) quad "for every menu tilt",
                    quad P gt.double S_1 .                  quad (8)
$
Then at fixed $r=r_c$,
$
 sup_(abs(y-y_c)<=e^(-f)/1000) norm(E_D^0)
                                   <=e^(-S_1/2) .             quad (9)
$
Here the same ratio hypothesis will grow
by a fixed power throughout.

Indeed use the hatted linear solve and
the differentiated comparison on page
eleven. Then on each line
$
  norm(F_D^0), quad
       abs(cal(L)_(i,y) rho_i^0+l cal(L)_(i,r)rho_i^0)
                                               <=e^(-10S_1)
$
for large $n$, since $D_j gt.double S_1$.
For $F_D^0$ use the lines with $l=0$ and
$l=e^(-S_1)$ on the circle of radius
$e^(-f)/200$. Divide the difference by
$e^(-S_1)(y-y_c)$ and bound the second
derivative by $e^(C A_1)$. This gives
the angular derivative in (9) by the
maximum principle.

Fix a deletion and write $g=hat(G)_i$,
$r'=e^(-f)$. Its radial derivative at the
center for $l=0$ has modulus $m'>=n^(-C)$
by NS (18). The derivatives on the tilted
disks change by $o(1)$ relative to this
central derivative. If $abs(g(y_c,r_c))<=
m' r'/10$, there is a simple zero within
$r'/8$ on each line. Use NS (43) as on
page twenty-seven there.

#pagebreak()
= Euler recovery on two lines

In the small case just considered the
factor after removing the linear zero
has both upper and inverse bounds
$e^(C A_1)$. Thus
$
            abs(rho_i^0)<=e^(-9 S_1)
$
within displacement $r'/100$ on each
line. Apply the same finite difference
as on page fourteen to $rho_i^0$. This
bounds $cal(L)_(i,r)rho_i^0$ by $e^(-S_1/2)$
on the required disk. Use $l=0$ for
the radial Euler expression directly.

In the other case $abs(g(y_c,r_c))>m'r'/10$.
Throughout
$
       abs(y-y_c)<=r'/100, quad abs(r-r_c)<=e^(-S_1)
$
the hatted square is comparable to its
central value, with a single branch
of its logarithm. Write
$
                      B_i=g^(3/2) rho_i^0 .
$
The line derivatives of $B_i$ are bounded
by $e^(-9 S_1)$ since they are the tilted
Euler expressions times $g^(1/2)$. Hence
on the two tilted disks $B_i$ differs
from the *same* central value by at most
$e^(-9 S_1)$. Use the finite difference
on $B_i$ with the second derivative bound
$e^(C(f+A_1))$ from these formulas.
We obtain
$
        abs(partial_r B_i)<=e^(-S_1+C(f+A_1))
$
on the disk of radius $r'/1000$ at
$r=r_c$. Division by $g^(1/2)$ gives
the required angular Euler estimate
since $S_1 gt.double f+A_1$. This proves (9)
without a separate bound for the strength
of a deleted charge.

#pagebreak()
= Extending a small test

Fix the coarse precision $b$. Suppose
$
                P(1.01 b)<=-0.008 Lambda .                   quad (10)
$
For each legal recipe we claim that
$
             log M_D (K_b,l)<=-c' Lambda K_b/b
$
on every line for fixed $c'>0$, and
the test at $K_b$ is good. If $K_b<=S_0$,
then (7) even holds at $K_b$ with
$e^(-4P_*)$ in place of $e^(-P_*)$.

Start at $f=1.01 b$. This scale must be
good. For each recipe on every line,
$
            log M_D (f,l)<=-0.007 Lambda
$
by $n K=o(gamma Lambda)$. If $f>2 S_0$,
first go to $f'=max(2S_0,K_b)$. Indeed
disks at $f'/2>=S_0$ are always available,
and give the upper bound $C A_1$ for
log suprema. By three circles, including
the linear weight $-f$ in $M_D$, at $f'$
we get
$
           log M_D (f',l)<=-c' Lambda f'/b
$
by (6). If $K_b>=2 S_0$ we are done.
If originally $f<=2S_0$ start directly
with this type of estimate.

Step down from any such good precision
$f in [K_b,2S_0]$. By (6) the bound on
$M_D$ for all recipes implies (8).
Therefore (9) holds for every legal
recipe. Apply three circles to the vectors
$E_D^0$ on the untilted line, using
the upper bound $C A_1$ in log on a
disk of radius $e^(-C K)$.

#pagebreak()
= Reaching a common radius

More explicitly, put
$
                  f'=max(K_b, f n^(-epsilon/8)).
$
For each recipe (9) gives, on the disk
of radius $100e^(-f'/2)$,
$
    log sup norm(E_D^0)<=C A_1-c'' S_1 f'/f<=-4P_*
$
with $c''>0$ absolute. Use $K_b gt.double K$
in the interpolation. Thus $f'/2$ is
good. The estimates from pages nine to
eleven hold there, so by three circles
$
       log M_D (f',l)<=C A_1-c' Lambda f'/(2 b)
                              <=-(c'/3) Lambda f'/b .
$
There are at most $C/epsilon$ steps.
The constant decreases by a fixed factor
at each step, harmless by (6). This
proves the claim, stopping at $K_b$.
In particular all tests from $b/2$
through the upper end of the coarse range
are good, on disks of one continuation.

We will use the same conclusions along
limits of actual centers subject to the
upper bound (10), for every *fixed*
recipe legal along the sequence.
Indeed all linear systems and tests
in question are continuous under these
limits. The true solution then persists
by contraction on the same disks for
this recipe. A new recipe could become
legal only at the limiting point. No
persistence of estimates for it is being
inferred here.

In all these estimates a line is chosen
from a common menu but the hypothesis
(10) involves every line. This distinction
is important when using the simultaneous
finite differences on page fourteen.

#pagebreak()

= Guard and priority

Use NS pages twenty-two through
twenty-five. If (35) there and its lower
bound hold for the new coarse maximum,
then (10) holds. Indeed the upper bound
on $P(b)$ is $K$ even at a bad
precision. Subtract at $1.01 b$ to get
$
        P(1.01 b)<=K+(42 gamma-log(1.01))Lambda .
$
Thus by pages sixteen and seventeen
every test involved here, including
at $b/2$, is on the common chart.
The conclusions (36) through (39) there
hold without change for any recipe
*and line* within one log unit. In
changing the recipe use the same line
at every comparison. In particular
the lower bound on $H_0$ in NS (37)
still follows by three circles between
$b/2,b,1.01 b$ for the winning line.

For attainment and continuity of $Z$
take a maximizing sequence of scales at
any point reaching the floor. The same
argument applies to a sequence of points
with inner supremum approaching or
exceeding the floor. Indeed for any test
within one of that inner supremum and
above the floor minus one use (34) of
NS with $H_0=-P(b)$, $psi=0$ in the coarse
case. The additive one fits the slack
in NS (35), and both neighbors are in
range as in NS. Thus any contributing
coarse sequence lies on the common charts
just proved, including at its limits.
Pass to subsequences with fixed recipe
and line and use compactness of scales.
A newly bad test at the limit could only
raise the score to $K$, giving upper
semicontinuity in that case too. The
guard gives strict legality at attainment,
hence lower semicontinuity since a bad
value nearby can only improve that test.
Raw sequences use the argument of NS.

#pagebreak()

= Clearance and the overlap

For NS (40) we can work in one line
on the set where its own maximum
$Q(b)$ is at least $-40 gamma Lambda$,
using the global upper bounds over the
menu. This is exactly the same proof
since (10) follows from this hypothesis.
For clearance, NS (41) through (43)
then apply on the common disks, again
on that line. All costs of the weighted
Euler probes fit (6). A deleted pole on a test disk has
a simple radial zero, with (18) of
NS available in all our tilts.

Here and below, every reference to
NS (34) includes the following check at
the two ends of the overlap. There the
larger and smaller neighbors all have
$f>=n^epsilon X_0/2>S_0$. For a coarse
estimate too far to the right, use NS (27)
with raw input at $f-Delta$ on the
*same line*. For raw estimates too far
to the left, use NS (32) with coarse
input and NS (26) for the central error,
also on that line. This costs
$O(A_1+X_0+n K)=o(gamma Lambda)$ in log.
The error with log bound $-0.5R$
there fits even if all coarse suprema
vanish.

At this point the priority has all
the required comparisons. We next
establish the lower bound at launch.
This needs a change since the angular
width is much smaller than the radial
width. Applying the graph estimate of
NS page twenty-nine on a round ball
inside this region would cost too much.


#pagebreak()

= Launch on a thin set of lines

We claim NS (44),
$
                      Z(Q_0)>=epsilon T/200 .                 quad (11)
$
Use precision $f_0$ as in NS page
twenty-eight. A bad test has score $K$
and already gives (11). For a good one
delete all $i in I$ with hatted depth
at least $K$. Take good rows. It suffices
to show for this recipe
$
                 max_l log M_D (f_0,l)>=-C n f_0 ,            quad (12)
$
since $n f_0+n K=o(T)$ and the bonus is
$epsilon T log n/(100ell)$.

Suppose all the suprema in (12) are
smaller than $e^(-C' n f_0)$ with $C'$
sufficiently large. Put $r_*=e^(-f_0)$.
As on NS page twenty-eight use the
gap in the hatted depths at launch.
All deleted indices have central
$abs(g_i^D)<=2 exp(-K n^(3epsilon))$
by page eleven and $K n^(3epsilon)=o(D_j)$.
On each line use NS (43) to obtain
$
        abs(rho_i^D)<=exp(-C' n f_0+f_0+C A_1)
$
within radial displacement $r_* /10$.
It follows that on these disks the
field for the list
$
                      E={j} union (I without D)
$
on $z_D$ has norm at most
$exp(-C' n f_0/2)$. As in NS the chosen
roots are regular, with $v_j=e^(-D_j/3) w_D$
given by the cube and $w_D$ the value
corresponding to $a_D$. The solutions
are those of one holomorphic graph in
$y,r$ by page eleven.

#pagebreak()

= An angular rectangle

This field $H_E$ on the graph is bounded
by $e^(C A_1)$ on the bidisk of page nine.
At a fixed radial displacement $v$ of
modulus at most $r_* /10$, regard its
value at $r_c+v e^(-S_1) z'$ as a
function of $abs(z')<=2$. On the $N$th
roots of unity it has norm at most
$exp(-C' n f_0/2)$. Its Taylor polynomial
of degree $N-1$ differs from it on
the unit disk by $e^(C A_1) O(2^(-N))$.
Use the discrete Fourier coefficients
as on page eleven of the #ng. Each
coefficient of that polynomial has the
same upper bound as on the roots of
unity with this additive error. Thus
the supremum on the unit disk costs
at most
$
                         delta=exp(-C' n f_0/3)
$
for all sufficiently large $n$, since
$N>=n^5$. In particular we have this
bound on a rectangle
$
 abs(y-y')<=r_* /100, quad
          abs(r-r_c)<=r_* e^(-S_1)/100, quad y'=y_c+r_* /20 .
$
There is uniform control, on this
rectangle, of the following kinds.
Here and below $s=2D_j/3$ and $Z=z-y_j$.
$
 abs(G_j)=exp(-s+O(tau)), quad abs(lambda_j)>=e^(-C tau), \
           norm(z_D-hat(z))<=e^(-s+C tau), \
    abs(G_i)>=e^(-2K) quad(i in E without {j}) .             quad (13)
$
The bounds use $a_D$ for the graph value
of $lambda_j$. For the spatial correction
the same bound holds with fixed derivatives,
by differentiating $w_D^2=(omega/a_D)^(2/3)$.

#pagebreak()

= Geometry of the thin graph

We adapt pages five through ten of
the #ng, keeping two costs separate.
Errors multiplied by $e^(C S_1)$ are
affordable a fixed number of times,
while the line radius and interpolation
nodes must cost at most $e^(C f_0)$.
Indeed $S_1=o(n f_0)$ by (6) and $d<1$,
and $S_1=o(s)$.

On a smaller rectangle we may take
$
                         abs(u)>=e^(-C f_0) .
$
Use the affine hatted square as on page
forty-four and (13), choosing a smaller radial
disk of radius at least $e^(-C f_0)$.
It suffices to shrink the angular width
by a fixed factor since its log cost is
already much larger. The same estimates
persist after further fixed fractions.
Choose $h$ with $abs(Z_h)>=n^(-C)$ on
this rectangle, possible by (13) of NS
and the derivative bounds. In this local
calculation $h$ is a coordinate index.

The graph is locally $z_h=X'(z_("rest"))$.
Indeed the two tangent vectors differ by
at most $e^(-s+C tau)$ from those on the
cone, where $Z$ is normal. Their cross
product on the cone has norm bounded
below by $n^(-C)$, using the linear
coordinates $y,Z_3=2 y r$ and the launch
bound on $y$. That product is proportional
to $Z$, so its $h$ entry is bounded below
in modulus too. Thus the tangent basis
and the inverse of its projection to the
two remaining coordinates cost at most
$e^(C f_0)$. Derivatives in these local
coordinates may be taken in the rectangle
using that inverse. A local basis is
enough throughout the argument.

#pagebreak()

= A nearly null normal

In the order $h,"rest"$ put
$
             N'=(1,-grad X'), quad B'=N' dot N' .
$
We have $norm(N'-Z/Z_h)<=e^(-s+C tau)$
by the preceding tangent comparison.
Choose a branch of $sqrt(u)$ on the
rectangle. For some constant $a_*$
of modulus at most $e^(C f_0)$,
$
 U'=sum_(i in E) q_i/v_i-a_* /sqrt(u), quad
                     norm(grad U')<=delta e^(C f_0)
$
on the graph. Indeed the gradient of
$sqrt(u) sum_(i in E) q_i/v_i$ is bounded
by $delta e^(C f_0)$ by page six of the
#ng. Integrate along paths on the graph
and take the central value. Its size
uses $q_j/v_j=a_D G_j$. All gradients of
potentials here are ambient.

The ambient Hessian $M$ of $U'$ satisfies
$
 M=3k_j^2 q_j Z Z^t/v_j^5+O(e^(C f_0)), \
             abs(M_(h h))>=e^(s-C S_1), quad tr M=0
$
by (13) and harmonicity as in that proof.
Use Cauchy in the rectangle and the
tangent inverse to differentiate the
restricted gradient. This costs at most
$e^(C S_1)$, including the angular
derivative. Thus
$
 M=M_(h h) N' (N')^t+O(delta e^(C S_1)).
$
Use symmetry after applying the tangent
bound to each column. Taking the trace
and then applying Cauchy once more on
a smaller rectangle gives
$
              abs(B')+norm(grad B')<=delta e^(-s+C S_1),   quad (14)
$
with gradient in the two free coordinates.

#pagebreak()

= Time in the angular rectangle

Run the flow of page eight of the #ng,
using minus the local gradient as
velocity in the two free coordinates.
The tangent vector in space is
$
             T'=(1-B',-grad X')=N'-B' e_h ,
$
since $dif X'(-grad X')=-grad X' dot grad X'$.
In particular it equals $Z/Z_h$ up to
$e^(-s+C S_1)$ by (14). In $y,r$ coordinates
its components have sizes bounded by
$e^(C f_0)$ and $e^(-s+C S_1)$, respectively.
For the second bound use $r=Z_3/(2y)$,
homogeneous of degree zero in $Z$, so
the principal part gives zero.

Hence the time disk has radius at least
$e^(-C f_0)$, starting at the center of
a further inner rectangle. To see this,
rescale its radial and angular radii to one.
The two component bounds after rescaling
are both at most $e^(C f_0)$ since $S_1=o(s)$.
Cauchy on a smaller unit box and contraction
in the integral equation give the stated
radius. This estimate is the reason for
using the nearly radial vector.

Its acceleration in the two free
coordinates is $grad B'/2$ and the first
component of velocity differs from one
by $-B'$. By (14), with initial position
$z^1$, the flow therefore differs from
its line of direction $N'(z^1)$ by at most
$delta e^(-s+C S_1)$ throughout the disk.


#pagebreak()

= Testing the straight line

Make the initial normal exactly null by
a change in a nonfirst entry of at most
$delta e^(-s+C S_1)$ using (14). Rescale
this direction by $Z_h (z^1)$ and call
it $d'$. As on pages eight and nine there,
on the line $z^1+v d'$ of radius
$e^(-C f_0)$ in $v$ we have
$
    norm(grad U')<=delta e^(C S_1), quad
      norm(d'-Z(z^1))<=e^(-s+C S_1) .
$
Indeed the matching segments to the flow
have lengths at most $delta e^(-s+C S_1)$.
Every square changes by less than a tenth
relatively by (13). The Hessian on these
segments costs at most $e^(s+C S_1)$.
Use the continuous choices along them.

For the labels in $E$ other than one
and for the virtual label $y_*=0$ set
$
        T_i=z^1-y_i, quad
        alpha_i=2 T_i dot d'/(T_i dot T_i).
$
As on page nine there,
$
 abs(alpha_j-1)<=e^(-s+C S_1), \
 max_i abs(alpha_i)<=e^(C f_0), quad
       abs(alpha_i-alpha_j)>=e^(-C f_0) quad(i!=j).
$
Use $alpha_i-1=-(T_i-d')^2/T_i^2$
with bilinear squares. At $j$ its numerator
costs at most $e^(-2s+C S_1)$ and elsewhere
is close to the squared site separation.
The denominator uses (13) or the bound
on $u$. Thus the large depth $s$ does
not multiply the degree cost.

#pagebreak()

= The resulting lower bound

Apply the exact Hermite calculation (12)
on page ten of the #ng. A polynomial of
degree at most $2n-1$, equal to one at
$alpha_j$, zero at every other node and
with zero derivative at every node, costs
at most $e^(C n f_0)$ in coefficient norm.
Only the gaps from $alpha_j$ are required.
Cauchy for the gradient on the line
therefore gives
$
 e^(-C S_1)<=norm(k_j a_D (z^1) Z(z^1))
                 <=delta exp(C S_1+C n f_0) .
$
All constants in this estimate were fixed
independently of $C'$ in the supposed
failure of (12). This contradicts the
choice of $delta$ with $C'$ sufficiently
large. Thus (12) and hence (11) hold.

This completes the changes to NS through
the launch. We emphasize two features of
this step. The true square at $j$ is used
in the graph and the gradient calculation.
Moreover the factor $e^(C S_1)$ in the
precision loss enters only a bounded
number of times even when the angular
radius costs this much. The errors in
the line direction are small enough
for the gap estimate of page twenty-five
at every other label.

We now verify the transfer on the smaller
bands, including the cost of angular
continuation away from the narrow disks
used at launch.


#pagebreak()

= Bands and retained data

Use NS pages thirty and thirty-one,
including all menu tilts as separate
indices at a grid precision. For each
line use the maximum over recipes of
that line for the lower bound on $Q(b)$,
or its single raw component as in NS.
For the upper bounds always use the whole
menu. On the part (46) of NS the variable
$h$ is the same for every tilt. The
rounding of a winning coarse scale is on
a good disk by pages seventeen and eighteen.
The radial charts agree at the rounded
point, so the monotonicity required in
rounding still holds.

For the coarse case suppose there is
a near point. Then $H_0>=0.3 Lambda$
by NS (37). On *all* of NS (46) we have
$
        P(1.01 b)<=-0.29 Lambda
$
by (35) there and the bound on $psi$.
Thus (10) applies on the entire set,
with estimates at limits for the same
recipes by page seventeen.
In particular all these actual centers
have the common radial extension, even
before a near condition on the current
line. As in NS use
$
        cal(P)={i in I:D_i<H_0-sigma Lambda},
                   quad sigma=10^(-4)
$
and in the raw case $cal(P)=I$.
In both cases $I_0 subset.eq cal(P)$.

Form the projected single row solution
$w^p,(v_i^p)_(i in cal(P))$ at *every*
point of NS (46) as on its page thirty-two.
This uses the true squares, even if much
smaller than $G_j$. In the variable
$a^p=omega(w^p)^(-3)$ the same contraction
gives the stated relative accuracies there,
including $e^(-0.2 Lambda)$, since
$tau=o(X_0)$ and $X_0=o(Lambda)$.

#pagebreak()

= The continued sheets

The raw case in NS remains unchanged
with chart factor $J=e^(C X_0)$.
In what follows take a coarse near
projection and $eta=10^(-5), kappa=10^(-7)$
as in NS. We have $s_i<(1-eta)b$ on the
retained list by page nineteen. We use
the sheets of NS pages thirty-three
through thirty-five at base scales
$
         abs(Delta y)<=e^(-(1-3 eta/4)b), quad
                       abs(Delta t)<=100e^(-V)
$
where $V=n^C$ is sufficiently large after
the other powers. We only need this thin
version in $t$, since all comparisons
between witnesses will have equal $t$ or
changes smaller than $100e^(-V)$.

For details use the consequence of (10)
proved on pages forty-six and forty-seven.
On $I_0$ the depths are at most $2K_b$,
and $c$ from page six varies by less than
$1/100$ relatively on the indicated bidisk.
Use the cube determination from the center. At coefficient $a'=c$
the formula for $z'$ gives a position
changing in $y$ by at most $e^(C A_0)$
times displacement, and similarly in $t$.
Indeed even a cost $e^(C tau)$ for fixed
powers of the reciprocal coefficient
is absorbed by the correction in the
spatial formula. The continuation argument depends on
whether the scale $b$ itself can absorb
the loss in the coefficient. This matters
because changing from $a^p$ to $c$ could
move some exceedingly small squares by
more than their own size.


#pagebreak()

= Two sizes of ordinary disks

If $b<=2 S_0$, use the disk with
$abs(a'-c)<=abs(c)/5$ at each base value.
All spatial corrections there cost less
than $e^(-D_j/2)$ in modulus. This is
negligible even relative to every retained
square by clearance. Those squares have
relative changes $o(1)$, by the base
radius from page twenty-eight as well.
The ordinary terms outside $I_0$ therefore
have size at most $e^(-0.95D_0)$ through
fixed derivatives. Use the calculation of
page ten, now with just row $L$ and no
free columns, on this smaller list.
In this row the solution at the hatted
position for $I_0$ is $c$ exactly.
It follows that
$
                         abs(a^p-c)<=e^(-0.8 D_0)
$
there. Uniqueness in the indicated disk
applies by contraction.

When $b>2 S_0$ use only the disk of
radius $e^(-(1-7eta/8)b)$ in $a'$ about
its initial projected value. Its radius
is much smaller than that value.
The proof of NS page thirty-three applies
directly with the coefficient variable.
Indeed on this disk the spatial corrections
need only have *derivative* at most
$e^(-D_j/2)$ in this variable. Thus all
squares stay ordinary, relative to the
initial projected positions. The derivative
of the row in this variable has inverse
bounded by $e^(C A_0)$ and the radii
have the needed slack. On this branch
$a^p$ stays relatively close to $c$ too,
by central closeness and the bounds on
variation. In either case derivatives
of $a^p$ and the projected positions
through order two cost $e^(C A_0)$.

#pagebreak()

= Matching and the shift

The short-triangle agreement of NS page
thirty-three now follows by uniqueness.
On witnesses obtained by movement up to
$10 e^(-V)$ from their own centers,
the comparison of NS page thirty-four
applies as stated with the larger cost
$e^(C tau)$ in place of $e^(C A_0)$ for
the cube variable. In the *coefficient*
variable, for pairs with the stated
root angles and relatively close cubes,
we have the sharper bound
$
              abs(Delta a^p)<=e^(C A_0) norm(Delta Y) .       quad (14a)
$
Indeed factor the differences of the
ordinary roots and use NS (12) exactly
as there. The single row and its lower
bound on $abs(L C_j)$ give the bound
first against $norm(Delta z^p)$.
Use the coefficient derivative of the
position correction to absorb the term
involving $Delta a^p$. Here and below
the two relatively close cubes specify
the same local branch between relatively
close coefficient values.

For equal $t$ within the distance tolerance
of NS page thirty-five, (14a) gives
matching for $b>2S_0$ as there. For
$b<=2 S_0$ use the larger relative disks
of page twenty-nine and the stability
of $c$ on short segments. The retained
angles select the right signs because
the relative square changes are $o(1)$
on those disks.

Replace $s_j$ in the common shift $psi$
by
$
            2D_j/3+(2/3) log abs(c)
$
as follows from (4). This gives the
same accuracy $o(1)$ as in NS on all
the actual projections. For the bound on
its radial derivative use Cauchy on
the relative variation of $c$ through
the enlarged disk on page forty-seven.

#pagebreak()

= Restricting the equations

In the remaining coarse estimates write
$
                         J=e^(C K_*) .
$
Thus $log J=o(b)$ and $log J=O(X)$.
Indeed $K_*<=10n^((7 epsilon)/4) X_0$.
The shift just constructed has radial
derivative bounded by $J$, with the
polynomial multipliers of NS included.
For angular displacement $100 e^(-V)$
the change is negligible even using the
cost $e^(C tau)$, by increasing $V$.

Take the restricted probes of NS page
thirty-six on the common radial chart
from (10), at a legal actual center.
In $(y,t)$ we can use
$
          abs(Delta y)<=10e^(-K_*), quad
                          abs(Delta t)<=e^(-2 S_1) .          quad (15)
$
Indeed these displacements lie in the
region supplied by pages nine through
eleven using the good test at $K_b$ and
the tilt. The coefficient $a_D^0$ and the
cube choice are controlled there.
Dropping ordinary terms off $cal(P)$
from each recipe gives NS (49) there,
with $K_*$ replacing $K$. The estimate
for the derivative in the Euler probe
requires only Cauchy in the radial
variable on a slightly larger chart.
It also follows by differentiation of
the implicit equation. Only retained
ordinary signs and the cube choice enter
the restricted functions. Agreement
on overlaps uses the same row choice,
the same list of free columns, matching
ordinary signs and matching cubes,
as on page eleven.

Use just the short list for $c$ in the
shift. Take $w_0$ to be the cube root of
$omega/c$ closest to $w$ at an actual
point. By pages forty-six and forty-seven
this also gives the correct cube choice
for all the preceding equations.


#pagebreak()

= Score and first net

Use NS pages thirty-seven through forty
with (15). All tail estimates there are
radial, with $K_*$ in place of $K$ on
the larger disks. In particular for the
Taylor order $k$ used there
$
           k b=(0.011+o(1)) Lambda, quad
                                  k K_*=o(gamma Lambda)
$
by (6) and $K_* / b=10 n^(-epsilon/4)$.
The precision $V$ used for angular
displacements can absorb the change from
the old angular chart to (15), since
it only requires the absolute Cauchy
cost, at most $e^(C T)$ even including
the relative normalization of scores.
Thus the restricted germs, their agreement
and their radial Lipschitz bounds $J e^b$
hold as in NS. The cyclic product
uses the projected true roots, with
position derivatives controlled on page
twenty-nine. Its upper bound is $C X$
in log, and the same choice of centers
costs $exp(C X)$ retained windows.

Use a net as on NS page forty-one with
$d_0=e^(-C_(11) K_*)$, for a sufficiently
large fixed constant. In the coarse case
omit the cube from the net. That is, use
$
        (Y,(chi(e^M abs(hat(G)_i)) hat(v)_i)_(i in cal(P))) , \
                            M=min(3 K_b,tau) .
$
Only the cutoff values are needed as
coordinates. All $I_0$ roots are kept
by page forty-six and (2). The cutoff
has $K lt.double M<=tau$, so NS (17)
gives the relative hatted comparison
wherever used. The mesh argument gives
$exp(C X)$ points and at most $J$
points nearby. Within $100d_0$ of a net
center, all but at most two retained
signs are fixed relative to it and
in particular the $I_0$ signs agree.
The cube will receive a separate local
choice. It can change on the scale of
(15) in $t$, so an ordinary mesh that
fine would cost too much.

#pagebreak()

= Common data across a radial chart

Fix a net point and take the recipe of
NS page forty-two with good rows. It is
legal with the required slack for near
points within $12d_0$. The undeleted
retained signs and $I_0$ signs are fixed.
We will
give a list of at most $n^C$ additional
angular disks and use up to three cube
choices on each one. The scalar function
used for Jensen comparison will be
available on a product of the radial disk
with any one such angular disk that
is needed.

Write $(y_*,t_*)$ for the net point.
Use $c$ and $a_D^(0,p)$, the hatted
linear solve of (3) with ordinary labels
restricted to $cal(P)$,
on
$
    abs(y-y_*)<=8 e^(-K_*), quad abs(t-t_*)<=100d_0 .
$
They are holomorphic and bounded by
$e^(C A_1)$ by the ordinary square
bounds and linear inverse. At any near
point within $12d_0$ of this chart use
its angular coordinate $t'$.
Throughout $abs(y-y_*)<=5e^(-K_*)$ at
$t=t'$,
$
   abs(a_D^(0,p)/c'-1)<=1/100, quad
             abs(c/c'-1)<=1/100, quad abs(c')>=e^(-C tau),   quad (16)
$
where $c'$ is the value of $c$ at that
near point. Use pages forty-six and
forty-seven and the fact that dropping
ordinary summands from the hatted solve
as on page thirty-one costs at most
$e^(-0.25 Lambda)$ by NS (37).

The angular disks will have a common
extension of these inequalities with
weaker constants for all $y$ in a slightly
smaller radial disk.

#pagebreak()

= Disks for the angular data

Here is a useful elementary construction.
Approximate the functions $c,a_D^(0,p)$ by
Taylor polynomials about $(y_*,t_*)$
with error at most $e^(-n^6)$ on the
product
$
       abs(y-y_*)<=5 e^(-K_*), quad abs(t-t_*)<=50d_0.
$
Use degree $N'=ceil(n^7)$ in each variable.
Cauchy suffices with the radius slack
on page thirty-three. For $y-y_*$
on the circle of the indicated radius,
use $N'+1$ equispaced values, giving
polynomially many univariate polynomials
in $t$. Count zero polynomials as
constant data and collect all roots
of the others. There are $n^C$ roots.

Cover $abs(t-t_*)<=12d_0$ with open
disk thirds of radii $r_D/3$, with the
following properties for the parent disks.
$
 e^(-2n^8)<=r_D<=d_0/100, quad
                        "number of disks"<=n^C .
$
On the disk of radius $10r_D$, each
sample polynomial either vanishes
identically, changes by at most $n^(-20)$
in relative value, or changes by at most
$e^(-n^6)$ in absolute value.

Indeed subdivide dyadic squares starting
with side $d_0/1000$. Use the concentric
disk of radius four side lengths for $D$.
Subdivide while the square is within
$n^(40)$ side lengths of a root and the
side exceeds $e^(-n^8)$. At each scale
there are only $n^C$ such squares and
there are $O(n^8)$ scales. Away from the
roots use the product of the at most
$N'$ linear factors. At terminal size use
the derivative bound $e^(C K_*)$ by
Cauchy for the sample polynomials on
the larger disk. This proves the claims.

#pagebreak()

= Extension in the angular coordinate

Keep angular disks whose thirds or full
tenfold enlargements contain some $t'$
as in (16), using only the actual near
points in range and their limits.
If one such $t'$ is in the enlargement,
then throughout the tenfold enlargement
and $abs(y-y_*)<=4e^(-K_*)$ we have
$
       abs(a_D^(0,p)/c'-1)<=1/50, quad
                      abs(c/c'-1)<=1/50 .                    quad (17)
$
In fact at the samples the changes are
bounded by $O(n^(-20))$ times the bound
at $t'$, plus $O(e^(-n^6))$. For each
polynomial in $y$ at fixed $t$, the
discrete Fourier formula bounds the
supremum of its change by $N'+1$ times
the sample bound. Use it on differences
and add the Taylor errors. This gives (17)
by (16), even if an individual sample has
a zero on the disk.

Consequently the restricted equations
for the chart recipe in NS page forty-two
exist on these products with three cube
choices. Use the proof on pages ten and
eleven, since the retained ordinary
squares have the required margins, the
determinant
retains its margin and (17) holds.
Each solution agrees with the required
one at every near center in chart range
and this angular disk having the given
cube choice. The comparisons of NS (49)
apply to every such center on its own
smaller neighborhood. All three functions
are bounded there as on page thirty-one.

In counting, points over any one angular
value and in range of a radial chart can
thus be compared using a common angular
disk and just the three choices. No
fine subdivision according to the modulus
of an inverse cube is needed.


#pagebreak()

= Local scalars and their polynomials

On each product of page thirty-five and
each branch use NS pages forty-two to
forty-four. Take near points in range
with the correct cube and angular value
in the fivefold disk. The derivative vector
of NS (52) is holomorphic with the
required bound, using the normalization
there and Cauchy in $y$. The lower and
upper comparisons hold by pages nineteen,
thirty-one and thirty-two. Thus choose
one scalar per product and branch with
the Jensen counts on NS page forty-four.
The random polynomial argument there
uses a net with spacing $e^(-C T)$.
Here the angular derivative of the vector
on a slightly smaller product can cost
$exp(C T+2n^8)$ by the disk bound.
To avoid this extra cost use the rescaled
coordinate
$
                          (t-"center"(D))/r_D
$
for the net and the derivative estimate.
In that coordinate the log cost is still
$C T$. The number of angular disks and
branches is polynomial per chart.

For position matching and representative
selection, approximate each such scalar
on the fourfold angular disk and the
radial disk of radius $2e^(-K_*)$ to
error below $e^(-V)$ by a polynomial
of degree $n^C$. Use Taylor approximation
on the larger product and add the small
monic-leading term of higher radial degree
as on page twenty-three of the #fp, with
a constant nonzero leading coefficient.
One can rescale to monic after making the
approximation. Fix $V=n^C$ sufficiently
large after all the preceding powers,
in particular much larger than $n^8$.
The scalar matching under angular movement
up to $100e^(-V)$ and this polynomial
approximation follows from NS page
forty-five with the same argument.

#pagebreak()

= Witness relation with the extra choices

Take the witnesses and two compact sets
of NS pages forty-five and forty-six.
For equal $t$ and matched sheets within
five times $R_(-3)$ in $y$ use
$
                        R_l=e^(-(1+l kappa)b)
$
as there. The chart coordinates on page
thirty-two differ by at most $J$ times
this displacement. Thus one chart works
for both. Use one angular disk with
$t$ in the double disk, from the cover by
thirds and the negligible witness movements.
The same cube works for both by matching
and (17). Hence the common scalar gives
intersection of the inner root lists as
in NS. The strict gain and quotient
construction hold as stated, using the
short-triangle property for the retained
sheets. Section radii $e^(-V)$ are
unchanged.

For the fiber bound use one such angular
disk per net point at the specified $t$.
There are $O(T)$ relevant scalar zeros per
branch. The Jensen and Blaschke estimates
apply in the radial disk because its radius
$e^(-K_*)$ greatly exceeds $d_0$. Group
by the three cube choices and by eight
sectors for each of the two possibly small
signs as in NS. Within each group sharing
a zero the cubes are relatively close by
(17), (4) and the projected accuracy.
Thus pages twenty-nine and thirty give
matching again. We get at most $exp(C X)$
points over a given $t$.

These arguments use limits of centers as
in NS. For instance if a witness is over
an edge of an angular disk, the scalar
comparison can use any other disk with
the witness in the double disk. Their
overlap requires no compatibility of
the scalar functions themselves.

#pagebreak()

= Using one collection of projection disks

For each radial chart use *all* its
scalar polynomials of page thirty-six
at once in the projection disk construction
of the #fp. Include those of neighboring
charts within $100d_0$. They have a
common degree bound polynomial in $n$,
including the number of angular disks per
chart. The total number being compared
locally is at most $J$. Use them also
outside their approximation regions for
this purely algebraic disk construction.

Use projection disks $D'$ as on page
twenty-three there, with bounded overlap
per radial chart, with the following
extra rule. Each double disk meeting
the working $t$ range of its chart
must lie in the double of some angular
disk $D$ of page thirty-four. This rule
uses the full cover, before any pruning.
It costs only a polynomial factor in
the number of projection disks. We give
the details next.

Fix one such $D$ per projection disk.
If an assignment will be used on it,
a witness in range comes from a near
center with $t'$ in the triple of $D$.
Thus $D$ was kept and the polynomials
on it are available for the assignment.
For that witness choose the appropriate
cube. All three choices are in the list
for comparisons. Each choice is locally
constant under continuation of the witness
in range, since it is read relative to
the local cube functions given by (17).
On equivalent witnesses the choice is
the same. Here the chart range for an
assignment is within $10d_0$, leaving
the slack to $12d_0$ used in (16).

#pagebreak()

= Cost of the extra rule

One explicit implementation is to mark
the centers of all disks $D$ in addition
to the omitted values in the projection
disk construction. For each marked
center use a small fixed relative size
for a projection disk compared with its
distance to that center, down to terminal
scale. Thus if the center of a projection
disk lies in $D/3$, its double lies in
$2D$. Terminal scale is much smaller
than every $r_D$. Take the full angular
cover on the needed range with slack at
the exterior edges, or use just centers
within $11d_0$ and the cover of radius
$12d_0$ above.

In detail, the dyadic subdivision for the
projection disks can always make these
additional cuts. Subdivide squares while
their fixed enlargement meets any extra
marked center and the side exceeds the
terminal threshold. At one size this
adds $O(1)$ required subdivisions per
extra center. The same holds with larger
fixed enlargements to ensure comparable
neighboring sizes. There are $O(V)$ scales.
As on pages twenty and twenty-one of the
#am one can equivalently take the minimum
of the original size function and a small
constant times the distance to the extra
points, with the common terminal floor.
The Lipschitz size rule and the covering
by thirds with bounded overlap persist.
All regular-disk conclusions are inherited
by shrinking under the original rule.

Use the same bounds as NS page forty-seven
for the omitted grids, with $K_*$ in place
of $K$. They cost $J$ including all
polynomial factors. The log inverse radii
remain $O(V)$ and the construction can use
oscillation tolerance $e^(-C_7 K_*)$ for
any sufficiently large fixed $C_7$ after
the first net constants. In particular
$log J=o(b)$ throughout.


#pagebreak()

= Representatives and occupation

Take blocks of polynomial roots as on
page twenty-four of the #fp, separately
for each of the chosen scalar functions
in an assignment. This includes the
cube choice. The block comparison for
two chart assignments uses both of their
polynomials in the omitted grids, so
does not require those choices to be
the same between charts. Each block
has polynomial length. Use one branch
or a constant terminal value per block.
We have (18), (19) there, since the same
inner-root and oscillation comparisons
apply. In particular $abs(y_(D') (t)-y)<=R_4$
for an assignment, with $y$ from any
witness of the class at that $t$.

Use the cutoff vector of page thirty-two
on representatives, continuing the
retained data from witnesses on the
short segments of matching. For cutoff
derivatives no inverse cube enters.
As on NS page forty-seven the first
two bounds have the form
$
                      J/r_(D'), quad J/r_(D')^2 .
$
Use the full cutoff vector only on
assigned points and extend the bumps
by zero with the same distance slack.
There is just one assignment at any
point in range per radial chart and
projection disk. The resulting smoothed
position $Y_*$ satisfies (20) on page
twenty-six of the #fp with these scales.

Indeed for occupation stop at displacements
$e^(-C_8 K_*)$ of the smoothed base.
The cutoff vector persists near its
initial value, by precisely the cutoff
root argument there. This uses no bound
on the oscillation of a cube on the
path. The *whole* collection of projection
disks per chart still costs $J$ in count,
including all subdivisions from page
thirty-nine. Thus both the conditional
disk occupation bound and its absorption
by $J e^(-b/2)=o(1)$ persist.

#pagebreak()

= Surface scores

For each representative use the local
score $h'$ of NS page forty on the
continued retained data. The cube is
continued from the witness and is
unambiguous on overlaps of short
segments by pages twenty-eight to
thirty. The score is subharmonic in a
local holomorphic evaluation. The only
derivative needed for comparing the
representative with witnesses is radial,
at the same $t$. Its bound is $J e^b$
by pages thirty-one and thirty-two, so
the score difference is bounded by
$e^(-3 kappa b)$.

We spell out why the continuation step
of page twenty-seven of the #fp still
applies. Start in a disk third with
original bump one, as in the #am.
Until $t$ moves by half the radius or
exit occurs, the representative has small
oscillation $O(e^(-C_7 K_*))$. Therefore,
as long as the assignment holds, the
witness base moves by at most this amount
plus $O(R_4)$, and the same local cutoff
argument as for occupation keeps its
vector within the enlarged range. At a
first possible loss, take limits using the
compact witnesses. The angular disk for
this assignment still has the required
slack by page thirty-eight. The cube
choice is continuous relative to (17),
even if it changes greatly in modulus on
the absolute scale of the chart.
Consequently the limiting assignment
holds by local constancy. This proves
continuation.

The bump average, boundary data and
occupation estimate of NS page forty-eight
now hold with the new $J$. The only errors
here cost $J e^(-3 kappa b)=o(gamma)$
after changing the constant in $J$.

#pagebreak()

= Attachment to actual points

Apply NS pages forty-eight and forty-nine.
Use all hatted squares at the smoothed
base for the sign test. The polynomial
bounds there hold since
$A_0=o(b)$ and $norm(Y)<=e^(2 A_0)$
at the centers. In particular the
logarithmic cutoff still uses the
polynomial upper bound on the squares
near actual positions. This gives the
cost on page forty-nine there, with
both log costs at most
$
                         C ell^C sqrt(n X) .
$

At an attachment with equal $t$ and
even twice the specified distance
$R_2$, we impose matching of the retained
data by continuation from the witness,
including the cube. This does not need
the actual point to be near, by pages
twenty-seven through thirty. Indeed the
actual projection is defined on all of
NS (46). As there the winner of the
nearby center remains legal. Its
restricted probe agrees on the common
germ, by matching ordinary roots and the
cube. More explicitly, the actual $I_0$
signs agree with the continued ones and
so the value of $c$ in the shift agrees
as well. The actual projected $w^p$
picks the continued determination of
$w_0$ by its relative accuracy and (4).
The two implicit systems with omitted
terms dropped have common solutions by
page eleven. Here (10) gave the enlarged
radial charts for every such actual
point, so the high Taylor comparison
of NS (50) also holds with its own
omitted signs.

This proves the lower comparison at
attachment used on NS page fifty.
The actual point is now near, so the
common scalar comparison with the
appropriate angular disk applies and
gives the same strict slack.

#pagebreak()

= Conclusion

The pullback in NS page fifty applies
unchanged. In particular the angular
cutoffs identifying all remaining signs
use only absolute approximation of
squares, and the sign tests are
subharmonic on the actual open region.
The raw case used the original projection
disks and the larger $J=e^(C X_0)$,
still with $log J=o(b)$ in that range.

For (47) of NS use maxima over all tilts
and any component choices. This adds
only a polynomial factor in the lists.
The convex gluing on NS page fifty-one
now applies, including the harmonic
barrier for the depth and the coordinate
$y$. The rounded maximizers in this
argument have the required lower bounds
by page twenty-seven, with the same
tilt before and after rounding. This
gives a packet of exit probability at
least $exp(-C ell^C sqrt(n X))$ at
$Q_0$. As in NS this contradicts the
choice of that point, by page four.
The final field bounds and count follow
as on NS pages fifty-two and fifty-three.

The remaining exponent constraint
$d<beta$ keeps the log depth of every
retained root below a fixed power $n^u$
with $u<1$. Indeed (2) uses the power
$1+d-beta+30epsilon$. No bound on the
size of $S$ follows here, so the argument
leaves the unrestricted count open.

We finish by giving the deferred radial
and short-list calculations needed above.


#pagebreak()

= Proof of the variation estimate

We prove (5) of page seven. Assume (7)
on the required disk, using only the
single recipe and the radius in (5).
Select a circle of radius between
$r_0/2$ and $3r_0/4$ on which
$
       abs(hat(u))>=e^(-C f), quad
                 abs(hat(G)_i)>=e^(-C f) quad(i in D) .
$
At fixed $r$ these are affine functions of
$y$, with constant terms $norm(y_j)^2$
and $k_i norm(y_j-y_i)^2$. These are
bounded below by inverse polynomials.
The central $abs(y_c)$ is polynomially
bounded. A sufficiently small slope
therefore gives the bound throughout.
For larger slopes avoid the modulus
of each zero relative to the center
by $r_0/100$. There are at most three
zeros to avoid.

At each point of that circle assign
any roots to the deleted labels and
use the constant auxiliary charges
$
                   tilde(q)_i=rho_i^0 hat(G)_i^(3/2)
                                             quad(i in D)
$
with the corresponding local branches.
Keep the ordinary charges unchanged.
For this local calculation the auxiliary
charges are frozen at the values at that
one point. Let $U_0$ be the resulting
exterior field on the cone, without $j$.
At the point,
$
                    U_0+a_D^0 hat(C)_j=F_D^0 .
$
For a derivative in $x=y,r$, the error
in the differentiated identity is the
sum, up to sign, of
$
                 hat(C)_i cal(L)_(i,x) rho_i^0 / hat(G)_i
$
by the product rule. These errors are
bounded by $e^(C f-P_*)$ on the circle.

#pagebreak()

= Applying the transport identity

By Cauchy $partial_y F_D^0$ has the
same bound, and $partial_r F_D^0$ is
already included in (3). Thus if
$
           F=U_0 wedge B_j, quad mu=L U_0/y,
$
then at the point
$
       norm(F)+norm(partial_y F)+norm(partial_r F)
                          <=e^(C f-P_*) , \
       abs(mu+a_D^0)+abs(partial_y (mu+a_D^0))
                          <=e^(C f-P_*) .
$
Use the row and column identities on
page five. The derivatives of $U_0$ here
are with the auxiliary charges held fixed.
Hence the pointwise calculation (14) on
page thirteen of the #rd applies to $mu$.
Its constants cost at most $e^(C f)$
here. Indeed their formulas use only
fixed powers of $1/abs(hat(u))$, the
coordinate sizes and $1/abs(y)$, besides
polynomial geometry bounds. We use
$abs(y)>=e^(-2A_0)$, $abs(r)<=e^(2 A_0)$
and $f gt.double K$. The computation needs
no lower bound on any auxiliary charge.

This gives
$
                abs(y partial_y a_D^0+3a_D^0/2)
                                      <=e^(C f-P_*)
$
all along the circle. Apply the maximum
principle to the holomorphic expression
on the left before taking absolute values.
This proves (5), including when there is
a zero of the central square $hat(u)$,
or either deleted square, in the disk.
No auxiliary charge has been extended as
a constant from one point to another in
using the maximum principle.

#pagebreak()

= Ordinary signs on the short list

At every coarse center subject to (10)
we claim
$
                         s_i<=2K_b quad(i in I_0) .           quad (18)
$
The same holds at limits. If this failed,
$s_i>2K_b$ for some $i in I_0$ would give
$K_b=o(tau)$ by (2). In particular
$K_b=o(D_j)$ and the corresponding
hatted depth is above $K_b$. Delete that
label in a legal recipe, for example
taking all hatted depths at least $K/2$.
Use the untilted line at scale $K_b$.
By page sixteen
$
         log M_D (K_b,0)<=-c' Lambda n^(-epsilon/4) .
$
Thus the true Euler probe has this log
upper bound plus $K_b$. The square
$g_i^D$ has central modulus at most
$2e^(-2K_b)$ by NS (24) and (2), and
radial derivative of modulus at least
$n^(-C)$. Use the simple zero and NS (43)
as on page twenty. The resulting bound
at the center is
$
                abs(rho_i^D)<=e^(-c'' Lambda n^(-epsilon/4))
$
for fixed $c''>0$. By NS (24) this is
impossible since $abs(lambda_i)>=e^(-D_0)$
and $Lambda n^(-epsilon/4) gt.double D_0$.
This proves (18).

Consequently the short-list functions
and their roots extend with one choice
of signs throughout disks with
$
           abs(Delta y)<=10e^(-K_*), quad
                            abs(Delta t)<=10e^(-K_*) .
$
Use $K_*=10 K_b$ and the bounds on
hatted derivatives. The initial true and
hatted signs correspond by NS (17) since
the short list has $s_i<=o(tau)$, even
if $K_b$ itself exceeds $D_j$.

#pagebreak()

= Matching the two coefficients

We give the estimates on the common
radial interval used from page twenty-eight.
At an actual center subject to (10), take
$
    abs(Delta y)<=10e^(-K_*), quad
                           abs(Delta t)<=100 e^(-V)
$
for one of the allowed tilts. We claim that
$c$ and every legal $a_D^0$ differ from
the initial $lambda_j$ by less than
$1/1000$ in relative value. The same
holds for $abs(Delta t)<=e^(-2 S_1)$
in the short-list calculation below.

For $K_b>=n^(d+epsilon/8)$ this follows
by the initial comparison, the derivative
bounds on pages six and seven for the
hatted solve, and the short-list formulas.
Indeed (2) makes $s_i<=o(tau)$ on $I_0$,
so its own chart log cost is $o(K_b)$
and $o(S_1)$. For $K_b<n^(d+epsilon/8)$
use (7) at $K_b$ with bound $e^(-4P_*)$
by page sixteen. Then (5) and integration
give relative change $o(1)$ in $a_D^0$.
Continuation to the indicated angular
displacements costs $e^(-S_1+C A_1)$
or less in absolute error, allowing
for the tilt.

To compare $c$, for each $i in D inter I_0$
integrate the radial derivative of
$hat(G)_i^(3/2)rho_i^0$ at fixed $r$.
By (18), (7) and the initial comparison
the result differs from $q_i$ by at most
$e^(-3P_*)$. In detail the derivative is
$hat(G)_i^(1/2) cal(L)_(i,y) rho_i^0$,
and the initial error is bounded by
$e^(-D_j/4)+e^(-0.7R)$. The angular shift
from the untilted line costs at most
$e^(-S_1+C K_b)$.

#pagebreak()

= Finishing the comparison

Division in the previous calculation
costs $e^(C K_b)$ in the small case of
page forty-seven, negligible against
$e^(P_*)$. When $i in D without I_0$
we must instead bound $rho_i^0$ itself.
At the center it is bounded by
$e^(-0.9D_0)$ by NS (10) and page seven.
Use the untilted radial disk of radius
$e^(-K_b)$ and the hatted Euler equation.
The two cases of pages fourteen and
fifteen apply with $f=K_b$. In the case
of a zero use inversion as there, now
with error $e^(-4P_*)$. Otherwise integrate
from the center and divide by the ordinary
branch as in the preceding paragraph.
Its logarithmic inverse cost is $O(K_b)$
on the central hundredth by the lower
bound from that case. This gives
$
                   abs(rho_i^0)<=e^(-2P_*)
$
on the required radial disk, including
the angular displacement by the derivative
estimate of page seven.

The ordinary terms outside $I_0$ that
remain in $F_D^0$ cost at most $e^(-0.9D_0)$
by their ordinary chart bounds. Apply
$L$ to (3) and use $L hat(C)_j=y$ and
$L F_D^0=0$. The preceding comparisons
give $abs(a_D^0-c)<=e^(-P_*)$, proving the
required relative estimate. At limits of
actual centers we can keep each fixed
recipe legal along the sequence. One such
recipe suffices for the statement about
$c$. For the chart applications with
a prescribed recipe from the net, strict
legality in range gives that same recipe
on nearby centers. This completes all
the deferred verifications.
