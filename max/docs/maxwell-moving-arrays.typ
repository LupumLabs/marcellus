#set document(title: "One change of strengths for an entire moving Coulomb array")
#set page(paper: "us-letter", margin: (x: 0.84in, y: 0.72in), numbering: "1")
#set text(size: 13.2pt, lang: "en")
#set par(leading: 0.65em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let gr = link("maxwell-graph.typ")[smoothed count]
#let pv = link("maxwell-pivot-area.typ")[largest-minor estimate]
#let ln = link("maxwell-strength-lines.typ")[charge directions]
#let mw = link("maxwell-mirror-wronskians.typ")[mirror calculation]
#let EE = math.bb("E")
#let dd = math.upright("d")
#let dom = math.cal("U")
#let co = math.cal("C")

= One change for a moving Coulomb array

Take $n>=2$ polynomial paths of sites $p_i (s) in RR^3$ and
strengths $q_i (s) in RR$, all of degree at most $D>=1$.
For $0<epsilon<=1$ take independent uniform multipliers
$b_i in [1,1+epsilon]$. Keep the *same* multipliers for all
$s in RR$. Write $Z_b (s)$ for the number of isolated zeros of
$
 F_b (x,s)=sum_i b_i q_i (s) frac(x-p_i (s),norm(x-p_i (s))^3).
$
At each time exclude all the sites. We allow collisions, vanishing
strengths, both signs, and changes in the affine dimension.

*Theorem 1.* With an absolute constant $C$,
$
    EE sup_(s in RR) Z_b (s)
            <= (n D)^C (1+log(1/epsilon))^8 .               quad (1)
$
There are no excluded times, even of measure zero. No bound on
the coefficients, and no minimum spacing or speed, is required.

The #gr gives a sharper mean for a single configuration.
The argument for #ln controls large counts outside short exceptional
intervals for moving strengths at fixed sites. Here we estimate
the maximum itself by counting connected trajectories and turns
of the time coordinate. A trajectory can have constant time.

We give a paper proof. It uses a real version of the #pv with
a different estimate for small boxes of parameters. After solving
the linear equations for the multipliers, one extra equation
can still involve *all* the distances. This allows a determinant
test even when its zeros on a trajectory are multiple. Theorem 4 also bounds the total
variation and the number of singular isolated zeros.

#pagebreak()
= Prescribed times

The following form allows the perturbation to vanish. Use
strengths
$
                 a_i (s)+b_i h_i (s),                        quad (2)
$
with $a_i,h_i$ arbitrary real polynomials of degrees at most $D$.
Keep the site paths and the box of multipliers as before. For
$R>=1$ let
$
 T_R={s: abs(a_i (s))<=R abs(h_i (s)) " for every " i}.
$
In particular an unperturbed label must be inactive at any
time being counted.

*Theorem 2.* With the supremum of an empty family of counts
taken to be zero,
$
     EE sup_(s in T_R) Z_b (s) <= (n D)^C (1+log(R/epsilon))^8 .
                                                               quad (3)
$
Theorem 1 takes $a_i=0$ and $h_i=q_i$.

For example put $b_i=1+u_i$, with the $u_i$ uniform on
$[0,1]$. Use $a_i=(1-s)q_i$ and $h_i=s q_i$, increasing the
degree budget by one. For the strengths $q_i (1+s u_i)$,
a single random constant $K>=0$ with $EE K<=(n(D+1))^C$
bounds the counts as follows, simultaneously for all $s!=0$.
$
                 Z_b (s)<=K (1+log^+ (1/abs(s)))^9 .        quad (4)
$
Indeed take $R=exp(2^j)$, $j>=0$, and sum the suprema in
(3) divided by $2^(9j)$. The first such $R$ above
$1+1/abs(s)$ suffices up to an absolute factor.

At a prescribed time with $h_i=0$ and arbitrary $a_i$ this method
gives no bound. Even an input attaining the unrestricted maximum
can be put there. A uniform estimate at that time would already
solve the deterministic problem.

#pagebreak()
= A linear system and one extra equation

Fix $1<=k<=3$, $N>=k$, $d=k$ or $k+1$. On an open semialgebraic
set $dom subset RR^d$ take a $k$ by $N$ matrix $A$ of rank $k$
everywhere. In column $j$ require
$
                 A_j (x)=v_j (x) sqrt(Q_j (x)),
$
with $Q_j$ a positive polynomial and $v_j$ a vector of rational
functions. Let $g_j$ also be rational, with $abs(g_j)<=R$.
Use $b in [1,1+epsilon]^N$ as above. Consider
$
                     A(x)(b+g(x))=0.                        quad (5)
$
For $d=k+1$ add a scalar equation $H(x,b)=0$, where $H$ is a
sum of terms
$
                b^alpha P(x) product_i Q_i (x)^(e_i/2).      quad (6)
$
Here $P$ is rational, the $e_i$ are integers and
$abs(alpha)=sum_j alpha_j<=4$. Require all denominators
nonzero on $dom$. Take $B>=2$ bounding $N$, the number of
terms, the degrees of the polynomials, rational numerators
and denominators, and the absolute exponents $abs(e_i)$.

*Lemma 3.* Almost surely (5) cuts out a smooth set of dimension
$d-k$, possibly empty. The expected number of isolated solutions
in $dom$, including the extra equation when present, is at most
$
                      B^C L^(2d), quad
         L=ceil(log_2 (16 N R/epsilon)).                    quad (7)
$
The constant $C$ is absolute. No bound on the description
of $dom$ enters. All equations are real with positive
square roots. We count isolated points as a set, without
multiplicities. We first give the one-dimensional estimate
which makes the extra equation possible.

#pagebreak()
= One real algebraic curve

Use $d<=4$ and a parameter $B>=2$. In $RR^d$ take $d-1$
polynomial equations $P_i=0$ of degrees at most $E>=1$.
Use only the locus where the gradients are independent. On
it consider
$
              h=sum_(j=1)^m p_j product_l Q_l^(e_(j l)/2).  quad (8)
$
Use the same bounds $B$ as in (6) for this expression, now
with $p_j$ rational, $m<=B$ and at most $B$ polynomials
$Q_l$. Require $Q_l>0$ and all denominators nonzero. Call
this whole smooth locus $co$.

*Claim.* The number of zeros on $co$ at which the tangential
derivative of $h$ is nonzero is at most
$
                          B^C E^d.                          quad (9)
$
In particular any further open restriction costs nothing.
We keep the power of $E$ explicit. A separate count for a
different basis of summands on each component could lose
a power of this parameter.

Write $T$ for the tangent vector field given by the signed
maximal minors of the matrix of gradients. Its degree is at
most $(d-1) E$ and it never vanishes on $co$. In dimension
one take $T=1$. By the elementary polynomial sign bound (4)
of #ln, $co$ has at most $B^C E^d$ components. We use that
bound also for additional sign tests below. For $S$ polynomials
of degrees at most $a>=1$ in $d$ variables it bounds the
total number of connected components over all signs, zeros
included, by $(C(S+1)a)^d$.

The method of prefix Wronskians also appears in the #mw.
Here the algebraic equations of the curve can change with
the values of all the free multipliers.

#pagebreak()
= One list of Wronskians suffices

Discard the case $m=0$. Perturb each $p_j$ by adding an
independent polynomial of degree at most $m-1$ with arbitrarily
small coefficients. Let $f_j$ be the resulting summands and
put
$
            W_i=det (T^(a-1) f_j)_(1<=a,j<=i).
$
The perturbations can ensure that none of the $W_i$
vanishes identically on any component. Indeed choose one
point per component. At each chosen point there is a linear
coordinate with nonzero derivative along $T$. Its first $m$
powers, starting at zero, prescribe arbitrary jets through
order $m-1$ in that coordinate. Multiplication by the
nonvanishing radical product is invertible on these jets.
Thus each determinant test at that point is a nonzero
polynomial in the perturbation coefficients. Avoid the
finitely many zero sets. Any finite sample of transverse
zeros of (8) persists in disjoint neighborhoods under a
sufficiently small perturbation, by the implicit function
theorem.

After factoring the radical product from each column,
each determinant is rational with numerator and denominator
degrees at most $B^C E$. To see the degree bound, for a
radical product $r$ use
$
                 T(r u)= r (T u+u sum_l e_l (T Q_l)/(2 Q_l)).
$
Take $D_0$ to be the product of all initial denominators
and all $Q_l$. Its degree is at most $B^C$. Start with
denominator $D_0$. Each derivative increases its power by at
most one and the numerator degree by at most $B^C+d E$.
Use one common power per row and expand the determinant.
Every denominator stays nonzero on $co$.

#pagebreak()
= Cutting the curve

Cut $co$ at the zeros of the numerators of all $W_i$. The
zeros are isolated on the curve by real analyticity and the
choice of perturbation. The sign bound gives at most
$B^C E^d$ cut points and at most $B^C E^d$ remaining connected
pieces in total. A circular piece may be cut at one more
point. Count the cut points themselves at cost one each.

On each remaining interval a nonzero linear combination
of $f_1,...,f_m$ has at most $m-1$ distinct zeros, where
nonzero refers to the coefficient vector. Indeed $f_1$
never vanishes. Divide by it and differentiate along $T$.
The new list consists of $T(f_j/f_1)$ for $2<=j<=m$. Its
prefix determinants of size $i$ are
$
                           W_(i+1)/f_1^(i+1).
$
This follows by the product rule, removing the common
factor $f_1$ from all functions before expanding along
the constant column. Induction and Rolle's theorem prove
the assertion. When only the first coefficient is nonzero
there are no zeros. The derivative along $T$ is a nowhere
zero multiple of the ordinary derivative in every regular
parameter, so intervals with open or infinite ends cause
no problem.

This proves (9), first for the perturbed sum and then
for each finite sample of the original transverse zeros.
The use of positive real radicals matters. On a complex
curve the interval argument is unavailable, and counting
all radical signs could already cost exponentially many
points.

For a square system of $d$ polynomial equations of degrees
at most $E$, the corresponding bound $C E^d$ for regular
zeros follows immediately from the sign bound, since every
such zero is isolated.

#pagebreak()
= Eliminating the pivot parameters

We prove Lemma 3. Cover $dom$ by the open sets indexed by
$k$-subsets $J$ of columns on which
$
           det A_J != 0, quad
           M=A_J^(-1) A_(J^c), quad abs(M_(i j))<2.
$
Indeed choosing a largest minor gives absolute values at
most one by Cramer's rule. We allow overlap to keep the
sets open at ties. There are at most $B^3$ choices.

Fix one such set $V$ and *any* values $b'$ of the parameters
on $J^c$ in their box. The remaining uniform parameters are
prescribed by (5),
$
             b_J=w(x), quad
             w_i=-g_i-sum_(j in J^c) M_(i j) (b'_j+g_j).    quad (10)
$
Here $i$ indexes the pivot label. Sard's theorem applied
to $w$ on $V$ gives regular fibers almost surely, of
dimension $d-k$. At a solution the spatial derivative
of (5) equals $-A_J D w$. This proves the smoothness
assertion after integrating the free parameters and
taking all charts.

In dimension $k+1$ let $h(x)$ denote $H$ after (10).
Each $M_(i j)$ is a rational function times
$sqrt(Q_j/Q_i)$, with rational degrees at most $B^C$
by factoring the radicals out of the columns. Consequently
$h$ has form (8), with bounds $B^C$. This is where we
use the fixed degree in $b$. No such expansion is required
of any determinant with order growing with $N$.

Counts here and below are measurable. For example, existence
of at least a specified finite number of isolated points
can be expressed using real quantifiers and neighborhoods,
and all data are semialgebraic. This also applies with
a further existential quantifier for time.

#pagebreak()
= Counting on a regular level

In dimension $k$ take $Y=V$. In dimension $k+1$ take
$Y={x in V:h(x)=lambda}$ for any regular value $lambda$
of $h$. Thus $Y$ is a smooth $k$-manifold. We prove the
bound (7) on this chart for the number of preimages under
$w$ on $Y$, uniformly in the regular value.

It suffices to use regular levels. Indeed choose a sequence
$delta_l>0$ tending to zero with both $plus.minus delta_l$
regular for $h$, by Sard's theorem. On each regular
one-dimensional fiber of $w$ an isolated zero of $h$
gives a point at one of the two levels for all sufficiently
large $l$, arbitrarily close to the zero. Join the zero to a
point with nonzero value in a small interval of the fiber
and apply the intermediate value theorem. Take disjoint
intervals for any finite sample. Thus the count is at most
the lower limit of the sums at the two levels. Fatou's
lemma proves the desired estimate. This argument is
conditional on $b'$ throughout.

Write $I=[1,1+epsilon]$ and $Y_0=Y ∩ w^(-1) (I^k)$.
By change of variables the mean to bound is
$
   epsilon^(-k) integral_(Y_0)
              abs(dd w_1 ∧ dots ∧ dd w_k).           quad (11)
$
The absolute differential denotes the associated density.
To verify this equality, discard critical points where the
density is zero and whose values are null by Sard. Partition
the regular set into countably many Borel pieces on each
of which the map is a diffeomorphism onto its image in a
coordinate neighborhood, restricted to that piece. Sum
ordinary change of variables. The same argument applies
to any Borel subset and any smooth map to $RR^k$ below.

#pagebreak()
= Small errors without derivative estimates

There is a rational function $P$ of degree at most $C L^2$
with positive denominator on $[0,4]$, $P(0)=0$ and
$
                abs(P(t)-sqrt(t))<=4 dot 2^(-L)
                     quad (0<=t<=4).                       quad (12)
$
Use a dyadic version of the product in Newman's rational
approximation of the absolute value. Set
$
     p(y)=product_(a=1)^L (y+2^(-a))^L, quad
     P(4y^2)=2y frac(p(y)-p(-y),p(y)+p(-y)).
$
The numerator and denominator are even. If $2^(-L)<=y<=1$,
some factor scale is within a factor two of $y$, so
$abs(p(-y)/p(y))<=3^(-L)$, all other ratios having modulus
at most one. The error is at most $4 dot 3^(-L)/(1-3^(-L))$,
sufficient since $L>=4$. If $0<=y<=2^(-L)$ the result lies
between zero and $2y$. These facts also give positivity
of the denominator.

Split $V$ by the signs $sigma_(i j)$ of the entries of $M$,
allowing zero. There are at most $B^C$ patterns by the
polynomial sign bound, since radicals are positive. For
each occurring pattern set
$
     tilde(M)_(i j)=sigma_(i j) P(M_(i j)^2), quad
     U_i=-g_i-sum_(j in J^c) tilde(M)_(i j) (b'_j+g_j).
$
These are rational functions of degrees at most $B^C L^2$,
even with one denominator per summand. Use the fixed signs
as constants on the entire open chart when taking derivatives.

#pagebreak()
= Each map sees a small target

On the chart write
$
 w_i=U_i+sum_(j in J^c) E_(i j), quad
 E_(i j)=-(M_(i j)-tilde(M)_(i j))(b'_j+g_j).
$
The identity holds everywhere for each fixed pattern.
On the matching piece of $Y_0$, (12) gives
$
           abs(E_(i j))<=12 R dot 2^(-L)<=epsilon/N,
           quad abs(U_i-w_i)<=epsilon.
$
Expand the wedge in (11) and take absolute values term
by term. There are at most $B^C$ maps $f=(f_1,...,f_k)$
where each $f_i$ is $U_i$ or one $E_(i j)$. Each map on
this piece has image in a box of volume at most
$(3 epsilon)^k$, since $w_i in I$. No bound on derivatives
of the errors has been used.

By change of variables again it suffices to bound the
number of regular preimages on $Y$ of almost every value
$z$ of each $f$. At any such preimage we have $k$
polynomial equations, with independent differentials
on $Y$, of degrees at most $B^C L^2$. Indeed clear
denominators in $U_i=z_i$. For an error put $v=b'_j+g_j$
and use
$
          v^2 M_(i j)^2 - (v tilde(M)_(i j)-z_i)^2=0.
$
Before clearing denominators its differential at the
point is $-2 v M_(i j) dd E_(i j)$. A zero multiplier
would force $z_i=0$ on the matching pattern, since
$P(0)=0$. These target hyperplanes are null and may be
discarded. All cleared denominators are nonzero on the
chart. We need regularity only at preimages being counted,
and may count additional points of the polynomial system.

#pagebreak()
= The transverse intersection

If $d=k$, regular polynomial zeros cost at most $B^C L^(2k)$
by the square estimate on page six. Suppose $d=k+1$. The
$k$ cleared polynomials have independent gradients in
the ambient space, since their differentials are independent
on $Y$. Together with $h-lambda$ they have full rank.
Indeed the tangent space of $Y$ is the kernel of the
nonzero differential of $h$. Thus $h-lambda$ has
*nonzero* derivative on the smooth algebraic curve
defined by the cleared polynomials at the point. Use (9)
with the bounds $B^C$ for the sum and $E<=B^C L^2$ for the
equations. There are at most $B^C L^(2d)$ such points.

This bounds the integral for a single map on a single
piece by
$
                    (3 epsilon)^k B^C L^(2d).
$
The factor $epsilon^k$ cancels the entire density in
(11). Sum over the maps, the sign pieces and the pivot
sets and integrate in $b'$. All costs outside $L^(2d)$
are polynomial in $B$, proving Lemma 3.

Two features of this argument are important for (1).
No lower bound on the largest minor was required, since we
approximate ratios only *after* solving the exact system.
Also the additional equation $H$ is evaluated on the exact
graph (10), even in terms of the integral where every row
of $f$ uses a rational approximation. We get one algebraic
curve per target value there. A second independent dense
equation in a further variable would leave a surface for
the last two equations. The argument by Rolle would no
longer apply directly.

#pagebreak()
= Breaking up the time axis

We apply the lemma to (2). Cut the real line at the real
roots of the nonidentically zero polynomials among
$
               h_i, quad R^2 h_i^2-a_i^2
$
and all minors of orders one through three of the matrix
whose columns are all pairwise differences $p_i-p_j$.
There are at most $(n D)^C$ cut points. Every intervening
open interval lies in $T_R$ or misses it. Keep just those
inside, along with each cut point belonging to $T_R$ as
a separate singleton.

On a resulting piece take as active all labels with
$h_i!=0$. The discarded strengths vanish by the definition
of $T_R$. Still exclude their sites. There is a fixed affine
dimension $r$ of the active sites. With no active site,
or if $r=0$, there are no isolated zeros. With one common
location the field is either everywhere zero off the sites
or nowhere zero there. Coincident labels need no combining.

For $r>=1$ choose an active origin $p_o$ and a $3$ by $r$
matrix $W$ of independent differences from that origin,
with the same label choices throughout the piece. In the
affine span use coordinates
$
             x=p_o+W y, quad y in RR^r.
$
Solve $W^T F_b=0$. The vector field belongs to the column
space of $W$, so this is equivalent to the full equation.
In (5) take $k=r$ and
$
 Q_i=norm(x-p_i)^2, quad g_i=a_i/h_i, quad
          A_i=h_i W^T (x-p_i) Q_i^(-2) sqrt(Q_i).
$
These columns have rank $r$ everywhere off the sites.
Before multiplication by the nonzero scalars their
differences span $RR^r$ since $W^T W$ is invertible.

#pagebreak()
= The remaining spatial region

For $r=3$ we have covered all points. For $r=1$ a zero
off the line lies on a circle of zeros by rotation about
that line, even if finitely many inactive site locations
are removed from the circle. No such zero is isolated.

For $r=2$ take a second chart with $y=x in RR^3$ off
the plane and $k=3$. Use the same formulas with $W^T$
in the column expression replaced by the identity.
The column differences before scaling give two directions
in the plane and one displacement adds a third. To
exclude the plane impose
$
                G=det[W, x-p_o] !=0 .
$
In both charts exclude all sites by $Q_i>0$ for all
labels. This open restriction uses the definition of $Q_i$
also at inactive sites.

On the singleton pieces we have $d=k$ variables and
Lemma 3 gives the claimed estimate after summation.
Indeed an isolated spatial zero remains isolated on its
chart at fixed time. On each interval the variables are
$z=(y,s)$, so $d=k+1$. The open domain $dom$ is given
by the interval and the stated restrictions in the
chart. The matrices and offsets have bounds $B<=(n D)^C$,
and the number of active labels takes the role of $N$.
Unused parameters integrate out.

Write $P_b (z)=A(z)(b+g(z))$. Almost surely on every
such chart
$
                     X_b={z in dom:P_b (z)=0}
$
is a regular real analytic curve or is empty, by Lemma 3.
This asserts regularity in *space and time together*.
The spatial system can have singular zeros at particular
times. The curve is semialgebraic and has only finitely
many connected components.

#pagebreak()
= A minimum on each component

On a chart over an open interval let $E_0$ be its set of
finite endpoints. For $u in RR^(k+1)$ use
$
 phi_u (z)=norm(z)^2+u dot z+sum_i 1/Q_i
          +sum_(a in E_0) 1/(s-a)^2
          + 1/G^2 ,
$
omitting the last term except off the plane. Every sublevel
in $dom$ is compact. The quadratic part controls infinity
and the reciprocal terms diverge on approach to any finite
boundary within bounded sets. The curve is closed relative
to $dom$, as are its connected components. Each nonempty
component therefore has a minimum of $phi_u$.

For a fixed smooth $X_b$, almost every $u$ makes $phi_u$
nonconstant on every component. On any component choose
two distinct points. Equality of the values lies on an
affine hyperplane in $u$. Use Fubini to choose a fixed
$u$ working for almost every $b$. For measurability,
constancy on some component is equivalent to constancy
in a relative neighborhood of some point by analyticity,
which gives a semialgebraic test on regular fibers.

Each such minimum is an isolated solution on $X_b$ of
$
                 H_u=det mat(D_z P_b;D_z phi_u)=0 .          quad (13)
$
Indeed the determinant vanishes exactly at critical
points of the restriction, which are isolated by
analyticity and nonconstancy on a connected curve.
Expansion gives (6) with bounds $(n D)^C$. Each derivative
of a column uses the same radical times a rational vector,
and there are at most three rows linear or affine in $b$.
The rational last row has polynomial degrees even after
clearing the sums. Lemma 3 thus bounds the mean number
of minima, and these suffice to mark all the components.

#pagebreak()
= Turns and simultaneous counts

Use (13) a second time with $s$ in place of $phi_u$.
On each component with nonconstant time, critical points
of time are isolated solutions of this system, including
points where the derivative has a multiple zero. There
are finitely many by semialgebraicity. Let $T$ count all
these points on the chart. On a constant-time component,
no point is isolated in its spatial slice, since $y$
gives injective spatial coordinates for fixed $s$.
Such a component contributes neither to $T$ nor to the
count we seek.

Removing the critical points from all nonconstant
components gives at most $M+T$ connected pieces, where
$M$ is the number of minima counted on page fourteen.
Deleting a point from a connected one-manifold increases
the number of components by at most one. On each remaining
piece $s$ is strictly monotone in an interval parameter,
as its derivative never vanishes. A circle would have
an extremum. Thus the number of isolated points of
*every* time slice on the chart is bounded by
$
                            M+2T .                          quad (14)
$
This counts the removed points too. It does not require
any control on how the trajectories meet the boundary
of the chart.

The expectations of $M$ and $T$ are bounded by
$(n D)^C (1+log(R/epsilon))^8$ from (7), since $d<=4$.
Sum (14) over the charts, intervals and the separate
fixed-time estimates for the singletons. This proves
Theorem 2 and hence Theorem 1. In particular (3) also
bounds, up to the absolute exponent of $n D$, the expected
total number of trajectory components and their isolated
time-critical points in this decomposition. It gives no
bound uniform as $epsilon$ tends to zero.

#pagebreak()
= How often can the count change?

Extend $Z_b$ by zero off $T_R$, meaning use
$Z_b^* (s)=bold(1)_(T_R)(s) Z_b (s)$ on $RR$. Let $S_b$
be the number of pairs $(x,s)$ with $s in T_R$ at which
$x$ is an isolated spatial zero with singular *full*
spatial derivative $D_x F_b$.

*Theorem 4.* For the data of Theorem 2,
$
 EE (S_b+"Var"(Z_b^*))<=(n D)^C (1+log(R/epsilon))^8 ,       quad (15)
$
where variation is the supremum of the sum of absolute
successive differences over finite increasing time lists.
In particular this controls exceptional values even at an
individual instant. Both counts are measurable, using
finite samples and real quantifiers.

The extra issue is isolation in the ambient space.
At a zero on a moving line or plane, the chart derivative
does not test perturbations normal to that span. At fixed
time, with $v_i=x-p_i$, the derivative is
$
   sum_i (a_i+b_i h_i)
       (Q_i^(-3/2) I_3-3 Q_i^(-5/2) v_i v_i^T).
$
It preserves the span directions and their orthogonal
complement. On that complement it acts by the scalar
$
                H=sum_i (a_i+b_i h_i) Q_i^(-3/2).           quad (16)
$
On the span its matrix in the field equations, using
$W^T$ on the left and $W$ on the right, is $D_y P_b$.
Invertibility of this matrix tests the tangential block.
For the three-dimensional charts $D_y P_b$ already tests
the full derivative.

#pagebreak()
= Singular points in space

On a smooth trajectory, $D_y P_b$ is singular exactly
at a critical point of time. A nonzero spatial kernel
vector gives a tangent with time derivative zero, and
conversely, since the tangent space has dimension one.
On nonconstant components this costs $T$.

For $r=1,2$ inside the span also count (16) on $X_b$.
Appending this row to the chart equations gives rank
$r+1$ in the active parameters everywhere. Up to nonzero
column factors the columns are $(W^T (x-p_i),1)$.
Their differences give the first $r$ directions and
their last entry adds one. Hence almost surely the
augmented system is regular and zero-dimensional in
$(y,s)$ by the square case of Lemma 3. Write $U$ for
its count. Its expectation obeys (7) with $d=r+1$.
Use $U=0$ on the other charts.

On singleton pieces all spatial chart zeros are regular
in the chart almost surely. The extra row for $r=1,2$
has no simultaneous zero there almost surely. Indeed
solve for $r+1$ parameters by an invertible minor as
on page seven. The parameter image from $r$ variables
is null by Sard's theorem after fixing the others.
There are only finitely many charts.

An isolated spatial zero on an interval must lie on a
nonconstant component of its chart. Thus the sum of
$T+U$ over all charts bounds $S_b$ almost surely.
It also bounds all chart points on nonconstant
components that could fail to be isolated in space,
since an invertible spatial derivative implies isolation.

#pagebreak()
= Total variation

For an interval chart let $N_b (s)$ count all slice
points on the nonconstant components. Extend the count
by zero outside the interval. By page fifteen this is
a sum of at most $M+T$ indicators of open intervals,
possibly unbounded, plus $T$ indicators of singletons.
Indeed the open intervals are the images of the pieces
after removing critical points. They are open because
time is a local diffeomorphism there. Hence
$
                    "Var"(N_b)<=2 M+4 T .
$
To obtain the isolated spatial count contributed by
that chart, subtract at most $T+U$ singleton indicators,
by page seventeen. The charts at each time are disjoint
in space. A constant-time component contributes no
isolated point. Finally add each separate singleton
piece of $T_R$ from the time decomposition, including
cut points adjacent to retained intervals, at variation
cost at most twice its isolated count. The triangle
inequality and the preceding expectation bounds give
(15).

For example, take the multiplicative perturbation on
the entire real line. With probability one there are
only finitely many times where the count fails to be
locally constant. Their number has polynomial expectation
at constant perturbation size. The same holds for the
number of times with a singular isolated zero. The two
events need not coincide. Roots escaping to infinity,
or entering sites, cost endpoints of the monotone
intervals in the proof. No assertion of properness of the
spatial equilibrium equations was used.

All estimates concern one polynomial parameter. Allowing
a second independent time would already require further
control of a positive-dimensional family of turns.

#pagebreak()
= Two slice checks

*Collision.* Take two positive charges at $(s,0,0)$ and
$(-s,0,0)$ of arbitrary constant positive strengths, with
the random factors of Theorem 1. For $s!=0$ any zero must
be strictly between the sites by the weighted average
identity. Equality of the two inverse-square forces picks
exactly one point, regular by differentiation on the axis
and the positive normal scalar (16). At $s=0$ there is no
zero. The count has variation two and there is never a
singular isolated zero. The cut point in the time
decomposition matters even in this case.

*Loss of spatial isolation.* For a single choice of
coefficients put the sites at $plus.minus e_1,plus.minus e_2$,
where $e_i$ are the standard basis vectors. Give the first
pair strengths $1,1$ and the second $s-1,s-1$. The origin
is always a zero, and the normal scalar there is $2s$.
At $s=0$ its full derivative is
$
                          op("diag")(-6,6,0).
$
It is regular as a zero in the plane. In space the whole
third axis consists of zeros at that time, by cancellation
of the equal denominators. At every sufficiently small
nonzero time the origin is regular in space. Thus counting
all points on the nonconstant planar trajectory would
give a wrong value at zero. The subtraction on page
eighteen is needed even for a transverse zero of the
normal scalar along the trajectory.

This second calculation illustrates the distinction
between two notions of isolation. It is a fixed example
and uses no claim about the probability of preserving the
two pair equalities.
