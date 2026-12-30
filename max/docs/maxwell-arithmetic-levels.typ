#set document(title: "Coulomb equilibria on arithmetic grids of inverse levels")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let pt = link("maxwell-parabolic-triples.typ")[triples of levels]
#let dr = link("maxwell-dense-reversals.typ")[dense reversals]
#let pr = link("maxwell-pivot-precision.typ")[largest minors at exponential precision]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let ms = link("maxwell-mixed-strip.typ")[one protected pair]
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let ii = math.upright("i")
#let re = math.op("Re")
#let sgn = math.op("sign")
#let lg = math.op("log")

= Arithmetic grids of inverse levels

Let $n=2m$. Take an arithmetic progression
$
     x_l=x_1+(l-1)h, quad 1<=l<=m, quad
           2<=x_1<x_m<=3 .
$
Put $u_l=1/x_l$. Use sites $p_T=(T,T^2,0)$
at both $T=plus.minus sqrt(u_l)$ on every
level. Take real strengths
$
   q_(l,plus.minus)=d_l plus.minus b_l, quad
       A_l=sqrt(u_l) b_l=a epsilon_l u_l^3, quad
                    epsilon_l in {plus.minus 1}.
$
There are no restrictions on the list of signs.

Fix $A,L>=1$. Assume
$
  h,a>=n^(-A), quad n^(-A)<=abs(q_T)<=1 .
$
For every four distinct signed parameters
other than two complete levels require
$
                       abs(sum T)>n^(-L).                     quad (1)
$

*Theorem.* For sufficiently large $n$ the
number of isolated real off-site equilibria
$
                sum_T q_T frac(x-p_T,norm(x-p_T)^3)=0
$
is at most
$
                          exp(O_(A,L)(n^(3/4) log n)) .        quad (2)
$
If some $d_l!=0$, this counts all solutions,
including complex local multiplicities on the
positive lifts off the plane of the sites.
The $d_l$ may be arbitrarily small or all zero.
A corollary on page thirty-seven covers fractional
linear images, including arithmetic $u_l$ with
constant $abs(A_l)$.

#pagebreak()
= A shorter estimate

Write
$
    sigma=max_l abs(d_l), quad
       H_0=sqrt(n)(log n)^(3/2), quad H_1=n^(3/4) log n .
$
We obtain
$
                           exp(O_(A,L)(H_0))                  quad (3)
$
if any of the following conditions holds.

+ $m$ is odd.
+ $sigma>=exp(-H_0)$.
+ $sigma<=exp(-n^M)$ for a sufficiently
  large fixed $M$ depending on $A,L$.

Both estimates also hold after changing
each $u_l,A_l$ by at most $exp(-n^C)$ with
sufficiently large fixed $C$ after $M$.
Keep complete reflected levels and impose
the charge bounds and (1) on the actual data.
Use the actual $d_l$ throughout.

For examples take $h=n^(-B)$ for any
fixed positive integer $B$ and use
$
       x_1=2+frac(j,2n^6), quad 1<=j<=n^6 .
$
Page eight of #dr gives (1) with
$L=100(B+20)$ after excluding at most
$32 n^4$ choices of $j$. Indeed the shifts
are distinct rationals and the $x_l$ have
numerators and denominators at most
$n^(B+12)$. One may take $a=1/2$ and
$abs(d_l)<=1/100$ with $A>=max(2,B)$
for all large $n$. Arbitrarily many levels
may be matched by the same reflection in
the inverse coordinate. Every two levels
give a circle through four sites.

#pagebreak()
= One selected level

This is a paper argument. We start with
the exact grids. We use $P$ for varying
polynomial bounds in $n$, with powers allowed
to depend on $A,L$ and on previously fixed
exponents. Our notation $H_0,H_1$ denotes
costs, separate from series in the references.

The plane of the sites and the case $sigma=0$
are covered as on page sixteen of #pt by the
plane and opposite charge estimates. Indeed
all gaps are inverse polynomial, with only
reflected quartets to consider. For $sigma>0$
set
$
        D_l=d_l/sigma, quad mu_l=epsilon_l x_l D_l.
$
Choose $i$ maximizing $abs(mu_i)$, between two
and three. The key is a scalar estimate at
every contact involving $i$ for small $sigma$.

+ In a real contact chart we take two
  coefficients of a folded potential, using
  the first transverse displacement to get
  the second. Their nearest terms cannot
  both cancel. This argument requires that
  a sum on the starting line be appreciable.
+ If that sum cancels completely, there is
  a single possible matching. We continue
  the stationary value before expanding in
  the amplitude. Quantitative control of the
  transverse Hessian uses a polynomial on a
  circular arc and a power of a geometric sum.
+ With these estimates we can put poles at
  level $i$, as in #ms. At larger $sigma$
  we directly exclude contacts there on a
  thin strip. We give the cutoff costs for
  both methods.

#pagebreak()
= Complex solutions

Use independent complex variables $X,Y,D$
and write
$
 R(v)&=v^2+(1-2Y)v+D, \
 Q(T)&=R(T^2)-2X T, quad r_T^2=Q(T)!=0, \
 S&=max(1,abs(X),abs(Y),abs(D)), \
      u&=abs(X)/S, quad d=min_T abs(Q(T))/S .
$
Here $D$ without an index is a position
coordinate. With $V=sum_T q'_T/r_T$ the
equations are
$
          sum_T frac(q'_T,r_T^3)(1,T,T^2)=0 .                quad (4)
$
These impose stationarity of $V$. Off the
plane, $D=X^2+Y^2+Z^2$ gives a regular
change of coordinates with at most two
heights. At physical solutions use positive
radicals and the prescribed strengths.

Group the levels in pairs $l,m+1-l$ and
singly at a possible middle level. Use
independent complex parameters about zero
on groups $g$ and on sites, taking
$
    q'_T=(1+z_(g(l))) q_T+sigma^3 y_T .                      quad (5)
$
Take disk radii $exp(-n^2)$. In particular
the additive scale may depend on the actual
input with no lower bound.

By pages seventeen and eighteen of #pt at
$d<=2tau$ with $tau=n^(-F)$ for fixed large
$F$, a unique quartet of two levels has all
four moduli of $Q$ between $S d$ and $P S d$.
Also $S<=P$ and all other moduli are at
least $1/P$. There are no physical solutions
here. This uses interpolation, the gaps
and (1). The bounds precede the choice of $F$.

#pagebreak()
= Which contacts need an estimate?

Take $H=H_0$ in the cases of (3) and
$H=H_1$ otherwise. Put
$
 tau_c=exp(-F_c H), quad eta=exp(-G H)
$
with $F_c,G$ sufficiently large in that
order. Select
$
 d>=tau_c/2, quad u<=2eta, quad
                 abs(r_(l,+)/r_(l,-)-1)<1/2
$
at every level. Agreement has no boundary
here for $G$ large since the squared ratios
are within $O(eta/tau_c)$ of one.

Consider a small quartet at levels $i,j$.
For any fixed $K>=1$, if $sigma>=exp(-K H)$,
there is no such contact on $tau/2<=d<=2tau$
under selection, for large choices of
the exponents. Indeed the two even rows
of (4) can isolate level $i$ among the two.
At exterior levels agreement bounds their
paired terms by $P(sigma+eta)$ by (5).
Multiplying by $r_(i,+)^3$ therefore gives
$
   abs(2d_i)<=P(eta/tau+sigma exp(-n^2)
                              +(sigma+eta) tau^(3/2)).
$
This contradicts $abs(d_i)>=2 sigma/3$.
Here $G$ is taken large also after $K$.

For smaller $sigma$ we need a scalar
estimate on disks. We begin with
$0<sigma<exp(-K H)$ and impose further
conditions on $K$ below. The case
$sigma>=exp(-H_0)$ in (3) always uses
the absent collar above.

#pagebreak()
= The stationary graph

At $i,j$ use the chart of page eight of #pl,
$
     R(u_i)=t^2, quad R(u_j)=t^(2)(c+z), quad X=t^2 b ,
$
where $b$ is a variable, $w^3=-A_j/A_i$,
$c=w^2$. After taking out $t$ from the
four active roots, their central values
are $1,1,w,w$. The exterior roots have
arbitrary agreeing signs at $t=0$.

Set $p=t V$. The equations $p_b=p_z=0$
determine a unique small stationary graph
$b(t),z(t)$ on an inverse polynomial disk
also for (5). Indeed at zero amplitude and
central parameters, the Hessian at the
origin has zero diagonal and off-diagonal
of modulus at least $1/P$ by the nonzero
odd strengths. Use the implicit estimates
of #pl, allowing the amplitude to vary in a
small inverse polynomial disk with $D_l$
fixed. The graphs and $p_*$, the stationary
value of $p$, are holomorphic with polynomial
bounds. At zero amplitude $b=p_*=0$ by
oddness in $X$, even for (5).

By the odd row of (4), every selected lift
at this quartet with $d<=2tau$ is on one
of the graphs for sufficiently large $F$.
Indeed $abs(t)^2$ is between $d/P$ and
$P d$ by agreement and the scale of $eta$.
Then $b$ is small and multiplication by
$t^3$ gives the cube root condition up
to $O(P(d^(3/2)+eta/tau_c+exp(-n^2)))$.
The three neighborhoods are separated
and the signs and chart are locally fixed,
as on page nineteen of #pt.

#pagebreak()
= Size of the scalar

Take $r_*=n^(-F_*)$ with fixed $F_*$ sufficiently
large after $F$. We need a constant $theta>0$
per chart, fixed under (5). Put
$
      cal(R)(t)=frac(t p'_(*) (t)-p_(*)(t),sigma theta).
$
It vanishes at solutions since $V=p/t$.
The estimates needed are
$
 sup_(abs(t)<=4r_*) abs(cal(R)(t))&<=P, \
 sup_(abs(t)<=r_* /2) abs(cal(R)(t))&>=exp(-P).                quad (6)
$
The first holds throughout the input disks,
the second at the prescribed input. We can
choose the polynomial in the second bound
arbitrarily large in proving a contradiction.
Nonzero local parameters on this graph are
equivalent to the original coordinates.

Start with $theta=1$. The upper bound follows
by Cauchy estimates in the amplitude and in $t$.
At the prescribed input the value at amplitude
zero after division by $sigma$ uses just the
amplitude derivative of the potential, by
stationarity. Thus up to an error $O(P sigma)$
the scalar is
$
   2 t^2 frac(dif,dif t) sum_l frac(D_l,r_l),
          quad sum_l frac(A_l,r_l^3)=0, quad r_l^2=R(u_l) .    quad (7)
$
Here $r_l$ denotes one agreeing root at $X=0$,
and the odd equation in (7) is the remaining
transverse equation at zero amplitude.

If $w$ is nonreal, $abs(D_i+D_j/w)>=1/P$
since the $D_l$ are real and $abs(D_i)>=2/3$.
This is the pole coefficient in (7) before
taking the derivative. It proves (6).
We now consider the real ratio.

#pagebreak()
= Coordinates for a real ratio

Put $B=1-2Y$ and
$
  hat(R)(x)=1+B x+D x^2, quad M(x)=frac(hat(R)(x),D).
$
At the contact $D=u_i u_j!=0$. Use $T_*=frac(r_i x_i,sqrt(D))$ as a local parameter on (7), choosing
the square root positive at the contact.
It has an analytic inverse on a disk of
inverse polynomial radius mapped inside
$abs(t)<r_* /2$ by its nonzero derivative and
the polynomial estimates. Write $v=T_*$ below.
Use
$
  U=v^2, quad L_l=(x_l-x_i)(x_l-x_j), quad
             alpha_l=frac(x_l-x_i,x_j-x_i).
$
Include subscript zero for evaluation at $x_0=0$.
With $M(x_j)=U(1+z_0)$ and $W=U z_0$,
$
     S_l^2=M(x_l)=L_l+U+alpha_l W, quad
          S_i=v, quad S_j=-epsilon_j epsilon_i v sqrt(1+z_0)
$
using $S_l=frac(r_l x_l,sqrt(D))$. This follows
by linear interpolation of $M(x)-(x-x_i)(x-x_j)$.
The square root of $1+z_0$ starts at one,
and $S_0=sqrt(M(0))$ starts positive.

On the arc the two quantities in (7) use
$
        sum_l frac(epsilon_l,S_l^3)=0, quad
        sum_l frac(D_l,r_l)=S_0 sum_l frac(mu_l epsilon_l,S_l).
$
Both sums run from one to $m$. The absolute
value of the derivative test in (7) changes
by at most polynomial factors in switching
to $v^2 dif/dif v$, also in the reverse direction.

#pagebreak()
= A consequence of smallness

Suppose the lower bound of (6) fails with a
sufficiently large power. By (7), on a fixed
inverse polynomial disk after decreasing the
radius,
$
 abs(v^2 frac(dif,dif v)(S_0 sum_l frac(mu_l epsilon_l,S_l)))
                                     <=P exp(-K H).
$
Consequently $abs(mu_j-mu_i)<=P exp(-K H)$
by the pole term. Replace $mu_j$ by $mu=mu_i$.
The resulting sum including $S_0$ is within
$P exp(-K H)$ of a constant $C_*$ on a smaller
disk. This follows by the derivative bound
on a circle after removing the pole, or by
Cauchy estimates of the Laurent coefficients.

With $l$ in the sums below excluding $0,i,j$
put
$
   H_(*)(U,W)&=sum_l frac(epsilon_l,S_l^3), \
   J(U,W)&=sum_l frac(mu_l epsilon_l,S_l)-frac(C_*,S_0).
$
These are analytic on inverse polynomial
polydisks, using the chosen exterior signs.
With
$
 y=frac(v^3,epsilon_i) H_(*)(U,W), quad
     z_0=(1+y)^(-2/3)-1, quad
          f(y)=frac((1+y)^(1/3)-1,y),
$
where $f(0)=1/3$, the odd equation gives the
stated $z_0$. The estimate on the second sum gives
$
 E(v)=J(U,W)-mu U H_(*)(U,W) f(y), quad
                       abs(E(v))<=P exp(-K H).               quad (8)
$
At zero $C_*$ may be taken as
$S_0 sum_l mu_l epsilon_l/S_l$ over the exterior
labels since the active difference tends to
zero. Hence $abs(C_*)<=C h^(-1) log n$ by summing
the reciprocal distances to the nearer active
node, with an absolute $C$.

#pagebreak()
= A shell of one sign

Use $H_(a)(U)=H_(*)(U,0)$. In the real ratio
chart the exterior signs in $H_a$ have
two phases. Labels outside the closed interval
between $x_i,x_j$ give real terms and those
inside give purely imaginary terms at real
$U$ near zero. Collect equal $L_l$ within
each part. If every group cancels we call
this a matching chart. Otherwise we claim
on any sufficiently small fixed inverse
polynomial disk
$
                        sup abs(H_a)>=exp(-C H_0),            quad (9)
$
where $C$ depends on the radius exponent.

Put $b=abs(i-j)$ in this shell calculation.
Outside the interval the distinct values of
$L_l$ have the form $h^2 k(b+k)$ with
$1<=k<=m$. In the interior they are
$-h^2 k(b-k)$ with $1<=k<=b/2$. The
coefficient multiplying $abs(L_l)^(-3/2)$ in
either phase, after removing the fixed phase,
is zero, $plus.minus 1$ or $plus.minus 2$.

Choose a part with a nonzero group and
the smallest such $k=k_0$. For each shell
write $lambda_k=1/abs(L_l)$. We can make
an affine change $z_k$ of $lambda_k$ so
$z_(k_0)=1$, and on later shells
$
            0<=z_k<1, quad 1-z_k>=(k-k_0)/m .
$
Outside take $z_k=lambda_k/lambda_(k_0)$.
Inside put $lambda_*=4/(h b)^2$ and use
$
               z_k=frac(lambda_k-lambda_*,
                                      lambda_(k_0)-lambda_*)
$
if $k_0<b/2$. This works since the ratio
is at most $((b/2-k)/(b/2-k_0))^2$.
If $k_0=b/2$ just take $z_k=1$.

#pagebreak()
= Recovering a moment

The coefficients of these affine changes
are at most $P$, including in the interior
by the half-integer spacing from $b/2$.
Use the polynomial
$
     P_(p)(z)=frac(1-T_p (2z-1),2 p^2 (1-z)), quad P_(p)(1)=1
$
where $T_p$ is the Chebyshev polynomial of
the first kind. On $[0,1)$ its modulus is
at most $1/(p^(2)(1-z))$.

Take $p=ceil(4 sqrt(m))$. Weight the collected
coefficients including $abs(L_l)^(-3/2)$ by
$P_p (z_k)^2$. The sum in modulus is at
least half the leading modulus since
$
                2 sum_(s>=1) frac(m^2,p^4 s^2)<1/2 .
$
This polynomial has degree $O(sqrt(n))$ in
$1/L_l$. Its sum of absolute coefficients
is $exp(O(H_0))$ by the Chebyshev recurrence,
division by $1-z$ and the affine change.
The moments in $1/L_l$ are Taylor coefficients
of $H_a$ up to binomial factors of modulus at
least one and taking the real or imaginary
part. The leading modulus is bounded below
since $abs(L_l)<=1$. This proves (9) by
Cauchy's coefficient estimate, including the
cost of an inverse polynomial radius.

In a matching chart, cancellation in the
first part forces the two outside lists to
have equal lengths. Cancellation in the
interior excludes a single middle level.
Thus $m$ is even, $i+j=m+1$ and all
partners are $l,m+1-l$. The chosen root
signs cancel the odd equation on the
entire line $W=0$.

#pagebreak()
= Dividing the odd part

Suppose (9) holds. In (8) replace $v^3/epsilon_i$
in the equation for $y$ by an independent
variable $s$, keeping $U$ fixed and using
$W=U((1+y)^(-2/3)-1)$. The equation
$y=s H_(*)(U,W)$ gives
$
                    y=s H_(a)(U) times (1+O(P s)).
$
Indeed write $H_(*)(U,W)=H_(a)(U)+W H_(b)(U,W)$.
The coefficient of $y$ after moving the
second term to the left is a unit near one.
All functions are holomorphic and bounded by
$P$ on fixed inverse polynomial disks by
the implicit equation.

Thus the constant term in $s$ of $E$ is
$
           E_(0)(U)=J(U,0)-frac(mu U H_(a)(U),3) .
$
The difference $E-E_0$ is divisible by
$U s H_(a)(U)$ with holomorphic quotient bounded
by $P$. Its coefficient of $s$ before division
is $-frac(2U H_(a)(U) B_(*)(U),3)$ with
$
 B_* = J_W (U,0)-frac(mu U,3) (H_*)_W (U,0)
                         -frac(mu,6) H_a (U).
$
This uses $f'(0)=-1/9$. On putting back
$s=v^3/epsilon_i$, the even part in $v$ is
$E_(0)(U)+O(P U^4)$ and the odd part is
$
           -frac(2v^5,3 epsilon_i) H_(a)(U) B_(1)(U), quad
                       B_1=B_*+O(P U^3).
$
The estimates here denote holomorphic errors
with the indicated divisibility. In particular
we can use degree two in $B_*$ even if the
first several coefficients of $H_a$ vanish.

#pagebreak()
= Two coefficients of the potential

By (8) the product $H_a B_1$ is bounded by
$P exp(-K H)$ on an inverse polynomial disk,
dividing on its boundary. On half that disk
use a point supplied by (9). Since
$abs(H_a)<=P$, the mean of $log abs(H_a)$
on the circle is bounded below by $-C H_0$.
Indeed apply the Poisson inequality at the
point to $log(abs(H_a)/P)<=0$, with Poisson
kernel at least $1/3$. Thus the mean for
$log abs(B_1)$ is at most $-K H+C' H_0$.
Take $K$ sufficiently large. The upper
bound $P$ and the same Poisson inequality
give $abs(B_1)<=exp(-H_0)$ on half the disk.

Consequently the coefficients of $U^3$ in
$E_0$ and $U^2$ in $B_*$ have moduli at most
$P exp(-H_0)$ by Cauchy's estimates. Write
$e$ for such errors and
$
                     w_l=epsilon_l S_(l)(0)^(-7)
$
using the exterior signs. Dividing the two
coefficients by $-5/16,-15/16$ respectively
gives
$
  sum_l w_l (mu_l+2 mu)
                       &=C_* L_0^(-7/2)+e, \
  sum_l w_l ((mu_l+frac(4 mu,3))alpha_l+mu/3)
                       &=C_* alpha_0 L_0^(-7/2)+e .
$
Here the Taylor powers have exponents
$-1/2,-3/2$ in $J,H_*$. Twice the second
minus the first gives
$
 sum_l w_l (mu_l+frac(4 mu,3))(2alpha_l-1)
                    = C_* (2alpha_0-1)L_0^(-7/2)+e .         quad (10)
$

#pagebreak()
= The nearest exterior terms

Take the real part on the labels outside
the interval. More precisely the inside
terms are purely imaginary, the outside
ones real. Use the first sum on the last
page and (10). If any outside labels occur,
the shell $k=1$ has one or two terms of
modulus
$
           W_1=(h^2 (b+1))^(-7/2), quad b=abs(i-j),
$
in $w_l$. In (10) the nearest additional
factor has modulus $1+2/b$. The right
sides are negligible relative to $W_1$,
since they cost $O(h^(-2) log n)$ while
$h<=1/(m-1)$.

Per nonempty outside list, the sum of
the later absolute weights relative to
the nearest is below $0.13$ in both tests.
Indeed
$
     frac(b+2k,b+2)<= (frac(b+k,b+1))^2 quad (k>=1),
$
so the tail is bounded by
$sum_(k>=2) k^(-7/2)<0.13$ by summing to
five and integrating from five. Since
$abs(mu_l)<=abs(mu)$, the coefficients
$mu_l+2 mu$ have the sign of $mu$ and
modulus between $abs(mu)$ and $3 abs(mu)$.
The first sum forces two nearest terms
with opposite signs in $w_l$.

Then the nearest signs in $w_l (2alpha_l-1)$
are equal. The coefficients $mu_l+frac(4 mu,3)$
have moduli between $abs(mu)/3$ and
$frac(7 abs(mu),3)$ and again the same sign.
This contradicts (10), since $7 dot 0.13<1$.

#pagebreak()
= If there are no outside labels

Now $b=m-1$ tends to infinity. Use the
imaginary parts instead. At $k=1$ there
are two terms, with opposite signs in
$2alpha_l-1$ and common modulus $1-2/b$
there. Use $b-1$ in place of $b+1$ in
$W_1$. The right sides are still negligible.

The relative tail per half interval is
at most
$
       sum_(2<=k<=b/2) (frac(b-1,k(b-k)))^(7/2)
                          arrow.r sum_(k>=2) k^(-7/2).
$
Indeed each term is at most $(2/k)^(7/2)$
and the extra factors in (10) only decrease
the tail in this comparison. We can count
a middle term twice for this upper bound.
Thus the proof on the last page gives the
same contradiction for large $n$.

This proves (6) with $theta=1$ at every
contact with $i$ except for matching charts
with real ratio. In particular no exception
remains for odd $m$.

To check the role of $K$ in this argument,
the exponents $F,F_*$ and those for smaller
disks in (7) through (9) can be fixed using
only polynomial bounds on the nodes,
strengths, their indicated inverses, and
the derivatives and inverses at the centers.
They are independent of $K,F_c,G$. Thus
the cost in (9) can precede the choice of
$K$, even for the shorter estimate (3).

#pagebreak()
= A matching chart

For the rest of the scalar proof suppose
all groups cancel as on page eleven. Use
the monic coordinates of page six. Write
$
  U=t^2, quad Z_*=t^2 z, quad
      R(u_l)=rho_l (U)+gamma_l Z_* , quad
       gamma_l=frac(u_l-u_i,u_j-u_i),
$
where $rho_l$ is the evaluation on the
line $R(u_j)=c R(u_i)$. Use $s$ for one
representative from each matched pair and
$s'$ for the partner, including $s=i,i'=j$.
Put
$
   nu_s=abs(A_(s')/A_s)^(2/3), quad
               e_s=sgn(-A_(s')/A_s), \
             r_s^2=rho_s, quad r_(s')=e_s sqrt(nu_s) r_s .
$
Here $sgn$ denotes the real sign. Indeed
$rho_(s')=nu_s rho_s$ by reflection in the
inverse coordinate, and the root signs are
just the cancellations. Both $r_s$ and
$r_(s')$ are common roots within levels at
$X=Z_*=0$. In particular $r_i=t$.

Use
$
  d_* = max_s abs(D_(s')+e_s sqrt(nu_s)D_s), quad
                      theta=max(d_*,sigma^2).
$
This is the scale of page fourteen of #pl
with zero error in the line. When
$sigma<=exp(-n^M)$ for sufficiently large
$M$, pages fourteen through twenty-seven
there already prove (6). The upper estimate
uses the common variations and accepts the
additive factor $sigma^3$ in (5) since
$sigma^2<=theta$. Relabeling the levels in
increasing $u_l$ if needed does not alter
this chart calculation.

#pagebreak()
= What needs continuation

For $H=H_1$ we prove the matching estimate
for every $sigma<=exp(-K H_1)$ with sufficiently
large $K$. Take the central inputs first.
On the matching line define
$
  m_s&=gamma_s-gamma_(s')/nu_s, quad
          j_s=u_s-u_(s')/nu_s^2, \
  L_*&=-3 sum_s A_s m_s r_s^(-5), quad
          g=-sum_s D_s m_s r_s^(-3), \
  K_*&=5 sum_s A_s j_s r_s^(-7), quad
          N_*=3 sum_s D_s j_s r_s^(-5).
$
These are the four functions of (8) of
#pl, page fifteen. Each $abs(m_s)>=1/P$.
Indeed the slopes $b_s$ of $rho_s$ satisfy
$b_(s')=nu_s b_s$ and
$gamma_s b_(s')-gamma_(s') b_s=gamma_s-gamma_(s')$.
At zero amplitude and $X=Z_*=0$ the potential
is stationary transversely. Its Hessian in
$X,Z_*$ has zero diagonal and off-diagonal
$L_*$, by differentiating or by that page.

If (6) fails, the stationary value of
$V/(sigma theta)$ is very nearly constant
on a small disk in $U$ by its derivative.
We will retain this estimate on changing
up to four of the signs of the $r_s$. A
change of one such sign includes its partner.
After this step the quartic calculation
in #pl applies directly. In particular the
error in expanding the potential to third
order will not have to survive continuation.
We must avoid very small $L_*$ along the way.

#pagebreak()
= Normalizing the poles

Write $c_0=(x_1+x_m)/2$, $b_0=m h$. On
the line use the variable $y$ given by
$
 hat(R)(x)&=frac((x-c_0)^2-b_0^2 y,c_0^2-b_0^2 y), \
 rho_s &= frac(b_0^2 (a_s-y),x_s^(2)(c_0^2-b_0^2 y)),
             quad a_s=frac((x_s-c_0)^2,b_0^2).
$
Indeed equality at $x_i,x_j$ in $hat(R)$
means reflection symmetry, and $hat(R)(0)=1$.
This is an invertible fractional linear
change from $U=rho_i$, with polynomial
bounds for the change and its local inverse
on the regions used below. The $a_s$ in
increasing order are
$
               ((k-1/2)/m)^2, quad 1<=k<=m/2 .
$
They have polynomial gaps, total span bounded
below and last gap comparable to $1/n$.

Start at $y=a_i+ii v_0$, $v_0=n^(-J)$
for sufficiently large fixed $J$ after $F_*$.
We can take a disk of radius $v_0/100$ here,
on which $abs(t)<r_* /2$ with $abs(t)>=1/P$.
Go vertically to height one, horizontally
to the desired pole coordinate, vertically
down to height $v_0$ and once around that
pole on the circle of radius $v_0$. Return
on the reverse path. This flips just the
chosen sign since $c_0^2-b_0^2 y$ stays away
from zero. The same estimates hold for a
bounded number of such loops. Take the
starting signs by the chart on the disk
in $t$, using either determination there.

#pagebreak()
= An estimate on each disk

Along a vertical or horizontal segment
take disks centered at $z=u_*+ii v$
of radius $v/100$. On the small circles
use radius $v_0/100$. We claim that on every
such disk $B$, on every branch,
$
     sup_B abs(L_*)>=exp(-C H_1), quad
                        sup_(16 B) abs(L_*)<=P .             quad (11)
$
The upper bound follows by distances. On
the small circles even the lower bound
$1/P$ holds throughout the enlarged disk
by dominance of the one pole for large $J$.
This includes the base disk.

For the other disks remove the common
factor in $L_*$ from page eighteen. We have
to bound the supremum of
$
              f(y)=sum_s c_s (a_s-y)^(-5/2), quad
                       1/P<=abs(c_s)<=P.
$
Indeed $b_0$ and its inverse have polynomial
bounds. Set
$
                w_s=frac(a_s-overline(z),a_s-z),
                         quad abs(w_s)=1 .
$
A polynomial in $w_s$ will isolate one
term of $f$. We need degree $O(H_1)$,
sum of absolute coefficients $exp(O(H_1))$
and value at some $w_s$ of modulus at
least one, with values at all other points
of modulus at most $n^(-C_1)$ for any
prescribed fixed large $C_1$. We give two
constructions and take the smaller degree.
The estimates use $s_0=u_*+v>0$.

#pagebreak()
= Using a gap of the arc

The map from real $a$ to
$(a-overline(z))/(a-z)$ traverses a circle
with absolute angular speed
$
                       frac(2v,(a-u_*)^2+v^2) .
$
Let $Gamma$ be the length of the missing
arc from sampling the interval between
the extreme $a_s$. Let $Delta$ be the
length traversed in its final spacing,
from the penultimate to the largest $a_s$.
We have
$
  Gamma &>=c_1 v/s_0, quad 2pi-Gamma>=c_1, \
  Delta &>=c_1 v/n, quad 2pi-Delta>=c_1
$
for a fixed $c_1>0$. For the first bound
integrate the speed over $[-2s_0,-s_0]$.
The sampled arc has length bounded below
since the span is bounded below and $u_*$
lies in that interval with $v<=1$. For
$Delta$ use the last gap. On vertical
segments $u_*$ is one of the pole coordinates
so $Delta<=pi$, and at height one the
upper bound is immediate.

Omit the last sample. Rotate so the midpoint
of the new missing arc has angle zero.
All retained real parts are at most
$k_0=cos((Gamma+Delta)/2)$. The omitted
point has real part exceeding this by
$
                  2 sin(Gamma/2) sin(Delta/2)
                           >=c_2 v^2/(n s_0).
$
Use $T_p (1+re w-k_0)$ on the rotated points.
On the retained ones its modulus is at most
one. By the hyperbolic cosine formula at the
last point the value is at least $n^(C_1)$
for $p=ceil(C_2 sqrt(n s_0)(log n)/v)$
with $C_2$ sufficiently large.

#pagebreak()
= Using the local spacing

In the preceding construction use
$re w=(w+1/w)/2$, multiply by $w^p$, undo
the rotation and divide by the value at
the omitted sample. This gives a polynomial
of degree at most $2p$ and coefficient sum
at most $exp(O(p))$ by the recurrence.

For the second construction choose a pole
coordinate $a_s$ with
$
         a_s>=c_3 s_0, quad abs(a_s-u_*)<=C_3 v.
$
If $v<=u_*$ on a vertical segment use the
center coordinate $u_*$. Otherwise choose
a sample comparable to $v$. This exists by
the displayed grid on page eighteen since
$v$ is at least the smallest sample, $v<=1$
and successive ratios are bounded.
The gap from $a_s$ to all other samples
is at least $c_4 sqrt(s_0)/n$ by the grid.
Thus for all other $a_l$,
$
 abs(w_l-w_s)=frac(2 v abs(a_l-a_s),
                         abs(a_l-z) abs(a_s-z))
             >=c_5 min(1,frac(sqrt(s_0),n v)).
$
Use
$
    (frac(1,b) sum_(k=0)^(b-1) (w/w_s)^k)^p
$
with $b=ceil(C_4 (1+n v/sqrt(s_0)))$.
Each unwanted average has modulus at most
$1/2$ by the geometric sum for large $C_4$.
Take $p=ceil(C_5 log n)$ for the desired
suppression. The polynomial has coefficient
sum one.

Since $(sqrt(n s_0)/v)(n v/sqrt(s_0))=n^(3/2)$,
one of the two constructions meets both
bounds on page nineteen.

#pagebreak()
= Derivatives and holes

Call the resulting polynomial $P_0$. The
quantity
$
        sum_s c_s (a_s-z)^(-5/2) P_(0)(w_s)
$
has modulus at least $1/P$ by taking $C_1$
large enough. Substituting
$w_s=1+2 ii v/(a_s-z)$ expresses this as a
combination of
$
                       frac(v^k f^((k)) (z),k!)
$
with coefficient sum $exp(O(H_1))$. Indeed
the Taylor factors for the power $-5/2$
have modulus at least one. By Cauchy's
inequality each term is bounded by
$100^k sup_B abs(f)$, proving (11).

Put $H_*=C_6 H_1$ for a sufficiently large
fixed $C_6$. In each $B$ we then have
$
      abs(L_*)>=exp(-A_0 H_*) quad
             "on at least half the area"                     quad (12)
$
for a fixed $A_0$. To verify this, take
$P>=1$ bounding $abs(L_*)$ on $16 B$.
Some point in $B$ has
$log(P/abs(L_*))<=H_*$ by (11).
This nonnegative superharmonic function
has integral over $B$ at most $4 H_*$ times
the area of $B$ by averaging on the disk
of twice the radius about that point.
This proves (12).

Use $A_1$ sufficiently large after $A_0$.
On each $16 B$ remove the set
$
                        abs(L_*)<=exp(-A_1 H_*).
$
We will continue holomorphic expressions
on the remaining open sets. No lower bound
on the width of a path through these sets
will be needed.

#pagebreak()
= The exact value on these open sets

In the variables $X,Z_*$ solve the stationary
equations for $V$ near zero, with the fixed
signs of the matching line. At amplitude
zero use the central solution $(0,0)$.
The inverse Hessian is bounded by
$exp(A_1 H_*)$ off the removed sets. On the
enlarged disks all radicals on the line are
between $1/P$ and $P$ in modulus, so near
the line the potential has polynomial bounds
on inverse polynomial disks.

Consequently the stationary graph is unique
in a ball of radius $exp(-C_7 H_*)$ and
holomorphic for amplitudes of modulus below
$exp(-C_8 H_*)$. Indeed choose $C_7$ large
after $A_1$ to make the first derivative
of the stationary equations differ from the
central Hessian by less than half the reciprocal
inverse norm, using polynomial derivative
bounds. Take $C_8$ larger to keep the Newton
map with that fixed Hessian inside the ball.
These solutions agree on overlaps with the
same signs by uniqueness. The construction
does not need a connectivity assumption.
Take $K$ sufficiently large after these bounds.

For the stationary value $V_*$ at the given
amplitude we have
$
                 abs(frac(V_*,sigma theta))<=exp(C_9 H_*).
$
Indeed $V_*$ is odd in the amplitude by
simultaneously reversing $X$ and the amplitude.
Its first coefficient is the even-strength
potential at $X=Z_*=0$, hence of size at most
$P d_*$ by pairing. The rest is at most
$exp(O(H_*)) sigma^3$ by Cauchy's estimates.
These statements hold on the open sets of
page twenty-two, with central strengths.

#pagebreak()
= Transferring smallness

Use a chain of $O(log n)$ disks along the
loops, with successive centers at most a
quarter radius apart and radii changing by
at most a factor $5/4$. This follows by
geometric progression on the vertical
segments, and boundedly many disks on each
horizontal segment or small circle.

For clarity let $f$ be holomorphic locally
on the open sets of page twenty-two, agreeing
on successive overlaps, with $log abs(f)<=B_*$
there. Suppose
$
            log abs(f)<=B_*-M_* quad (M_*>0)
$
on the part of one $B$ satisfying (12).
Then the same holds with $M_(*)/64$ on the
part of the next disk satisfying (12).
Indeed on the open part of $16 B$ put
$
   psi=frac(log(P/abs(L_*)), A_1 H_*), quad
   g=max(-1,frac(log abs(f)-B_*,M_*)-psi).
$
Use $P$ from page twenty-two. The function
$psi$ is nonnegative and harmonic here,
and at least one on the boundary of the
removed set within $16B$. Thus $g$ extends
by $-1$ across that set, nonpositive and
subharmonic. It equals $-1$ on at least
half of $B$. At any point of the next
disk its value is at most $-1/32$ by the
disk mean with radius four times the radius
of $B$. At points satisfying (12) in the
next disk $psi<=1/64$ for $A_1$ large,
proving the assertion.

In particular an initial gain $M_*$ loses
at most a polynomial factor after four
loops, including all the returns. This
comparison uses smallness on sets of area,
so near zeros of the transverse Hessian
need no individual detours.

#pagebreak()
= Applying the comparison

Suppose the second bound in (6) fails on
the matching chart with target $exp(-n^R)$.
At the base disk $abs(L_*)>=1/P$ and the
stationary value on page twenty-three agrees
with that of page six. Indeed $t$ is nonzero
there and bounded below in modulus by $1/P$.
Both implicit solutions start at zero
displacement and agree by uniqueness for
small complex amplitudes and hence at the
given one. This works with any signs reached
by the loops.

At the starting signs choose $C_*$ as
$V_(*)/sigma$ at the center. On the graph
$
     frac(dif,dif t) frac(V_*,sigma)=frac(theta cal(R)(t),t^2).
$
Thus $f=(V_(*)/sigma-C_*)/theta$ is bounded
by $P exp(-n^R)$ on the base disk. The
upper bound of page twenty-three applies
with a factor two everywhere in the chain.
Apply the comparison of page twenty-four
with $B_*=O(H_*)$ large enough. Taking $R$
sufficiently large after the fixed chain
constants gives on the same disk
$
       abs(frac(V_(*)/sigma-C_*,theta))<=exp(-n)               quad (13)
$
after any at most four changes of matched
signs. Every point of that disk satisfies
(12) for every choice. The constant $C_*$
is unchanged.

We detail the use of (13) to complete the
proof of the scalar estimate. All remaining
bounds on the base disk involve only fixed
polynomial costs. The disk contains a disk
in the $U$ coordinate of radius $1/P$, with
all estimates valid throughout it.

#pagebreak()
= Taking the expansion last

At the base disk put
$
    F_1=sum_s frac(2(D_(s')+e_s sqrt(nu_s) D_s),
                                           e_s sqrt(nu_s) r_s).
$
With the functions on page seventeen, (11)
of #pl gives for each of the signs
$
 frac(V_*,sigma)=F_1+
      sigma^2 (frac(g^2 N_*,L_*^2)-frac(g^3 K_*,L_*^3))
                     + O(P sigma^2 theta).
$
Its calculation is local where
$abs(L_*)>=1/P$, all $rho_s$ have polynomial
bounds and polynomial reciprocals, and the
line error is zero. In particular the error
allows $d_*$ of order one. It follows either
by that expansion or the argument on page
twenty-three with polynomial bounds that
$abs(C_*)<=P theta$.

Consequently on this disk the expression
$
  frac((F_1-C_*) L_*^3+sigma^2
                         (g^2 N_* L_*-g^3 K_*),theta)          quad (14)
$
is at most $P(exp(-n)+sigma^2)$ in modulus
on the signs of (13). This is smaller than
any fixed inverse power. This is precisely
(12) of #pl with $B_s=0$ there, already
estimated on the required sign choices.

We use pages nineteen through twenty-seven
of #pl. The expression has degree at most
four in the independent signs. Differences
of order through four give the same bound
up to $P$ on all its sign coefficients.
The quartic test there contradicts this
bound for the scale $theta$. We recall
the hypotheses of that test next.

#pagebreak()
= Checking the sign test

The labels of the test are the $m/2$
representatives. Their distinct poles in $U$
are separated by $1/P$ by the fractional linear
change on page eighteen. The slopes are
bounded above and below in modulus up to $P$
by the same formulas. The numbers $m_s$ are
bounded away from zero by $1/P$, and in fact
$
           j_s=u_s (1-(u_s/u_(s'))^3)
$
has modulus at least $1/P$ at every label.
Here $nu_s=(u_(s')/u_s)^2$. The active
representative satisfies $abs(D_i)>=2/3$. Thus we can go
directly to page twenty-two of #pl, without
the reduction using a large mismatch.
All the geometric estimates in the sign
calculation therefore apply. Its choices
of three separated test points avoiding
small differences use just a disk of inverse
polynomial radius as on page twenty-five.

Specifically the conclusion on page
twenty-seven of #pl makes both $sigma^2/theta$
and $d_* /theta$ smaller than $1/2$ for
sufficient precision in (14), impossible.
This proves the second estimate in (6)
for matching charts.

For the first estimate keep the variations
on common groups in (5), initially without
the additive terms. Pair cancellations at
zero amplitude persist and the mismatch
is still $O(d_*)$. On the annulus
$4r_*<=abs(t)<=8r_*$ the active term dominates
$L_*$ with polynomial bounds on the inverse.
Thus $abs(V_*)<=P sigma theta$ as on page
twenty-three, now with polynomial costs.
Individual changes in (5) add at most
$P sigma^3$ by the stationary graph bounds.
Apply the maximum principle to $p_*=t V_*$
and Cauchy's inequality to get (6), as in
#pl. This completes the matching estimate.

#pagebreak()
= Perturbing the grid

Here are details for the changes on page two.
Use $x_l,epsilon_l$ of the model to choose $i$
on page three, using the actual $D_l$. The
contact geometry and the absent collar use
the actual data. Use actual values in the
stationary charts, moving the central ratio
continuously with $A_j/A_i$, with the same
exterior signs. All node and strength margins
needed for those charts still hold with
polynomial costs.

For a nonmatching chart of the model use
$theta=1$. The proof of the lower bound for
the model used only polynomial bounds, the
odd strengths and levels there, and the
prescribed even parts. It is uniform for
these even parts. The scalar with this
normalization changes by at most
$P exp(-n^C)$ on the needed disks by the
implicit estimates. Indeed the graph is
analytic in the data on inverse polynomial
neighborhoods, using separate parameters
for the odd part and for the amplitude
times the fixed direction. At zero amplitude
the stationary value is still zero, so
Cauchy estimates give this comparison after
division by the amplitude as well.

For a model matching chart first take
$sigma<=exp(-n^M)$. Use page sixteen
directly with the error in the line allowed
as in #pl. In detail, the actual matching
has $B_s$ of that paper bounded by
$P exp(-n^C)$ since the model line is exact.
Signs of the partner ratios at the contact
are unchanged. The affine functions
$rho_s$ for representatives still have
separated real zeros and polynomial bounds
on slopes and their inverses. Use
$theta=max(d_*,sigma^2,max_s norm(B_s))$
in the actual data. The estimates of
pages fourteen through twenty-seven there
apply for large $M$ and then large $C$.

#pagebreak()
= The remaining comparisons

For a model matching chart with
$sigma>exp(-n^M)$ use the scale $theta$ of
the model. Since $theta>=sigma^2$, the
comparison on page twenty-eight now costs
at most
$
                         P exp(2 n^M-n^C).
$
This also holds in the upper estimate over
the disks (5), using the same parameters for
model and actual data. For the lower estimate
choose $C$ large after the power $R$ used
on page twenty-five. This proves (6) for
the stated errors, without having to divide
a geometric perturbation by an arbitrarily
small amplitude.

We next use the scalar estimates solely at
contacts containing $i$. Elsewhere the
argument uses a multiplier on the selected
lifts. For that argument return to using
$x_l=1/u_l$ of the actual levels, keeping
$b_0=m h$ from the model. Let
$
        r=sqrt((log n)/m), quad Delta_l=frac(x_l-x_i,b_0).
$
Call a level $l!=i$ near if $abs(Delta_l)<=r$,
and far otherwise. There are $O(sqrt(n log n))$
near levels, with
$
                   1/(2m)<=abs(Delta_l)<1
                      quad (l!=i).
$
These inequalities permit arbitrarily small
polynomial widths of the original grid.

Use fixed powers as on pages five through
seven, and also $tau_-=n^(-F')$ with $F'$
sufficiently large after $F_*$. We use the
multiplier down to $d=tau_-$ at contacts with
$i$ requiring (6), down to $tau$ when the
collar there is absent, and down to $tau_c$
at near contacts missing $i$. Take $F_c$
sufficiently large after $F'$.

#pagebreak()
= A multiplier

For each of the two roots $z$ of $hat(R)$
including multiplicity take
$
 y=frac(b_0,z-x_i), quad
     A(y)=1+frac(2r^2,1-r^2)(1-y^2) ,
$
using $y=0$ for an infinite root. For large
fixed $J_0$ to be specified put
$
 P_(0)(y)&=T_k (A(y))
            product_("near " l) (1-Delta_l^2 y^2)^8 , \
 B_* &= n^(-J_0) abs(P_(0)(y_1) P_(0)(y_2)), \
 k &= ceil(C_0 (log n)/r).
$
Take $C_0$ sufficiently large after $J_0$.
The product is symmetric and rational with
possible poles only at $hat(R)(x_i)=0$, by
substitution in the quadratic. On the
selected lifts $hat(R)(x_i)=x_i^2 R(u_i)$
is nonzero and has modulus at least
$c S d$ for some absolute $c>0$ since
$eta/tau_c$ is sufficiently small.

At physical lifts $abs(y)<=3/4$ for large $n$.
Indeed $D=X^2+Y^2+Z^2>0$ off the plane.
If the roots are real they are negative
since $hat(R)$ is positive on $[0,infinity)$.
For nonreal roots the real part is
$(Y-1/2)/D<=1/2$. Use $b_0<=m/(m-1)$ and
$x_i>=2-o(1)$. Hence $re A(y)>=1+c_1 r^2$.
Using the real zeros of $T_k$ and the
hyperbolic cosine formula gives modulus
at least $exp(c_2 k r)/2$. The near factors
together cost at most $O(sqrt(n log n) r^2)$ in
the logarithm by $abs(Delta_l)<=r$. Thus
$B_*>=1$ for the given choice of $C_0$.

#pagebreak()
= Bounds at the cuts

Use the increasing cycle of all signed
parameters, with its return edge, and put
$
               Y_0=product_(T arrow.r T')
                            abs((1+r_T/r_(T'))/2).
$
It is at least one at physical lifts. On
solutions $Y_0<=P max(1,d^(-2))$ as on page
eleven of #ms, using the four entering edges
at a small quartet and polynomial variation
bounds on the other labels.

At a quartet missing $i$ with $d<=2tau$ the
two roots are within $P d$ of the two active
$x_l$ by the gap and coefficient bounds.
The corresponding $y$ are within $P d$
of $1/Delta_l$. If both levels are far,
$1<=abs(1/Delta_l)<=1/r$. Thus each
reference value of $A$ lies in $[-1,1]$,
and each near factor has modulus at most
one there. Throughout $tau/2<=d<=2tau$
we have
$
                        B_*<=O(n^(-J_0)).
$
Indeed $A$ changes by $O(P tau)$ and its
two inverse Joukowski values have modulus
at most $1+O(P sqrt(tau))$ by the quadratic
formula. The near factors before powering
change by $O(P tau)$. Take $F$ large before
$J_0,C_0$ using $k<=n$ for large $n$.
Take $J_0$ large enough to make $B_* Y_0$
less than $1/4$ on this collar.

At a quartet missing $i$ with a near level
one of the near factors before powering
has modulus at most $P d$. All $y$ values
are polynomially bounded here, with powers
independent of $F_c,G$.

#pagebreak()
= Putting the scalar cutoff at the pole

On every region of use on page twenty-nine,
$
                         B_*<=exp(O(H_0)) .
$
Indeed $abs(hat(R)(x_i))>=S/P$ with the power
independent of $F_c,G$, by the cuts at level
$i$ and the exterior bound when another
quartet is small. The reciprocal roots are
therefore bounded by $P$. The degree bound
and Chebyshev recurrence give the estimate.
At a near contact missing $i$ the additional
factor $d^8$ on the previous page makes
$B_* Y_0$ less than $1/4$ near $tau_c$
by taking $F_c$ sufficiently large after
the previous bounds.


Take the inner test on selected lifts
$
                   (log(B_* Y_0)+1/4)_+
$
with value zero at zero product. Use it
down to $tau_c$ at near contacts missing
$i$, and down to $tau$ at all far contacts
missing $i$ or at an absent collar.
At remaining contacts with $i$ use it
down to $tau_-$ with the subtraction
$
                     C_1 H chi(abs(t)/r_*)
$
inside the positive part, with a smooth
nonnegative $chi$ equal to one up to one
and zero from two on. This is the cutoff
on page fifteen of #dr.

Indeed $F_*$ is large after $F$ so the
subtraction vanishes near $2tau$, and $F'$
is large after $F_*$ so $chi=1$ near $tau_-$
by the bounds on $abs(t)^2$ on page six.
Choose $C_1$ large for vanishing of the
test there. Extend by zero below all cuts
and off the selection in $u<=2eta$. This
is continuous by the preceding estimates
and local constancy of the quartet and signs.

#pagebreak()
= Gluing to the outside

Write $R_0=(product_T abs(Q(T)))^(1/n)$.
Use the outer test
$
             (log(exp(C_2 H) (abs(X)/R_0)^4 Y_0))_+
$
down to $d=exp(-C_3 H)$ and zero below.
Take $C_2$ large after $G$ and the upper
bound on $B_*$, then $C_3$ sufficiently large.
As on page sixteen of #dr, the product is
small on this last collar. Indeed at any
small quartet,
$
           u<=P d, quad R_0/S>=d^(4/n)/P
$
by reflection, interpolation and the exterior
bound. Thus the product inside the logarithm
is at most $exp(C_2 H) P d^(2-16/n)$ there.

Take the maximum with the inner test on
$u<=eta$. On $eta/2<=u<=2eta$ the outer test
dominates since $R_0<=O(S)$ and $B_*<=exp(O(H))$
where used. Thus there is no boundary error
from the scale $S$. The resulting weight is
at least $1/4$ on the physical lifts by the
two physical bounds and $Y_0>=1$ there.
It has the input independent majorant
$
    C_4 H bold(1)_(d>=exp(-C_4 H), Y_0>=exp(-C_4 H)) .         quad (15)
$
Indeed on the range of use all terms in
the positive logarithms have upper bounds
$exp(O(H))$ by the cuts, $R_0/S>=d$ and
the variation bound for $Y_0$.

On solution disks the only possible loss
of subharmonicity comes from the smooth
cutoff. All logarithms used are subharmonic
there, including the term $-log R_0$ since
all radicals are nonzero.

#pagebreak()
= The original and nearby inputs

At the original input (6) excludes any
solution curve on the graphs used for the
smooth cutoff, since a curve there would
force identical vanishing in $t$. On any
solution curve the weight is therefore
subharmonic. On the compact normalization
it extends across omitted points by (15)
and is constant. Some ratio of values of
$Q$ varies since the monic quartic is
determined projectively by five values.
A zero or pole forces $d$ to tend to zero,
so the weight must vanish. This proves
complex isolation on the specified positive
lifts, as on page eighteen of #dr.

At nearby inputs the negative Laplacian on
solution disks is bounded by a fixed multiple
of
$
                        H abs(dif t)^2/r_*^2
$
on $r_*<=abs(t)<=2r_*$ where
$Y_0>=exp(-C_4 H)$, on the indicated stationary
graphs. The assertion is in the measure
sense, by smooth differentiation and the
maximum rule as on page nineteen of #pp.

At most $exp(O(H))$ charts can contribute
over the whole input family. Indeed the
argument of page nineteen of #dr applies
with threshold $exp(-C_4 H)$. On the band
$1/d<=P$. Delete edges incident to the
active quartet, and edges with factor below
$1/n$, of which there are $O(1+frac(H,log n))$ by
polynomial variation bounds on any partial
product. Record those choices and initial
signs on the remaining paths. Moving the
exterior radicals to the exact quartet
center changes each retained factor by at
most $n^(-3)$ for large $F$ by the exterior
gaps. The product is still at least
$exp(-O(H))$.

#pagebreak()
= Counting signs and taking the mean

At that center all but $O(sqrt(n) log n)$
edges on the exterior paths have a choice of
relative sign with factor $O(1/sqrt(n))$ by
page twelve of #pr. Of these small choices
at most $O(1+frac(H,log n))$ can occur by the
product bound. For the remaining exceptional
edges we need the sharper count at $H_0$.
At a fixed center, the total variation of
the argument and the logarithm of the
modulus on the paths is $O(log n)$ by the
quartic factorization, as there. Thus the
number of exceptional edges is already
$O(sqrt(n) log n)=O(H)$ and we may list
one sign per such edge. For the edges with
small factors, and the deletions, listing
each location costs $O(log n)$. This proves
the claimed chart count including the
polynomial number of quartet choices.

Apply the trace submean argument on pages
twenty-two through twenty-five of #pp,
as in #dr. The additive columns of (5) make
the map onto strengths surjective, and we
use generic good centers arbitrarily near
zero where all lower bounds in (6) persist
with a factor two. In parameter lines from
such a center the free radius can be taken
$exp(-n^2)/2$ for directions of maximum norm
at most one. At fixed $t$ apply Jensen in
the line variable to the scalar, including
orders, then integrate over its band in $t$.
The correction to the submean costs $P$
per chart by (6) and the displayed Laplacian
bound. Indeed after rescaling the line to
unit radius the Jensen bound uses the
integral of $log(P/abs(cal(R)))$ at the center.
Its area mean costs $P$ by (6) and averaging
on a larger disk about a point of large
modulus. The radius rescaling has no cost
in this argument.

#pagebreak()
= The final average

Use independent uniform disks of radius
$exp(-n^2)/4$ about the good centers,
equivalently averaging the circular submeans
using a common random phase. Apply (2) of
#pr to (4), (5). The individual columns use
at most one radical and give rank three by
Vandermonde even with the factor $sigma^3$.
The common columns use at most four radicals.
For the multiplicative parameters about one
and additive parameters about zero the
precision input of that theorem can be
taken as $2 n^2$. All coefficient rescalings
are allowed.

The sum of the separate sign suprema for
(15) is $exp(O(H))$ by page twelve of #pr
with both threshold logarithms $O(H)$.
In fact the extra subset count there costs
at most $n^(O(1+frac(H,log n)))$. Thus the final
mean is at most $exp(O(H))$. Adding the
corrections for at most $exp(O(H))$ charts
gives the same bound at the good centers.

Letting these centers tend to zero uses
continuity of the weight and conservation
of number at the isolated physical lifts.
Apply this first to any finite list. With
the factor of two for the heights and the
cases set aside on page three this proves
(2) and (3).

The argument uses the exact inverse grid
and odd magnitudes in two distinct ways.
They give the one-sided shell comparison
and the distribution of poles for the
matched continuation. The error extension
uses much smaller changes than the ordinary
gaps. There is no corresponding conclusion
here for arbitrary odd magnitudes or for
arbitrary grids merely having comparable
spacings.

#pagebreak()
= Fractional linear images

The same proof applies to a wider class.
Keep the arithmetic $x_l$ and take real
coefficients with
$
  lambda(x)&=gamma x+delta, quad lambda_l=lambda(x_l), \
     u_l&=frac(alpha x_l+beta,lambda_l), quad
       A_l=frac(a epsilon_l,lambda_l^3).
$
Assume for some fixed $0<c<1$ that
$
     1<=lambda_l<=3, quad c<=u_l<=1, quad
       abs(Delta)>=n^(-A), quad Delta=alpha delta-beta gamma.
$
All other assumptions on page one remain
in force, with the definition of the levels
and odd strengths replaced by these formulas.

*Corollary.* The conclusions on pages one
and two hold, with constants also depending
on $c$. This includes the error extension
there, with the actual levels still at most
one. In particular one may take the $u_l$
themselves in arithmetic progression in
$[c,1]$, with inverse polynomial step and
constant $abs(A_l)$, increasing $A$ if
necessary.

To see the last assertion use $x_l=2+(l-1)/m$,
$lambda_l=1$ and the affine map onto the given
progression. Quartets satisfying (1) are
attainable for instance by taking
$u_l=c'+(l-1)n^(-B)$ with integer $B>=2$
and rational $c'$ of polynomial height in
a fixed interval inside $(c,1)$. Vary $c'$
over $n^6$ such points. The product of signed
sums of square roots is a polynomial of degree
at most eight, nonzero by the Vandermonde
expansion at infinity, for each unintended
quartet after cancellations. As on page two,
avoid the roots and clear denominators to get
a fixed inverse polynomial margin.

#pagebreak()
= The extra evaluation

The coefficients of the fractional linear
map are polynomially bounded by interpolation
at $x_1,x_m$. The gaps have inverse polynomial
bounds by the determinant. More precisely, for
$w_*=abs(u_m-u_1)$,
$
          frac(abs(u_l-u_i),w_*)
           =frac(abs(l-i),m-1) frac(lambda_1 lambda_m,
                                                  lambda_i lambda_l).
$
The $u_l$ are monotone. The initial estimates
on (4), the charts and (5) hold unchanged.
On page three use $mu_l=epsilon_l lambda_l D_l$,
so $1<=abs(mu_i)<=3$ and $abs(D_i)>=1/3$.
This last bound suffices throughout.

On page eight use
$
 hat(R)(x)=lambda(x)^2 R(frac(alpha x+beta,lambda(x))), quad
                M(x)=frac(hat(R)(x),E_*)
$
where $E_*$ is the leading quadratic coefficient.
At contact $E_*=Delta^2/(lambda_i lambda_j)>0$
by factoring the quadratic. Use
$S_l=frac(r_l lambda_l,sqrt(E_*))$ and $v=S_i$.
Use subscript zero for homogeneous evaluation
at $(-delta,gamma)$, giving
$
  S_0^2 &= frac(Delta^2,E_*)=L_0+gamma^2 U+alpha_0 W, \
  L_0&=lambda_i lambda_j, quad
           alpha_0=frac(-gamma lambda_i,x_j-x_i).
$
Indeed the homogeneous evaluation of $hat(R)$
is $Delta^2$ by monicity of $R$. Thus the
odd equation still gives the first sum on
page eight. The second becomes
$
       sum_l frac(D_l,r_l)=frac(S_0,abs(Delta))
                                sum_l frac(mu_l epsilon_l,S_l)
$
using $S_0$ positive at the contact. The fixed
factor and its inverse cost at most $P$.

#pagebreak()
= The change in the moments

Define $C_*$ using the sum with $S_0$ before
the fixed factor. Equations (8), (9) and the
division on page twelve hold as written,
including $abs(C_*)<=C h^(-1) log n$ by
$L_0<=9$. The first right side on page
thirteen now contains the factor $gamma^6$
on $C_*$. The second contains $gamma^4$,
so the right side in (10) is
$
           C_* gamma^4 (2alpha_0-gamma^2)L_0^(-7/2)+e .
$
This follows by using $gamma^2$ as the
coefficient of $U$ in $S_0^2$. Both right sides
are negligible in the shell comparisons.
Indeed $abs(gamma)<=2/((m-1)h)$, so
$abs(alpha_0)<=C/(m h^2)$. The displayed
contributions are $O(h^(-7)m^(-5) log n)$
or smaller, compared with nearest weight
at least $h^(-7)m^(-7/2)$. Thus the argument
through page fifteen applies.

In matching charts $nu_s=lambda_s^2/lambda_(s')^2$.
With the same $a_s,b_0,c_0$ as on page eighteen,
the formulas there become
$
 hat(R)(x)&=frac(Delta^2 ((x-c_0)^2-b_0^2 y),
                          lambda(c_0)^2-gamma^2 b_0^2 y), \
 rho_s&=frac(Delta^2 b_0^2 (a_s-y),
            lambda_s^2 (lambda(c_0)^2-gamma^2 b_0^2 y)).
$
Indeed evaluate at $(-delta,gamma)$ as on
the last page. If $gamma!=0$, the new
denominator vanishes only at
$
    y=(frac(lambda(c_0),gamma b_0))^2 >=(1-1/m)^2 ,
$
since $lambda(c_0)>=1+abs(gamma)(m-1)h/2$
and $abs(gamma)(m-1)h<=2$.

#pagebreak()
= The same continuation

Consequently the new denominator is bounded
away from zero on the disks of page nineteen.
The normalized factors and reciprocals in the
pole calculation have polynomial bounds. The
same proof gives (11) and transfers smallness
to the four sign changes, with the same cost.
At the return disk the calculation on pages
twenty-six and twenty-seven applies. In place
of the special formula for $j_s$ use page
twenty of #pl, which gives the required bound
on all but at most one $j_s$. Its assumptions
are the distinct levels with polynomial gaps,
the exact common line with ratios $nu_s$,
and the polynomial margins on the strengths
and levels already checked. These bounds also
suffice for the short estimate at very small
amplitude and the perturbation argument on
pages twenty-eight and twenty-nine.

It remains to check the physical separation
and multiplier. Work directly with the two
roots $z$ of $R$ and write $s=u_i$, using
actual levels. We have $s>=c/2$. By page six
of #ms, for both roots at physical positions
$
           y=1/(z-s), quad abs(y)<=C_(*)(c), quad
                               re y in [-1/s,1] ,
$
and for at least one the real part lies a
fixed positive distance from the endpoints
of that interval. The reciprocal roots are
symmetric as an unordered pair, with sum and
product having denominator $R(s)$, so at all
places of use $abs(y)<=P$ as on page thirty-two.
At a small quartet missing $i$ the two roots
of $R$ are within $P d$ of the two actual
levels. We give the two choices of aperture
depending on the actual $w_*$.

#pagebreak()
= Two apertures

If $w_* C_(*)(c)<=1/2$ use $w_* y$ in place
of $y$ on page thirty, and
$Delta_l=(u_l-u_i)/w_*$. These normalized
gaps have the same estimates needed on
pages twenty-nine through thirty-one, up
to fixed factors by page thirty-eight.
In particular there are $O(sqrt(n log n))$
near levels. The reciprocal roots scaled by
$w_*$ have modulus at most $1/2$ physically.
The rest of the proof on pages thirty through
thirty-six applies unchanged.

For larger $w_*$ take $Delta_l=u_l-u_i$ and
use the unscaled $y$. The number of near
levels with $abs(Delta_l)<=r$ is of the same
order at most since the spacing is now at
least a constant over $n$. Use $P_0$ and
$B_*$ on page thirty with
$
           A(y)=frac(2(y-b)^2-M^2-l_0^2,M^2-l_0^2),
                       quad M=3/r ,
$
where $b,l_0$ are the center and half length
of $[-1/s,1]$. At the far levels,
$l_0<=abs(1/Delta_l-b)<=M$, so the reference
values still give $abs(A)<=1$ and the near
factors have modulus at most one. At both
physical roots $re A<=-1$, with
$re A<=-1-c_1 r^2$ for one. Thus the
Chebyshev product grows by at least
$exp(c_2 k r)/2$. The cost of near factors
is still $O(sqrt(n log n) r^2)$ in the
logarithm by the fixed bound $C_(*)(c)$.
These are the estimates of pages seven
and eight of #ms. The two contact cuts,
scalar correction and mean bound now
apply as before. This proves the corollary.
