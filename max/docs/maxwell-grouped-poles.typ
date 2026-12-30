#set document(title: "A moment from small groups of positive poles")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.95pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let Re = math.op("Re")
#let ii = math.upright("i")
#let card = math.op("card")

= Positive residues in small groups

Consider a Cauchy transform with poles in the
complex unit disk. Suppose they fit in $m$
disks of small radius. Can we force a nonzero
moment at a cost depending on the number of
disks, even if there are many more poles?

For residues with positive real parts we
obtain an order bound linear in $m$ with
a squared logarithm. The small disks can meet,
the groups can have very different sizes and
the poles need not be simple in the list.
We need a restriction on $m$ in terms of
their radius. The estimates are on paper.

The difficulty with replacing a whole group
by one pole is that a moment may be smaller
than the error from the replacement. Instead
we use a logarithmic potential of the centers
to propagate smallness from outside. We find
one circle surrounding some poles and avoiding
zero on which this propagation is efficient
all around the circle.

Two choices of weights are involved. The
original residues give a lower bound by
integration on the circle. To find it, we
put unrelated probability weights on the
group centers by maximizing a truncated
logarithmic energy. A choice of scale from
the growth of this probability controls even
the loss from very close centers.

#pagebreak()
= The moment estimate

Fix $A>=1$ and $delta>0$. Write $ell=log(n+2)$.
Take at most $n$ complex points $a_i$ with
$
          max_i abs(a_i)=1/4, quad
                n^(-A)<=Re c_i<=abs(c_i)<=n^A .
$
There is an absolute $gamma>0$. Assume the
list is covered by $m>=1$ disks of radius
$n^(-delta)$ with
$
                          m<=n^(gamma delta).
$
By recentering and doubling the radius use
centers $x_j$ in the list, discarding empty
disks. We may and do include a point of
modulus $1/4$ among the centers by using it
for its own disk. Continue to use $m$ as
an upper bound on their number.

*Theorem.* For large $n$ with a sufficiently
large constant $C$ depending only on $A,delta$,
put $d=ceil(C m ell^2)$. Then
$
        max_(1<=k<=d) abs(sum_i c_i a_i^k)>=exp(-d) .        quad (1)
$
In particular $m=n^(o(1))$ always suffices
at fixed $delta$ for large $n$.

For example if the maximum modulus is
$R<=1$ with $R>=n^(-o(1))$, use
$a_i/(4R)$ and the result at $delta/2$,
including its hypothesis on $m$.
The corresponding lower bound is
$
              exp(-d) min(1,4R)^d .                          quad (2)
$
More generally it suffices to cover by disks
of radius $R n^(-delta)$ before scaling. We
can always work in the normalization above.

#pagebreak()
= A potential on the centers

Take $r=n^(-delta/4)$. Maximize
$
         sum_(i,j) w_i w_j log max(r,abs(x_i-x_j))
$
over all probability weights on the centers,
using compactness. Write $-H$ for the maximum
and $mu$ for a maximizing probability. Thus
$
                 log 2<=H<=log(1/r) .
$
The function
$
       U_r (z)=H+integral log max(r,abs(z-y)) dif mu(y)
$
is nonpositive at all centers and zero on
the support of $mu$. Indeed vary the maximizing
measure towards a unit mass at each center.
The one-sided derivative is twice the value
of $U_r$ there, and the average value over
$mu$ is zero.

We will use the harmonic function off the
centers
$
              U(z)=H+integral log abs(z-y) dif mu(y) .       quad (3)
$
On each disk $abs(z-x_i)<=r^2$,
$
                            U(z)<=r .                       quad (4)
$
Indeed $U<=U_r$ and the truncated logarithm
is $1/r$ Lipschitz. Values of $-infinity$ at
an atom are permitted in (4). On $abs(z)=1$
we have $U(z)<=2H$ by the normalization.
Both bounds hold with no assumptions on
spacing.

For our use we need $U$ to be *positive*
away from the disks, on a contour which
retains a nonzero residue. Next we find
a point to enclose.

#pagebreak()
= Starting away from zero

Put $a=mu {y:abs(y)>=1/32}$. We have
$
                      a>=c_delta H/ell .                    quad (5)
$
Indeed take a center of modulus $1/4$ in
the inequality for $U_r$. Its distance to
the inner part is at least $7/32$. Thus
$
                  H<=log(32/7)+a log(1/r).
$
If $a>=1/10$ use $H<=log(1/r)$ directly.
Otherwise two independent samples are
both in the inner part with probability
at least $0.81$, giving
$
                 H>=0.81 log 16>log(32/7) .
$
Here $r<1/16$ for large $n$, so every inner
pair has truncated distance at most $1/16$.
This proves (5) in both cases.

Choose an atom $p$ with $abs(p)>=1/32$ and
$
                mu {p}>=c_delta frac(H,m ell) .             quad (6)
$
It is an actual member of the original list.
In particular $U_r (p)=0$. Write
$
                F(t)=mu {y:abs(y-p)<=t} .
$
We claim there is a circle centered at $p$,
excluding zero and staying outside all the
closed disks in (4), with
$
                     U(z)>=c_delta frac(H,m ell)            quad (7)
$
at every point of the circle. The key is
to control the contribution in (3) of
centers in the same range of distances as
the radius we choose.

#pagebreak()
= A scale with slow growth

Fix a large absolute number $B>=10$. Then
choose $0<alpha<=1/2$ so small that
$(4B)^alpha<=2$, and take
$
                        gamma=alpha/64 .
$
Maximize $frac(F(t),t^alpha)$ over $t>=n^(-delta/8)$.
A maximum exists by the use of closed balls
and the finite support. At a maximizing $t$,
$
     n^(-delta/8)<=t<n^(-delta/16), \
       F(s)<=F(t)(s/t)^alpha quad (s>=t).                    quad (8)
$
Indeed at the starting radius the quotient
is at least
$
               c_delta frac(n^(delta alpha/8),m ell)
$
by (6). This exceeds $n^(delta alpha/16)$
for large $n$ by the bound on $m$. This
proves (8).

We now seek the circle at a radius $s$
in $[B t,2B t]$. For $abs(z-p)=s$, subtract
$U_r (p)=0$ in (3), obtaining
$
 U(z)=integral log frac(abs(z-y),max(r,abs(p-y))) dif mu(y).
$
On the inner part $abs(y-p)<=t$ the contribution
is at least
$
                         F(t) log(B-1) ,
$
since $t>=r$. We show that for many radii
the negative contribution of the entire
complement costs at most $C F(t)$, with an
absolute constant independent of $B$.

#pagebreak()
= The whole circle

Write $d_y=abs(y-p)$. For $t<d_y<=4 B t$
the negative log contribution per unit mass
is at most
$
                     log^+ frac(d_y,abs(s-d_y))
$
simultaneously for every point on the circle.
The mean in $s$ on $[B t,2B t]$ is bounded
by an absolute constant by scaling by $B t$
and integrating the logarithmic singularity.
Thus for at least half of these radii the
total of these losses is at most
$
                         C F(4B t)<=2 C F(t)
$
by (8).

For $d_y>4 B t$ the loss per unit mass is at
most $C B t/d_y$, since $s/d_y<=1/2$. Uniformly
in the possible radii the loss here is bounded
by
$
 C sum_(j>=0) 2^(-j) F(2^(j+1) 4 B t)
       <= C' F(t) sum_(j>=0) 2^(-j/2) .
$
Use (8) and the two bounds on $alpha$. Thus
taking $B$ sufficiently large before fixing
$alpha$ makes $U>=F(t)$ on each of the good
circles.

Discard also radii within $2r^2$ of any
$abs(x_j-p)$. This costs length at most
$4m r^2=o(t)$ by the bounds on $m,t$. Choose
a remaining circle. It excludes zero since
$2B t=o(1)$, lies inside the unit disk and
satisfies (7) by (6). Every pole lies inside
one of the disks in (4). The contour misses
all those disks and includes $p$ in its interior.

#pagebreak()
= Propagating the exterior bound

Consider
$
  T(z)=sum_i c_i lr((frac(1,z-a_i)-frac(1,z))) .
$
If (1) fails then on $abs(z)=1$,
$
             abs(T(z))<=d e^(-d)+C' n^(A+1) 4^(-d)
                                     <=e^(-d/2) .
$
Indeed expand at infinity. The coefficient
of $z^(-k-1)$ for $k>=1$ is the moment of
order $k$. Use the geometric tail beyond
$d$ and $d>=C ell^2$.

Work in the open unit disk with all the
closed disks in (4) removed. The function
$z T(z)$ is holomorphic here and bounded
by $n^(C_1)$ through the boundary, since
the poles $a_i$ are within $2 n^(-delta)$
of a center, well inside the removed disks.
The factor $z$ cancels the possible pole at
zero. The subharmonic function
$
                log abs(z T(z))+frac(d,4H) U(z)
$
is at most zero on the outer boundary and
at most $C_1 log n+d r/(4H)$ on the rest.
The latter extra term is $o(1)$ since
$m<=n^(gamma delta)$. By the maximum principle
the same upper bound holds throughout, with
no connectedness requirement.

On the chosen circle $abs(z)>=1/64$ for
large $n$. By (7) this gives
$
               log abs(T(z))<= C_2 ell-c_delta frac(d,m ell) .
$
Here $C_2$ can be fixed independently of the
constant $C$ in $d$.

#pagebreak()
= Finishing the moment estimate

Choose $C$ large enough that the last bound
is at most $-(A+2) ell$. But
$
  Re lr((frac(1,2 pi ii) integral T(z) dif z))>= n^(-A)
$
on integrating counterclockwise around this
circle. Indeed the pole at zero is outside,
the center $p$ is a pole location on the
original list and all residues included have
positive real part. This contradicts the
upper bound by the length of the circle and
proves the theorem.

The argument allows an immediate variant.
We need the lower bound on real parts only
for the *sum* associated to each covering
disk after assigning each label to one disk
that contains it. Use one assigned label as
center in each nonempty group and use the
group containing the extreme point for its
center of modulus $1/4$. In fact the circle
in (7) contains or misses the whole assigned
group, and the group whose center is $p$
is included. Keep the individual upper bound
in modulus. This variant permits cancellations
inside a group.

The exponent restriction on $m$ was used in
the scale choice and the size of the deleted
intervals. The bound does not claim a moment
of sublinear order for arbitrary $n$ ungrouped
points. For example, taking $n$ equally
spaced poles on the circle of radius $1/4$
with equal positive residues would make all
the indicated moments through order $n-1$
vanish.
