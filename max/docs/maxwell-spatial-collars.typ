#set document(title: "A logarithmic loss for thin triangles and near circles")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let sph = link("maxwell-sphere-collars.typ")[sphere estimate]
#let lg = link("maxwell-logarithmic-contacts.typ")[four-site argument]
#let ct = link("maxwell-contact-transfers.typ")[ordering argument]
#let dc = $dif dif^c$
#let card = math.op("card")
#let ii = math.upright("i")

= Thin triangles and near circles

Take $n>=3$ distinct sites in the real unit ball in
three dimensions and any nonzero signed strengths.
Assume no three sites collinear and no four concyclic.
Coplanar sites are allowed. Count *all* equilibria
off the sites, including singular ones.

For example, suppose the strengths after normalization
and the site gaps have inverse polynomial lower bounds.
Assume the triangle double areas and the least singular
values of each four lifted site columns
$
                       P_i=(1,p_i,norm(p_i)^2)
$
are at least $exp(-H)$, where $H>=log(n+2)$.
Here even an exponentially small area or singular
value, say $exp(-n^5)$, is allowed.

Suppose at most $b$ sites are close to one circle
or line, in the precise sense on the next page,
at an inverse polynomial threshold. We obtain
$
        2^b H exp(O(n^(2/3) log n)) .                            quad (1)
$
In particular the bound is subexponential if
$b+log H=o(n)$. Even $b<=(1-epsilon)n$ with fixed
$epsilon>0$ gives an exponential base below two
when $log H=o(n)$. On a bounded number of rational
curves of bounded degree we obtain a polynomial
count for $b=O(log n)$ and $H$ polynomial.

We use the integration argument of the #sph in
three complex variables, directly at the given
strengths. The #lg permits even exact four-site
circles under additional conditions on amplitudes
and five-site contacts. Here there are no such
conditions. This argument still pays for nonzero
defects and gives no estimate at zero defect.

#pagebreak()
= The parameters

Normalize the strengths and take $H>=L>=log(n+2)$
with
$
   e^(-L)<=abs(q_i)<=1, quad norm(p_i-p_j)>=e^(-L)
                                                  quad (i!=j).
$
Keep the bounds $e^(-H)$ on areas and least singular
values from page one. On $CC^5$ write $Y=(h,y,w)$
and use the bilinear form
$
      B(Y,Y')=h w'+h'w-2y dot y', quad G_i=B(Y,P_i).
$
Use Hermitian norms, with unit representatives of
projective points in size tests. On the projective
quadric $Q$ given by $B(Y,Y)=0$ take the two contacts
$z$ of every triple, the common zeros there of
its three $G_i$. Define
$
            b=max_z card{i:abs(G_i (z))<=e^(-L)} .             quad (2)
$
Thus $3<=b<=n$. For finite contacts use
$(1,x,x dot x)$ divided by its norm. Here the contact point
$x=c plus.minus ii R v$ uses the circumcenter $c$,
radius $R$ and unit normal $v$ of the triangle.
The two points satisfy the equations directly.
As the triangle approaches collinearity they can
approach the chart at infinity. We prove uniform
location estimates on $Q$, using only the site gaps.

Take a cyclic order with at most $kappa>=1$ edges
crossing any threshold of $abs(G_i)$, with arbitrary
$Y$. One can use $kappa=O(n^(2/3))$ by the #ct, or
$O(1)$ on boundedly many bounded-degree rational
curves by counting sign intervals in the parameter.

*Theorem.* With these parameters the number of zeros
off the sites of $sum_i q_i (x-p_i)/norm(x-p_i)^3$
in real three-space is at most
$
                        2^b H exp(C kappa L) .                 quad (3)
$
The constant $C$ is absolute.

#pagebreak()
= The projective field

Work on $Q$ with all $G_i!=0$. Take the finite
unramified cover with $v_i^2=G_i$, modulo simultaneous
reversal as on page four of the #sph. Write
$
     V=(h,y), quad W_i=(1,p_i), quad
     C_i=V ∧ W_i, quad K=sum_i q_i C_i/v_i^3 .
$
The wedge has six coordinates. A change of
representative by a factor $a$ rescales $K$ by
$a^(-1/2)$ up to sign. On the affine chart $h=1$
the first three coordinates of $K$ are the negative
of the field with the chosen roots. If those vanish
so do the last three, by taking the cross product
with $x=y$. Thus every physical root gives a zero
on the cover, with all $v_i$ positive in this chart.

We need two estimates on unit representatives
with $norm(K)<=3$. In both write $d=min_i abs(G_i)$.
With absolute constants,
$
                       d>=exp(-C H) .                         quad (4)
$
Moreover, given any large fixed $m$ there exists
$m'$ depending only on $m$ such that
$
 d<=exp(-m' L) quad ==> quad
       "distance to some contact" <=exp(-m L) .              quad (5)
$
Here distance means Euclidean distance between
unit vectors minimized over a relative phase.
In (5) only the *pairwise* gaps and strengths
at precision $L$ enter.

The separation of these two estimates will matter.
We pay for (4) only inside a logarithm. We use (5)
for bounds on derivatives away from the contacts
and for deciding how many signs to keep fixed in
each contact neighborhood.

#pagebreak()
= One, two and three columns

We detail the quantitative argument, also allowing
nonzero bounded $K$ in place of the zero field of
the #lg. In this step use either $J=L$ and groups
of at most two labels or $J=H$ and groups of at
most three. Write $A$ for changing bounds $e^(C J)$.
For a group on which $abs(G_i)<=exp(-C_0 J)$ with
$C_0$ sufficiently large, its columns $C_i$ have
least singular value at least $1/A$.

First take $abs(h)$ smaller than a sufficiently
small fixed $exp(-C_1 J)$, choosing $C_1$ before
$C_0$. One small form forces $norm(y)>=c>0$ by
normalization. For a pair,
$
   abs(y dot (p_i-p_j))<=C(abs(h)+exp(-C_0 J)).
$
Thus $y$ has a component of norm at least $c/2$
perpendicular to the real site difference. Subtract
$h W_i$ from $V$ and $W_i$ from $W_j$ to see
that $V$ and the one or two columns $W_i$ have
least singular value at least $1/A$, giving the
claim by wedging with $V$. A triple for $J=H$
would put $y$ within $e^(C J)(abs(h)+exp(-C_0 J))$
of the complex span of a real unit normal by the
area bound. This contradicts $y dot y=h w$.

For $abs(h)>=exp(-C_1 J)$ put $x=y/h$. For two
or three labels the bilinear Gram matrix of
$x-p_i$ has entries
$
       frac(G_i/h+G_j/h-norm(p_i-p_j)^2,2).
$
At zero forms its determinant has modulus at
least $1/A$ by the site gaps, and the estimate
persists. The first three coordinates of $C_i$
are $h(p_i-x)$. Bounded entries and the Gram
determinant give the desired singular value.

#pagebreak()
= Locating the contacts

In the remaining single case $x$ stays at least
$1/A$ from $p_i$. Indeed in a sufficiently small
ball about that site every other contribution to
$K$ has norm at most $A$ by the gaps, while this
one has norm at least
$
        frac(abs(q_i),abs(h)^(1/2) norm(x-p_i)^2)
$
by the first three coordinates. This proves the
column estimate.

For either choice of $J$, if the whole group of
small forms has at most the indicated size, the
bound on $K$ gives $d>=exp(-C J)$. Simply invert
on that group and bound the other contributions
by $e^(C J)$. Thus for (4) it suffices to exclude
four small forms at $J=H$. The four real columns
$P_i$ have least singular value at least $e^(-H)$.
Their $B$-orthogonal space is a real line of
negative square, since $P_i+P_j$ has positive
square and $B$ has signature $(1,4)$. On a real
unit vector perpendicular for $B$ to this sum,
the negative square is at least $e^(-C H)$.
Indeed in coordinates with form $t^2-norm(u)^2$
this follows by Cauchy-Schwarz and
$B(P_i+P_j,P_i+P_j)=2norm(p_i-p_j)^2$.
All changes to these coordinates are fixed.
Four small forms place $Y$ within
$e^(C H) exp(-C_0 H)$ of the complexification
of that real line, incompatible with the quadric.

For (5) it remains to locate a point with three
small forms. On the real $B$-orthogonal plane
to three columns we have the same negative
definiteness with margin $exp(-C L)$. The columns
are independent at this precision. Their bilinear
Gram matrix has diagonal zero and off-diagonal
entries $norm(p_i-p_j)^2$, so its determinant is
at least $2e^(-6L)$.

#pagebreak()
= A uniformly controlled chart at each contact

Project $Y$ to the complexification of that plane
with error $e^(C L)$ times the largest of the three
form moduli. On the plane the equation is
$
                     a t_1^2+b' t_2^2=0
$
in real orthonormal coordinates extended over $CC$,
with $a,b'$ between $e^(-C L)$ and a constant.
There are precisely two projective zeros. Factoring
the binary form gives distance to one at most
$e^(C L)$ times the square root of the largest
form modulus, for sufficiently small moduli.
Indeed one linear factor is small and the projected
vector has norm close to one. We may increase the
threshold exponent $C_0$ on page four arbitrarily
before taking $m'$ larger still. This proves (5).

For $m$ sufficiently large form the union of open
projective balls of radius $3e^(-m L)$ about the
contacts. Each connected component has diameter
at most $C n^3 e^(-m L)$. Use a central contact
$z$ from it and let $I$ be the labels in (2)
at that contact. Use a chart setting a largest
coordinate of $z$ to one. On the entire component
these representatives have bounded norm and
each form outside $I$ has modulus at least
$e^(-L)/2$. The exterior forms have relative
variation at most $(n+2)^(-3)$, even on the ball
of twice the component diameter about $z$.
Thus their radicals admit fixed reference choices.

The ball need not be in the original finite
$x$ chart. In particular the bounds for the
exterior radicals and their derivatives cost only
$e^(C L)$ even at nearly collinear triples with
very large circumradius. The small neighborhoods
can overlap. As in the #sph we use the exterior
choices on the full connected component.

#pagebreak()
= A weighted integral in dimension three

Work on the cover, with $dif^c=ii
(overline(partial)-partial)/(2pi)$ and exterior
products of forms. For $P>=1$ put
$
 f=frac(1,2) log lr((
    norm(Y) lr((norm(K)^2+e^(-2P) sum_i abs(v_i)^(-2)))
                       )), quad T=dc f .
$
Then $f$ is well defined, smooth and strictly
plurisubharmonic. It includes $log norm(Y)/2$,
which contributes half the projective metric
to $T$. The set $f<=1$ lies in the compact part
$norm(Y)^(1/2) norm(K)<=3$ by (4).

Use pages eight through eleven of the #sph.
Thus $l$ is a smooth probability density supported
in $(0,1)$, $g(t)=integral (u-t)_+ l(u) dif u$ and
$lambda=g(f)$. For the same smoothing $chi$ of
the positive part and $delta=exp(-(m'+3)L)$ set
$
     psi_i=chi lr((log frac(delta norm(Y),abs(G_i)))),
       quad rho_i=abs(v_i) exp(psi_i/2), \
     W=product_(i arrow.r j)
            frac(abs(v_i+v_j)^2,4 rho_i rho_j).
$
By (4), (5) the supports of the $psi_i$ on $f<=1$
are confined inside the neighborhoods on page six,
and $psi_i<=C H$ there. We have $dc psi_i>=0$ and
$
                    dc W>=-W sum_i dc psi_i .
$
Indeed this follows off the zeros by taking the
logarithm of the product, then by continuity.
We need only this cyclic product, with the phases
all one and no additional metric factor.

#pagebreak()
= Paying for the exterior signs

Write $E=exp(C kappa L)$ for changing bounds.
By (6), (7) and the sign sum on page eleven of
the #sph, the sum of $W$ over the signs at each
point is at most $E$. On any one neighborhood
the sum over exterior signs of the supremum of
$W$ over positions and remaining signs is at most
$E$. Indeed the total variation of the truncated
log lengths around the cycle is at most $C kappa L$,
and the exterior reference roots on page six
have relative variations $O((n+2)^(-3))$. In using (7) there, count the paths more
precisely. The deleted labels $I$ form a threshold
set at $z$ by (2). There are at most $kappa$ paths
of exterior labels, so their initial signs cost
at most $2^kappa$. If every label is deleted there
is just one exterior choice. Overcounting by a
simultaneous reversal costs at most two.

Use $T^2$ for the closed form paired with the
weight inequality and put $D_f=dif f dif^c f$.
Exactly as in (8), (9) of the #sph,
$
  integral_(f<=0) W T^3
  <= integral W l(f) D_f T^2
           + sum_i integral W lambda (dc psi_i) T^2 .          quad (6)
$
For the last terms, first remove $W$ by its
supremum for fixed exterior signs on the
neighborhood. On that part alone we have
$
      integral lambda (dc psi_i) T^2
              <= C H integral l(f) D_f T^2 .                  quad (7)
$
The equality before estimating is obtained by
integrating by parts twice and using
$dc lambda=g'(f)T+l(f)D_f$. The joint supports
are compact in the neighborhood, including after
fixing signs there. As before there is no term
from the boundary.

It remains to bound the two types of integrals
with $l(f)$ in (6), (7) independently of $H$ and
$P$. This time the graph used in the projection
argument has complex dimension three.

#pagebreak()
= Six-dimensional volumes

Use largest-coordinate charts of $Q$, or the
fixed chart on a neighborhood, and put
$
                Z=(K,(e^(-P)/v_i)_(i=1)^n).
$
On $0<f<1$ both $norm(Y)$ and $norm(Z)$ have
absolute positive lower and upper bounds.
Thus $D_f,T<=C dc (norm(Y)^2+norm(Z)^2)$.
Outside the neighborhoods, where $abs(G_i)$ has
a lower bound $exp(-C L)$ by (5), all derivatives
of $Z$ through order one cost at most $e^(C L)$
in these coordinates. The integral of the cube
of the projective metric on $Q$ is bounded by
an absolute constant. Summing over signs now
bounds this part of the first term of (6) by $E$.

Inside a neighborhood fix the exterior signs.
Their contribution to $Z$ and its first derivatives
are bounded by $e^(C L)$. Keep the remaining
coordinates together,
$
      Z_I=lr((sum_(i in I) q_i C_i/v_i^3,
                                  (e^(-P)/v_i)_(i in I))) .
$
Then $norm(Z_I)<=e^(C L)$ and
$D_f,T<=e^(C L) dc (norm(Y)^2+norm(Z_I)^2)$.
As on page fourteen of the #sph, expand the cube
and project to each triple of complex coordinates
of $(Y,Z_I)$. The images have volume at most
$e^(C L)$. The full rank preimages are isolated
solutions of the quadric, $v_i^2=G_i$ for $i in I$,
and three polynomial equations of degree $O(n)$.
Indeed replace $1/v_i^3$ by $v_i/G_i^2$ and
$1/v_i$ by $v_i/G_i$, and clear the nonvanishing
denominators. This gives $2^b n^C$ solutions by
Bézout, counting only isolated points.
This also gives the earlier projective volume
bound without $Z_I$ or the root equations.

Consequently the last integral in (7) is at
most $2^b E$. Use the exterior suprema for both
terms of (6) and absorb polynomial factors to get
$
                   integral_(f<=0) W T^3<=2^b H E .               quad (8)
$

#pagebreak()
= Counting at the given strengths

The set $K=0$ is compact by (4), and is finite.
Indeed any compact positive-dimensional component
would contradict the strict plurisubharmonicity
of $f$ by the maximum principle. At a point of
maximum one can restrict to a local nonconstant
analytic curve through that point and normalize.

At every physical zero the forms on unit
representatives have moduli at least $e^(-C L)$.
For $norm(x)>=4$ this follows from the formula
on page two. Otherwise it follows from single
site dominance within $e^(-C L)$ of any site.
Take $m'$ large enough that all $psi_i$ vanish
near these points. With positive roots the
arithmetic-geometric mean inequality gives
$W>=1$ at each point. We count them with a
lower bound on the mass in (8) uniform as
$P$ tends to infinity.

Choose pairwise disjoint closed coordinate balls
about these zeros on the cover, with holomorphic
coordinates $z$ centered at each. Use radii small
enough that there is no other zero inside or on
the sphere, $W>=1/2$ throughout, and $f<=0$
throughout for all sufficiently large $P$. This
is possible by continuity of the expression inside
the logarithm and by $K=0$ at the center.

For one ball put
$
            u=frac(1,4) log (norm(z)^2+e^(-2P))-a .
$
Fix $a$ so large that $u<f$ on the boundary
for all large $P$, possible since $K$ has a
positive minimum norm there. For $norm(z)<=e^(-P)$
we have $f<=-P+O(1)$ by the first derivative bound
on that fixed ball. Hence $f<u$ on this smaller
ball when $P$ is sufficiently large.

#pagebreak()
= The local comparison

Choose a small positive regular value $t$ of
$u-f$ such that $D={u-f>t}$ still contains the
smaller ball. Then $D$ is relatively compact in
the coordinate ball and
$
   integral_D (dc u)^3<=integral_D T^3 .
$
Indeed the difference, right side minus left,
is the integral on the boundary of
$
              dif^c (f-u) (T^2+T dc u+(dc u)^2).
$
It is nonnegative since $f-u$ has positive outward
normal derivative and the remaining form restricts
nonnegatively to the complex tangent plane of
the boundary.

On $norm(z)<=e^(-P)$, rescale $z=e^(-P) y$.
The integral of $(dc u)^3$ there becomes the
integral of
$
          lr((frac(1,4) dc log(1+norm(y)^2)))^3
$
on the unit ball, an absolute positive constant.
Take $P$ sufficiently large for all the balls.
Each contributes at least an absolute positive
constant to (8), proving (3).

== Scope

The argument uses only the ordering bound for
the original data. It permits all signs and does
not impose a condition on a sum of strengths,
on a derivative at a root or on a four-site
amplitude. In contrast, $H$ in (4) is a bound
for the actual array, including the triangle areas
and the four-column singular values. The theorem
does not bound counts uniformly as these margins
go to zero.
