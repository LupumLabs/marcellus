#set document(title: "A transverse field coefficient at one active Coulomb pole")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar coordinates]
#let nr = link("maxwell-null-restoration.typ")[null line test]
#let ct = link("maxwell-connected-transfers.typ")[line moments]
#let aw = link("maxwell-active-witnesses.typ")[stationary witnesses]
#let grad = math.nabla
#let tr = math.op("tr")

= An active pole and a null ruling

At a deep Coulomb contact away from its
vertex suppose one term still has appreciable
size. Solve one field equation transversally
to the cone. How small can the other field
components be on the resulting graph?

We give a lower bound at linear Taylor order
in the number of charges. Its logarithmic
cost does not involve the depth of the
active pole. The other poles should be
controlled on the scale in the estimate.

The argument uses the characteristic
equation of a harmonic function as in
the #nr. Two quantitative details matter.
A large second derivative improves
the straightness of the nearly null
ruling by precisely the factor needed
to evaluate the field on a straight line.
There we use a double interpolation
condition to recover the active *field*
term. Its potential term alone can be
arbitrarily small.

We work in the #pa. The proof includes
the locus where the change back to
physical coordinates has a pole. The
result is a local paper estimate. It
requires neither a polar curve nor
a real starting point.

#pagebreak()
= Data

Use at most $n$ sites $p_l$ in the real
unit ball of dimension three, $n>=2$,
and $A>=log(n+2)$. Write
$
 b_l=p_l-p_1, quad k_l=norm(b_l)^2, quad
             y_l=b_l/k_l quad (l!=1) .
$
Assume $k_l>=e^(-A)$ for $l!=1$.
Fix $j!=1$ and suppose
$
           norm(y_l-y_j)>=e^(-A) quad (l!=1,j).
$
Take complex $abs(q_l)<=1$. Use bilinear
products and Hermitian norms. For $z in CC^3$
put
$
 u=z dot z, quad R=z-y_j, \
 G_l=1-2b_l dot z+k_l u=v_l^2!=0, quad v_1=1, \
 C_l=(z-u b_l,z times b_l), quad
               H=sum_l frac(q_l C_l,v_l^3) .
$
In particular $G_j=k_j R dot R$.
Use any local choices of the roots.

Fix a unit complex row $L$ on $CC^6$ and
one coordinate $h$. Write $z=(x,y)$ with
$x=z_h$, $y$ the other two coordinates and
$z^0=(x^0,y^0)$ the initial point.
At this point assume
$
 norm(z)<=e^A, quad abs(G_l)>=e^(-A) quad (l!=j), \
 abs(R_h)>=e^(-A), quad abs(L C_j)>=e^(-A), \
             e^(-A)<=abs(q_j/v_j^3)<=e^A .                   quad (1)
$
We write $s=-log abs(G_j (z^0))$.

#pagebreak()
= A coefficient on the graph

*Theorem.* There are absolute $C_0,C_1>=1$.
Suppose (1) and at the initial point
$
                 s>=C_0 A, quad abs(L H)<=e^(-C_0 A).       quad (2)
$
There is a graph $z=(X(y),y)$ solving
$L H=0$ on the ball $norm(y-y^0)<e^(-C_0 A/2)$.
It is the local solution close to $z^0$ in
the coordinates $(frac(G_j,G_j (z^0)),y)$, made
precise on page four. On it all indicated
roots are holomorphic and
$
           abs(frac(G_j,G_j (z^0))-1)<=1/10 .
$
Use the field restricted to the graph.
For every $t>=C_0 A$ there are an entry
$f$ of this field, a complex unit direction
$d$ in the $y$ plane and $0<=m<=C_1 n$ with
$
 abs([w^m] f(y^0+e^(-t) w d))>=exp(-C_1 n t) .               quad (3)
$
In particular the field supremum on the
ball of radius $e^(-t)$ has this lower bound.
The same entry, direction and order work
for all such $t$. In any unitary frame one
can choose from $O(n)$ fixed directions.

A retained sublist may be used throughout,
omitting charges and their tests. Keep the
anchor $1$ and pole $j$. At a zero of the
row the graph passes through the given point.
At a zero of the field the order in (3)
is positive.

#pagebreak()
= Solving one row

Write $P$ for a changing bound $exp(C A)$,
with $C$ absolute, and $1/P$ for corresponding
lower bounds. The exponents below can be
chosen before $C_0$. First impose $s>=C A$
and $abs(L H(z^0))<=e^(-C A)$, strengthening
these two requirements by fixed factors in
the exponent as needed.

Set $g=G_j (z^0)$ and $w=G_j/g-1$. Solve
for $x$ near $x^0$ by
$
 R_h^2=(1+w)g/k_j - sum_(l!=h) R_l^2
$
where the sum is over the two other spatial
coordinates. Take the branch at $z^0$ on
a polydisk of radius $1/P$ in $(w,y-y^0)$.
Here $abs(R_h)>=1/P$, $x_w=O(P e^(-s))$
and the other roots stay within one tenth
in relative value, by (1) and shrinking.
The root $v_j$ uses the factor $sqrt(1+w)$.

The row is holomorphic and bounded by $P$.
At the center its $w$ derivative equals
$
        -frac(3,2) frac(q_j L C_j,v_j^3)+O(P e^(-s)) ,
$
so has modulus at least $1/P$. Thus on
a smaller disk $abs(w)<=1/P$ about zero
and a sufficiently small ball of radius
$1/P$ for $y$, the row has a unique zero
in $w$, simple and interior. Indeed use
Cauchy for the second derivatives, choose
the disk so the derivative varies by less
than one quarter its initial size and
then make the center error small compared
with radius times derivative. This also
gives $abs(w(y^0))<=P abs(L H(z^0))$.

#pagebreak()
= Avoiding the central square

Work on the graph of page four. On
successive smaller balls about $y^0$ of
radii $1/P$, the graph, roots other than
$v_j$, $w$ and the field have bounds $P$
through any required fixed order. This
follows from Cauchy using
$q_j/v_j^3=frac(q_j,(v_j^0)^3)(1+w)^(-3/2)$
with $v_j^0$ the initial root. We have
$
 norm(N-R/R_h)<=P e^(-s), quad
                         N=(1,-grad X) .                     quad (4)
$
Indeed differentiate $k_j R dot R=g(1+w)$
in the two tangent directions.

The restriction of $u$ to this graph has
gradient of norm at least $1/P$ near the
center. In fact half the gradient is
$
      z_"rest"+z_h grad X
       =(y_j)_"rest"-(y_j)_h R_"rest"/R_h+O(P e^(-s)).
$
If the main term has norm $a$, then
$y_j$ is within $a$ of $(y_j)_h R/R_h$.
Squaring gives
$
                 1/4<=y_j dot y_j<=P(e^(-s)+a)
$
since the site is real and $k_j<=4$.

Consequently in any of the fixed smaller
balls we may take a ball of radius $1/P$
on which $abs(u)>=1/P$. Indeed the lower
bound on a derivative gives a lower bound
on the supremum on half the ball by Cauchy,
and the upper gradient bound keeps it on
a neighborhood. Choose a root of $u$ there.

#pagebreak()
= Restoring a harmonic potential

Suppose $norm(H)<=epsilon$ on the fixed
smaller ball of page five, before shifting
away from $u=0$. Assume $epsilon<=1/P$
as small as required. We will show
$
                        epsilon>=exp(-C n A).                quad (5)
$
Work on the ball after shifting.
Use the harmonic potential
$
              V=sum_l q_l/v_l .
$
This is harmonic in the three ambient
variables since each nonconstant term
is a multiple of an inverse distance.
As in the #aw put
$
 (a,b,c)=sum_l frac(q_l,v_l^3) (1,b_l,k_l) .
$
Then
$
 V=a-2z dot b+u c, quad grad V=b-c z, \
                H=(a z-u b,z times b) .
$
The gradient here is ambient. On our
graph $norm(z)>=1/P$. Write $b=lambda z+b'$
with $b'$ Hermitian orthogonal to $z$,
so $norm(b')<=P epsilon$ by the cross
product. Hence $abs(a-u lambda)<=P epsilon$
and
$
         norm(grad V+V z/u)<=P epsilon .                      quad (6)
$
This bounds the ambient gradient of
$sqrt(u) V$ on the graph. Integrating on
the graph, $sqrt(u) V$ differs by at most
$P epsilon$ from some constant $a_*$ of
modulus at most $P$. Thus
$
     U=V-a_(*)/sqrt(u), quad norm(grad U)<=P epsilon
$
there. The added term is itself harmonic.
Only its germ along the graph is needed.

#pagebreak()
= The large derivative in the trace equation

Let $M$ be the ambient Hessian of $U$.
On the graph it satisfies
$
 M=frac(3 k_j^2 q_j,v_j^5) R R^t+O(P), quad
            abs(M_(h h))>=e^s/P, quad tr M=0 .               quad (7)
$
Indeed the remaining part of this pole's
Hessian is $-k_j q_j I/v_j^3$, bounded
by $P$. All other terms are bounded by
the root estimates, including for $u$.
For the lower bound use (1), $abs(R_h)>=1/P$
and the relative bound on $G_j$.

Shrink the shifted ball by a fixed factor.
Differentiate the restriction of $grad U$
to it. By Cauchy the result has norm at
most $P epsilon$. Thus for each of the
two free coordinates $l$ the corresponding
column satisfies
$
           M_l=-(partial_l X) M_h+O(P epsilon).
$
By symmetry, with $N$ as in (4), this gives
$
             M=M_(h h) N N^t+O(P epsilon).
$
Taking the trace now proves
$
  abs(B)<=P epsilon e^(-s), quad
          B=N dot N=1+grad X dot grad X .                    quad (8)
$
The small factor $e^(-s)$ here comes from
dividing by the large derivative. An
estimate with just $P epsilon$ could cost
the whole depth of the pole in passing
to a straight line.

#pagebreak()
= An exact null direction

Take the center $y^1$ of a further smaller
ball in (8) and $z^1=(X(y^1),y^1)$. We use
a subscript or superscript one for these
values when needed. By Cauchy
$norm(grad B)<=P epsilon e^(-s)$.
Run the holomorphic differential equation
$
 y'=-grad X(y), quad y(0)=y^1 .
$
It has a solution in the ball for complex
time of modulus at most $1/P$ by contraction
in the integral equation, using bounds $P$
on the vector field and its derivative.
On this solution
$
 y''=frac(1,2) grad B, quad frac(d,d t) X(y(t))=1-B .
$
Thus the graph path is within
$P epsilon e^(-s)$ of $z^1+t N(y^1)$.

Change $N(y^1)$ by at most $P epsilon e^(-s)$
to an exactly null vector with first entry
one. Indeed one of the other two entries
has modulus at least $1/2$ by (8), so solve
the quadratic for that entry near its given
value. Multiply the new vector by
$R_h (z^1)$ and call it $d_0$. By (4)
$
 d_0 dot d_0=0, quad
                   norm(d_0-R(z^1))<=P e^(-s) .             quad (9)
$
Rescaling time by the same factor, we find
that every $z^1+t d_0$ on a disk of radius
$1/P$ is within $P epsilon e^(-s)$ of the
corresponding point of the graph, with
continuous matching starting at $z^1$.

#pagebreak()
= Evaluating on the line

Join each matched pair by its straight
segment. All ordinary squared distances
and the central square stay within one
tenth in relative value along that segment
for small enough $epsilon$. This holds
also for $G_j$ since its change is at most
$P epsilon e^(-s)$ and its modulus on the
graph is at least $e^(-s)/2$. Thus the
selected roots continue consistently to
the disk on the straight line. The ambient
Hessian of $U$ costs at most $P e^s$ on
each segment by its formula in (7).
Consequently
$
             norm(grad U(z^1+t d_0))<=P epsilon               quad (10)
$
throughout the disk.

Add the center $y_*=0$ with $k_*=1,v_*=sqrt(u)$
and $q_*=-a_*$. In the following sums use
this label and all labels other than one.
At $z^1$ set
$
 T_l=z^1-y_l, quad
    alpha_l=frac(2 T_l dot d_0,T_l dot T_l), quad
    c_l=-frac(k_l q_l,v_l^3).
$
By nullity the squared distances on the
line have ratio $1+alpha_l t$ to their
initial values. We have
$
 abs(alpha_j-1)<=P e^(-s), quad
    1/P<=abs(alpha_l-alpha_j) quad (l!=j), \
              max_l abs(alpha_l)<=P .                         quad (11)
$
Indeed $alpha_l-1=-(T_l-d_0)^2/T_l^2$
with bilinear squares. For $j$ the numerator
costs $P e^(-2s)$ by (9). For all others
it differs from $norm(y_j-y_l)^2$ by at
most $P e^(-s)$. Use the site gaps and (1).

#pagebreak()
= Recovering the field term

In the spirit of the #ct, use the vector
Taylor coefficients of
$
 grad U(z^1+t d_0)=sum_l c_l (T_l+t d_0)(1+alpha_l t)^(-3/2).
$
Divide the coefficient at order $k$ by
$b_k=binom(-1/2,k)$. For a monomial $p(x)=x^k$
this gives
$
 cal(L)(p)=sum_l c_l lr((T_l p(alpha_l)
        +2(alpha_l T_l-d_0) p'(alpha_l))) .                 quad (12)
$
Indeed $binom(-3/2,k)=(2k+1)b_k$ and for
$k>=1$ we have $binom(-3/2,k-1)=-2k b_k$.
By (10), Cauchy and $abs(b_k)>=4^(-k)$,
the norm of (12) costs at most
$epsilon exp(C n A)$ through order $2n$.

Use the polynomial
$
 p_0 (x)=product_(l!=j) lr((frac(x-alpha_l,alpha_j-alpha_l)))^2, \
 p(x)=p_0 (x)(1-p_0'(alpha_j)(x-alpha_j)) .
$
The product uses the labels of page nine.
The degree is at most $2n-1$ and the sum
of coefficient moduli is at most
$exp(C n A)$ by (11). It is one at $alpha_j$,
zero at every other node and has zero
derivative at all nodes. No separation
among the other nodes is needed.
By linearity
$
  1/P<=norm(c_j T_j)=norm(cal(L)(p))<=epsilon exp(C n A).
$
The lower bound uses (1) and the graph
estimates. This proves (5).

#pagebreak()
= A fixed line test at all smaller radii

Take the ball for (5) of radius $r=e^(-C_2 A)$
with fixed $C_2$ large enough that the
field has bound $exp(C_3 A)$ on the
concentric ball of radius $e^A r$.
The power $C_3$ can be fixed before
shrinking. The constants for (5) are
then fixed with this choice. Take
$C_0>2 C_2$ sufficiently large to meet
all the conditions of pages four to ten.

Some entry of the field has supremum at
least $exp(-C n A)$ on the smaller ball.
Use $y=y^0+r Y$ in any unitary frame.
By Cauchy on lines the homogeneous parts
of degrees above $C_4 n$ have sum in norm
on $norm(Y)<=1$ smaller than half this
bound, for sufficiently large absolute
$C_4$. Thus some homogeneous part $p_m$,
$m<=C_4 n$, has supremum at least
$exp(-C' n A)$ there. At least one of
its $m+1$ coefficients has this bound
after increasing $C'$.

For fixed $J> C_4 n$ of order $n$ and
$zeta$ a primitive $J$th root of unity
evaluate at
$
       d=frac((1,zeta^l),sqrt(2)), quad 0<=l<J .
$
The discrete Fourier coefficients recover
the monomial coefficients times $2^(-m/2)$.
Thus one such direction has
$abs(p_m (d))>=exp(-C'' n A)$. Multiplying
by $(e^(-t)/r)^m$ gives (3) with a suitable
absolute $C_1$. This completes the proof.
