#set document(title: "Strength dependence of holomorphic Coulomb tests")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.2pt)
#let mom = link("maxwell-trace-moments.typ")[the moment law]
#let cover = link("maxwell-trace-obstruction.typ")[the degree proof]
#let tr = math.op("Tr")
#let re = math.op("Re")
#let ii = math.upright("i")
#let av = math.op("Avg")
#let deg = math.op("deg")

= How much can strength dependence buy?

Fix $n>=6$ distinct real sites $p_i in RR^3$ with no three
collinear, no four coplanar and no triangle right-angled.
For complex strengths $a_i!=0$ consider lifts $(x,r)$ satisfying
$
 r_i^2=Q_(i)(x)=(x-p_i) dot (x-p_i)!=0, quad
 sum_i frac(a_i (x-p_i),r_i^3)=0 . quad (1)
$
The dot product is bilinear. As in #mom, a full fiber consists of
exactly $D$ simple lifts and no others, where
$
       8D=2^n dot (n-1)(9(n-1)(n-2)+16).
$
Write $tr_a$ for summation over this fiber. Changing any signs of
$a_i$ and the same signs of $r_i$ permutes the fibers.

We study holomorphic tests of a lift that can also depend
polynomially on the strengths. A bound on their real parts for
real signed inputs forces a sharp restriction. For strength degree
$s$ the dependence under simultaneous changes of signs has
Fourier degree at most $3s$. The fiber sum has degree at most $s$.
There is no bound on the powers of the distance denominators in
the main statement.

This limits counting arguments that amplify a physical sheet
over its sign average. The argument gives no new unconditional
bound for the number of physical roots. The results are on paper.

#pagebreak()
= Precise statement

Set $Z=(1,x,x dot x)$. A test of strength degree $s>=0$ is a
finite real linear combination of terms
$
    a^nu P(Z) r^alpha, quad
    nu in NN^n, quad sum_i nu_i=s, quad
    alpha in ZZ^n, quad sum_i alpha_i=-2d . quad (2)
$
Here $P$ is a real homogeneous polynomial of degree $d>=0$ in
five variables. The coefficients and the exponents may depend
on the sites. Our hypothesis on a test $H$ is
$
       abs(re H(x,r,a)) <= C norm(a)^s . quad (3)
$
We require (3) at every lift of every full fiber with real
nonzero signed strengths. The norm is Euclidean and $C$ may
depend on the array and the test.

For a subset $S$ of labels put $r_S=product_(i in S)r_i$ and
$chi_(S)(sigma)=product_(i in S)sigma_i$, $sigma in {1,-1}^n$.
Use componentwise multiplication and uniform averages to define
$
 H_(S)(x,r,a)=av_sigma chi_(S)(sigma) H(x,sigma r,sigma a).
$
*Theorem.* Under (3), for $abs(S)>3s$ we have $H_S=0$ on (1).
If $abs(S)=3s$, there are constants $b_T$ such that
$
 H_(S)(x,r,a) =
 r_S sum_(T subset.eq S, abs(T)=s) b_T product_(i in T) frac(a_i,r_i^3).
 quad (4)
$
These conclusions hold also on complex inputs. They refer to
the restriction of the test to the incidence (1).
The restriction need not determine its formula away from (1).

#pagebreak()
= Signed traces and one-sided hypotheses

By #mom, $tr_a H$ is a Laurent polynomial homogeneous of degree
$s$ on full fibers. If just
$
                abs(re tr_a H) <= C_0 norm(a)^s quad (5)
$
holds on the real inputs, it is an ordinary polynomial. In fact
the trace is real there, by conjugation. Fix every variable
except $a_i$ at generic real values. By #cover and its
nonvanishing polynomial criterion there are only finitely many
exceptions to fullness on this line. Boundedness near $a_i=0$
eliminates every negative Laurent power in $a_i$. Since this works
on a dense open set of the fixed entries, the negative coefficients
vanish identically. Repeat for all $i$.

In particular the signed fiber trace under simultaneous sign
changes has Fourier degree at most $s$, even assuming only (5).
This concerns a sum with cancellation. It makes no assertion
about the sum of absolute values.

Here are useful sufficient conditions for the stronger (3).

- Uniform control of the total of absolute values, or uniform
  control of that total for the real parts, on the real unit
  strength sphere suffices.
- Under (5), just a lower bound $re H >= -C_1 norm(a)^s$
  on the real inputs suffices. Subtract the other $D-1$
  contributions from the trace. Constants here need only
  be finite for the fixed array.
- If all $alpha_i>=-2$ then (5) holds automatically by the
  strength-independent moments of #mom applied to $P(Z)r^alpha$.
  Thus a nonnegative real part on the full real-input fibers is
  enough in this case.

Each $H_S$ separately satisfies (3), by sign symmetry.

#pagebreak()
= Rational coordinates

Use the force coefficients
$
 lambda_i=a_i/r_i^3, quad c=sum_i lambda_i, quad
 Y=sum_i lambda_i p_i, quad L_i=Y-c p_i .
$
The equation is $c x=Y$. Where $c!=0$ put
$D_i=L_i dot L_i$, so $x=Y/c$ and $r_i^2=D_i/c^2$.
These are coordinates on the incidence with the signs of the
square roots left free. At $c=0$ the original variables will
still be available.

After substituting $a_i=r_i^3 lambda_i$, the character of
a term in (2) records the odd entries of $alpha+3nu$.
Consequently $H_S/r_S$ is rational in $lambda$.
More precisely
$
   H_S=r_S c^(abs(S)-3s) R_(S)(lambda). quad (6)
$
Here $R_S$ is homogeneous of degree $4s-abs(S)$ with possible
denominators consisting only of powers of the $D_i$.
Indeed replace $P(Z)$ by $c^(-2d) P(c^2,c Y,Y dot Y)$.
After extracting $r_S$ the remaining powers of $r$ are even,
with sum $3s-2d-abs(S)$. The substitution gives (6).

The $D_i$ are distinct up to scale and irreducible over $CC$.
The $L_i$ map onto $CC^3$ by affine spanning, so their quadratics
of rank three cannot factor. At the coordinate vector $e_i$,
precisely $D_i$ vanishes.

Our main task is to eliminate these possible denominators. First
we give a short proof in the case $alpha_i>=-2$. We then treat
arbitrary powers, including possible poles that a one-variable
argument by itself could miss.

#pagebreak()
= At one null contact

Fix a label $i$ and translate coordinates so $p_i=0$.
Write $J$ for the other labels. This translation just makes
a linear change of the five homogeneous spatial coordinates.
Consider the enlarged smooth incidence near
$
  x dot x=0, quad x!=0, quad r_i=0, quad
  r_j^2=Q_(j)(x)!=0 quad(j in J).
$
Use the variables $x,r,lambda$ with $c x=Y$ and all the
distance equations, allowing zero strengths. Let $E_i$ denote
this contact divisor, and let $U$ be the surface of these
$(x,(r_j)_(j in J))$ alone. The base radical graph is smooth
there with $r_i$ a transverse coordinate, since $x!=0$. The
force constraint on $lambda$ has rank three by affine spanning.
Thus we have a vector bundle in $lambda$.

The surface $U$ is connected. The punctured null cone is smooth
and connected. For example it is parametrized by
$
    (u^2-v^2, ii(u^2+v^2),2u v), quad
    (u,v) in CC^2 without {0}.
$
On it $Q_j=0$ cuts out the plane section $2x dot p_j=norm(p_j)^2$,
a smooth irreducible conic. In real orthogonal coordinates with
third axis parallel to $p_j$ this is $x_1^2+x_2^2=-norm(p_j)^2/4$
at $x_3=frac(norm(p_j),2)$. The conics are distinct by noncollinearity.
After removing them the cone remains connected. Each conic has
a point off the rest, and a small transverse loop there changes
exactly one sign, proving connectedness of $U$ and hence of $E_i$.

Here and below deleting a proper complex analytic subset of a
connected complex manifold leaves it connected. Locally one can
join points in a coordinate ball along a complex line, detouring
around isolated intersections. Chain such balls along a path.

#pagebreak()
= Simple contacts

On $E_i$ project to the $n-1$ other strengths
$b_j=r_j^3 lambda_j$. Write
$
 G_(b)(x)=sum_(j in J) frac(b_(j)(x-p_j),r_j^3).
$
The contact equation is $G_(b)(x)+lambda_i x=0$. Call a contact
simple if its derivative in $x$ along the null cone and in
$lambda_i$ is invertible. Equivalently the projection to $b$
is locally biholomorphic.

We exhibit a simple contact with $lambda_i!=0$. Use just two
other active labels $j,k$. In their real direction plane choose
an orthonormal basis $e,f$ and put $v=e+ii f$. Let $x=t v$
for generic nonzero complex $t$. Write $h_l=p_l dot v$ for
$l=j,k$. The two $h_l$ are independent over $RR$. Avoid the
finitely many $t$ at which some $Q_l$ vanishes or $x$ is on
the complex line through $p_j,p_k$. Choose distance signs and set
$
 b_j=r_j^3 h_k, quad b_k=-r_k^3 h_j .
$
Now $G_b$ lies in the complexified plane and is perpendicular
to $v$, hence parallel to $x$. It is nonzero by the choice of $t$.

For the tangent column in direction $v$, differentiate with
$b$ fixed and pair with $v$. The result is
$
 -3 h_j h_k (frac(h_j,Q_j)-frac(h_k,Q_k)) !=0 ,
$
since $Q_l=norm(p_l)^2-2t h_l$ for the two active labels.
The column for $lambda_i$ is $x$. The other tangent column,
in a real unit normal direction to the plane, is that normal
times $lambda_i+h_k-h_j$. This scalar cannot vanish, since the
balance would give $h_k p_j-h_j p_k=0$. The three columns are
therefore independent.

#pagebreak()
= A pole in the cubic coordinate

Suppose after cancellation $R_S$ has a pole along $D_i=0$.
Then $H_S$ has a pole of some order $l>=1$ along $E_i$,
with nonzero leading coefficient
$
         A=(r_i^l H_S)|_(E_i).
$
Indeed, if the denominator in (6) contains $D_i^h$ in reduced
form then $l=2h-bold(1)_(i in S)$. Generic points of $D_i=0$
occur here since $c!=0$, $L_i!=0$ and all other $D_j!=0$
on a dense open subset. Conversely the contact above with
$c=lambda_i+h_k-h_j!=0$ shows that this chart meets $E_i$.
The coefficient $A$ is holomorphic on $E_i$. In the original
Laurent expression the coefficients of all higher pole orders
vanish identically by connectedness and the identity theorem
in local coordinates.

At a simple contact with $lambda_i!=0$ use the local coordinates
$(r_i,b)$ and put $u=r_i lambda_i^(1/3)$ with a local cube root.
Then $(a_i,b)=(u^3,b)$. Suppose $b$ is real. For real nonzero
$a_i$ close to zero every branch in this chart is simple.
Indeed the map from the incidence to the strengths is locally
invertible at $u!=0$, and its vertical tangent is the kernel of
the derivative of the lift equations.

The estimate (3) holds at every simple lift over real strengths,
even if other lifts are singular or some strengths vanish, as long
as all $r_j!=0$. Continue that lift to nearby real inputs with full
fibers and use continuity. Thus for fixed real $b$ in this chart
the real part of $H_S$ stays bounded on all six rays $u^3 in RR$.

#pagebreak()
= What a real-part estimate sees

The leading term in $u$ is
$
                   u^(-l) lambda_i^(l/3) A ,
$
with the coefficient evaluated at the contact. The leading real
parts on the six rays must all vanish. If $3$ does not divide $l$,
multiplication by $exp(-ii pi l/3)$ takes any nonzero imaginary
number off the imaginary axis. Hence $A=0$ at such a contact.
If $3$ divides $l$ we know only
$
                  re(lambda_i^(l/3) A)=0 . quad (7)
$

In the special case $alpha_i>=-2$ the pole order is at most two,
since neither $a$ nor the other distance powers have poles here.
Thus it suffices to have a nonempty open patch of simple contacts
over real $b$ with $lambda_i!=0$. In coordinates $b$, vanishing of
$A$ on this real patch implies holomorphic vanishing on $E_i$ by
connectedness.

Such real patches exist already with the two active labels on
page six. On the chosen null line the ratio
$Q_j/Q_k$ is nonconstant fractional linear in $t$.
To have $b_j/b_k$ real it suffices that
$
        (Q_j/Q_k)^3 (h_k/h_j)^2 in RR_(>0).
$
We can avoid the finitely many excluded $t$ while arranging this,
then scale both strengths by a common nonzero number to make them
real. The simplicity check is unaffected and the inverse function
theorem supplies the patch.

For larger pole orders it would be incorrect to infer holomorphic
vanishing just from (7) on a real patch. We give the additional
argument next.

#pagebreak()
= Pairs with the same strengths

For $y in U$, let $B_y$ be the linear map from $b$ to the class
of $G_(b)(x)$ in $CC^3 / (CC x)$. It has rank two by affine spanning.
A point in $E_i$ amounts to $y$ and $b$ satisfying $B_y b=0$,
since $lambda_i$ is then unique. Consider pairs $y,w in U$ with
the stacked map of rank four. Over this open set put
$
    V={ (y,w,b) : B_y b=B_w b=0 }.
$
This is a vector bundle of rank $n-5$, of total dimension $n-1$.
It is connected if nonempty, by the deletion argument on page five
applied to $U times U$.

We need three simple contacts over the same $b$ for which every
pair has rank four. Take three copies of the witness on page six.
There are at least three inactive labels in $J$ since $n>=6$.
Choose the distance signs at three such labels by the respective
patterns
$
                   (+,+,+), quad (-,-,+), quad (-,+,-).
$
Keep every other sign fixed. This changes neither simplicity nor
the nonzero value of $lambda_i$.

In the common quotient $CC^3 / (CC v)$ the direction columns
are multiples of the images of $p_l$ for $l in J$. Any two of them
are independent unless the two labels are $j,k$. Indeed the
complexified plane of two independent real columns can contain
$v$ only if it contains both $e$ and $f$. By noncoplanarity this
requires exactly the original plane. For each pair of copies, the
two differing columns span the anti-diagonal of the two quotients.
One active column and the remaining unchanged one among the three
span the diagonal. The stack has rank four, as required.

#pagebreak()
= Eliminating the imaginary coefficient

Write $A'=A$ if $3$ does not divide $l$, and
$A'=lambda_i^(l/3) A$ otherwise. This is a holomorphic function on
$E_i$ compatible with conjugation because the original coefficients
are real. At every simple contact over real $b$ with $lambda_i!=0$
its real part vanishes. On $V$ we claim
$
              A'(y,b)+A'(w,b)=0 . quad (8)
$

There exist rank-four pairs with $w=overline(y)$. Otherwise
the rank defect would hold on that entire slice of $U times U$,
hence everywhere by the holomorphic identity theorem, contradicting
page nine. In detail the slice in local coordinates is
$(u+ii v,u-ii v)$ with real $u,v$, an invertible complex linear
change of the ordinary real slice. Apply uniqueness of power series
to the minors in local trivializations, then use connectedness.

In $V$ impose also real $b$. Near any such pair one can solve
for four entries of $b$ by an invertible minor. Real values of
the remaining entries give real solved entries by uniqueness under
conjugation. Thus these restrictions are again an ordinary real
slice in holomorphic coordinates. The failures of simplicity or of
$lambda_i!=0$ at either point form a proper analytic subset by
page nine. It cannot contain any open part of the real slice.
On the remaining open part (8) holds by conjugation, and hence
it holds identically on $V$.

Continue all three witnesses on page nine over a common open
neighborhood of their *complex* $b$. All pair ranks stay four.
The three pair sums (8) now imply $A'=0$ at every point of each
continuing contact. This is open vanishing on $E_i$ by simplicity.
It contradicts the nonzero leading coefficient. Thus no $D_i$
occurs in the reduced denominator in (6).

#pagebreak()
= The last degree constraint comes from a real site

It remains to treat the power of $c$ in (6). Suppose
$abs(S)>=3s$. We have proved
$
 H_S=r_S P_(S)(lambda), quad
 P_S=c^(abs(S)-3s)R_S, quad deg P_S=s ,
$
with $P_S$ a homogeneous polynomial. The identity extends to
$c=0$ as well. Indeed at fixed $x$ the equation $c x=Y$ on
$lambda$ admits vectors with $c=1$ by affine spanning. Perturb
$lambda$ with $x,r$ fixed, then take a limit.

For each label $i$ put $lambda=e_i+epsilon b$ with generic real
$b$ and $epsilon -> 0^+$. Use $x=Y/c$ and the positive distance
roots. Then $x$ tends to $p_i$ with nonzero velocity, so
$r_i$ is comparable to $epsilon$ while other radii tend to
nonzero values. We have $norm(a)=O(epsilon)$ by
$a_j=r_j^3 lambda_j$. This real lift is simple. The derivative of
the force in the spatial variables is
$
 sum_j lambda_j (I-3 v_j v_j^top), quad v_j=(x-p_j)/r_j .
$
Its first contribution at label $i$ has singular values bounded
away from zero, and the others are $O(epsilon)$. The remaining
distance equations have nonzero pivots $2r_j$.

Thus the real estimate of page seven gives
$
     abs(P_(S)(e_i+epsilon b))<=O(epsilon^(s-bold(1)_(i in S))).
$
For a nonzero homogeneous polynomial of degree $s$, the order
here at generic $b$ is $s-deg_(lambda_i) P_S$, by expanding in
powers of $lambda_i$. Therefore $P_S$ is multiaffine and uses
only labels in $S$.

#pagebreak()
= Sharpness and remaining exponents

If $abs(S)>3s$, the polynomial $P_S$ is divisible by $c$.
Every nonzero multiple of $c$ has positive degree in each
variable. Thus $S$ must contain every label. Multiaffinity then
forces the quotient by $c$ to be constant, since multiplying
by $c$ increases each separate degree by exactly one. This
would require $s=1$, $n-3s<=1$, impossible for $n>=6$.
At equality $abs(S)=3s$ multiaffinity gives precisely (4).

Conversely each term
$
         r_S product_(i in T) lambda_i
       = (product_(i in T) frac(a_i,r_i^2))
           product_(j in S without T) r_j
$
on the right of (4) is a test of this character. It has
$abs(H)<=C norm(a)^s$ even at complex strengths, by estimate
(7) of #mom. Indeed after scaling to maximum strength one,
use the lower bound on the normalized radii in $T$ and the
upper bound on the other $2s$ normalized radii. The normalization
powers cancel. This proves sharpness whenever $3s<=n$.

For $abs(S)<3s$ formula (6) with polynomial $R_S$ still holds.
The same site argument gives
$
       deg_(lambda_i) R_S <=3s-abs(S)+bold(1)_(i in S)
$
because $c$ stays near one and $R_S$ has degree $4s-abs(S)$.
We need no condition at $c=0$ on this rational presentation.
The original test remains defined there. There is no assumption
that several strengths cannot tend to zero together, or that the
lift cannot escape to infinity. Formula (6) accounts for all
homogeneity powers, and the proof excludes every possible
distance factor separately.

#pagebreak()
= Concentration of a test under sign changes

Write $N_d=sum_(j=0)^(min(d,n)) binom(n,j)$ for nonnegative
integral $d$. Any complex function $f$ of the signs with
Fourier degree at most $d$ satisfies
$
 max_sigma abs(f(sigma)) &<= N_d av_tau abs(f(tau)), \
 max_sigma abs(f(sigma))^2 &<= N_d av_tau abs(f(tau))^2 . quad (9)
$
Indeed it is reproduced by
$
 f(sigma)=av_tau f(tau)
      sum_(abs(S)<=d) chi_(S)(sigma) chi_(S)(tau).
$
Bound the kernel by $N_d$ for the first inequality and use
its mean square $N_d$ for the second.

Under (3) use $d=3s$ in (9) for
$
               f(sigma)=H(x,sigma r,sigma a)
$
at any lift. The same applies to its real part. It also applies
to the sum of $H$ or its real part on any fixed subcollection of
lifts transported by the same signs. For a complete signed trace
on a full fiber with (5), page three allows $d=s$.

If the real part is nonnegative, absolute values may be dropped
in the first inequality for that real part. For a signed test
one must retain the absolute value *inside* the average. We
obtain the same comparison with factor $N_(3s)$ for the sum of
absolute values over lifts and separately for the sum of modulus
squares, by summing the inequalities. The absolute values
themselves need not have low Fourier degree.

#pagebreak()
= Scope of the restriction

For $s=o(n)$ the factor $N_(3s)$ is $exp(o(n))$, by the binomial
bound $N_d<= (frac(e n,d))^d$ for $1<=d<=n$. For $d<=n/2$ this follows
by evaluating $(1+t)^n$ at $t=d/(n-d)$ and using
$(1-d/n)^(-(n-d))<=exp(d)$, with the endpoint $d=0$ separate.
For $d>n/2$ use $N_d<=2^n$ and monotonicity of $(frac(e n,d))^d$.
Thus the tests above cannot uniformly amplify one prescribed
lift by an exponential factor over its sign average at sublinear
strength degree.

One may use a common polynomial denominator $Q(a)$, positive
on the real unit sphere and invariant under individual sign changes.
Apply the argument to the numerator, with its degree. The
denominator cancels in (9). More generally if it varies under
the signs one must allow the corresponding ratios of denominators
in the comparison. Boundedness of the quotient on that sphere
gives boundedness of the numerator. A polynomial numerator of
degree at most $s$ need not be homogeneous for this application
on real unit inputs. Separate the two parities using $a$ and $-a$
with the same $x,r$, then homogenize each parity using powers
of $sum a_i^2$. This does not increase the degree past $s$ or
change those values.

The hypotheses do not concern thresholded polynomial signs or
tests allowed arbitrary strength dependence. They also leave open
detectors for which very negative terms are canceled by positive
ones on other complex lifts. A bound on the signed trace alone
does not give (3). The unbounded drift examples in #mom show
the distinction already for degree zero.
