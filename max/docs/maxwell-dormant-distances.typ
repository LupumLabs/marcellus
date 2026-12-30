#set document(title: "Depth of an inactive Coulomb contact")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 15.1pt, lang: "en")
#set par(leading: 0.72em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let co = link("maxwell-deep-cone.typ")[near-cone theorem]
#let ex = link("maxwell-exit-exceptions.typ")[exceptional set theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain estimate]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let wedge = $∧$
#let diam = math.op("diam")

= Depth without a contribution test

Take $n$ nonzero Coulomb charges under inverse
polynomial margins on the four site columns.
On a large component of a high Green level the
#co bounds contributions from charges of
extremely small modulus. A negligible contribution
can still be divided by an extremely small
distance cubed.

We bound the logarithmic distance itself. If
the real count is exponential, there are large
high components where every label with
$
              -log abs(q_j)<=exp(c n)
$
has logarithmic distance at most
$
                  exp(C (n+2)^(5/6) log^C (n+2)).
$
Here $c>0$ depends on the exponential rate of the
count. Charges smaller than this range are allowed
in any number. We give an alternative condition
in terms of the depths in the lower domain, and
a consequence for simultaneous truncations of
the field.

*Reason.* Deepening a contact forces a positive
probability of remaining on it until exit. The
signs are then almost fixed by the cone estimate.
Even if the probability is small and the signs
depend on the launch, the #ex bounds the total
length available for entering the contact.

All results here are on paper.

#pagebreak()
= Positions and levels

Use the setup of the #co with $n>=4$, $N=n+2$
and $A>=1$ fixed. The real sites $p_i$ are
in the unit ball in three dimensions. Each four
distinct columns among
$
                (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $N^(-A)$.
Use nonzero real or complex charges with
$abs(q_1)=max_i abs(q_i)=1$. Set
$
 D_i=-log abs(q_i), quad b_i=p_i-p_1, quad u=z dot z, \
 G_i=1-2b_i dot z+norm(b_i)^2 u=v_i^2!=0, quad v_1=1, \
 C_i=(z-u b_i,z times b_i), quad W_i=frac(q_i C_i,v_i^3), \
 H_S=sum_(i in S) W_i, quad H=sum_i W_i, quad d_i=-log abs(G_i).
$
Use bilinear products and Hermitian norms.
On the normalized polar curve of the #pa mark
one lift per off-site real equilibrium at
$z=(x-p_1)/norm(x-p_1)^2$, with positive roots.
In $Omega={norm(H)<r}$ for regular $1<r<2$ take
$g$ to be the sum of positive Green functions
with unit logarithmic poles at the marks.
We use the following estimates from the #pa
and #gc, with changing constants depending on $A$,
$
 norm(z)+max_i (abs(G_i)+norm(W_i))<=n^C, \
 d_i<=D_i+C log N, quad norm(H)<=r e^(-g).                 quad (1)
$
At most three $abs(G_i)$ can be below $n^(-C_0)$
for a suitable fixed $C_0$. A packet prescribes
one open half-plane through zero for each $v_i$.

#pagebreak()
= The depth comparison

Take $E=exp(C N^(5/6) log^C N)$ as in Theorem 1
of the #co, including its stronger diameter bound.
Let $F'>F>=2E$ be regular levels and put
$
            R=frac(F'-F,1+F) .
$
In a component $V$ of ${g>F}$ take any path
connected set $U subset {g>=F'}$ with
$
                   diam z(U)>exp(-sqrt(E)) .                quad (2)
$
For a label $j!=1$, let $M_j$ bound $d_j-E$
on every component of $V inter {d_j>E}$
meeting $U$. One may take $M_j=D_j+C log N$,
or a smaller positive bound if available.

*Theorem 1.* For $0<t<=E$, if $d_j>=E+t$
anywhere on $U$, then
$
          R<=n^C frac(M_j,t) (E+log^+ (1/t)) .               quad (3)
$
Here $log^+ x=max(0,log x)$ and $n$ is
sufficiently large in terms of $A$. In particular
$
              R>n^C M_j quad ==> quad d_j<2E
                                  quad "throughout" U .    quad (4)
$
There is no assumption on the other strengths.
No lower bound on $norm(W_j)$ is needed.

The comparison uses the ratio of the two Green
levels. A bound on the smaller level alone gives
no such conclusion by this proof.

#pagebreak()
= Remaining on a contact

Let $Q in U$ have $d_j (Q)>=E+t/2$. Run
Brownian motion from $Q$ up to exit from $V$
or first arrival at $d_j=E$. The function $d_j$
is harmonic and bounded for the given data on
$overline(V)$ since $G_j$ is holomorphic and
nonzero. The exit time from $V$ is almost surely
finite by relative compactness and smooth
boundary. At the stopped point $d_j-E$ is zero
on the inner wall and at most $M_j$ at exit by
continuity. Consequently
$
  "Pr"(d_j>E " through exit from " V)>=frac(t,2M_j).         quad (5)
$
This uses bounded optional stopping, counting
a tie as arrival at the wall.

On any of these paths, including at exit, take
$S$ all labels other than $j$. Then
$
    abs(G_j)<=e^(-E), quad
  norm(H_S wedge C_j)=norm(H wedge C_j)<=n^C e^(-F)<=e^(-E).
$
The #co at $P=E$ gives diameter at most
$exp(-sqrt(E))$ in $z$. By (1) and the polynomial
formula for $G_i$, every $G_i$ with
$abs(G_i (Q))>=n^(-C_0)$ stays in the disk of
radius $abs(G_i (Q))/10$ about $G_i (Q)$. Thus
$v_i$ remains in the half-plane centered on its
initial direction by continuity. At most three
remaining roots are covered using four open
half-planes each. One of at most $4^3$ packets
at exit has probability at least $t/(128 M_j)$.
This conclusion is pointwise in $Q$.

#pagebreak()
= Crossing the depth interval

The whole of $U$ cannot have $d_j>=E$.
Otherwise the same application of the #co
on paths between arbitrary points contradicts
(2). If $d_j>=E+t$ somewhere, the values of
$abs(G_j)$ on points of $U$ with $d_j>=E+t/2$
therefore include an interval of length
$
  e^(-E-t/2) (1-e^(-t/2))>=c e^(-2E) min(t,1).              quad (6)
$
Apply Theorem 1 of the #ex to the lower domain
${g>F}$, the high set ${g>=F'}$, the observable
$G_j$ of polynomial size, and probability
$t/(128M_j)$. Exit in that theorem from $Q$
is precisely exit from $V$. Taking moduli costs
at most twice the sum of radii in interval length.
By (5) and the packet conclusion, the length in
(6) is at most
$
              n^C 2^n exp(-frac(t R,n^C M_j)) .             quad (7)
$
Taking logarithms and using $E>=n$ gives (3).
Setting $t=E$ proves (4).

Only the part of the approach to $G_j=0$
in (6) is tested. In particular replacing $U$
by a disconnected set or asking only about
a single launch of very large depth would
remove the interval used here.

#pagebreak()
= A simultaneous cutoff

Fix $c>0$ and regular levels
$
             F>=e^(c n), quad F'>=e^(c n) F .
$
Take a component $U$ of ${g>F'}$ of diameter
in $z$ at least $n^(-C_1)$ with $C_1$ fixed.
Put $B=e^(c n/2)$ and enlarge $E$ if necessary
to include Theorem 2 of the #co.

*Theorem 2.* For all sufficiently large $n$
we have simultaneously on $overline(U)$
$
     d_j <= E(1+e^(-c n/3)) quad (D_j<=B) .                  quad (8)
$
For $10E<=X<=B$ set $S_X={j:D_j<=X}$. Then
$
             norm(H_(S_X))<=e^(-X/6)                       quad (9)
$
there, using the actual continued roots. Moreover
on a ball of radius $e^(-2E)$ in $z$ at each such
point, all terms of $H_(S_B)$ continue from their
values there. On these branches, for
$X<=Y<=B$, the Taylor coefficients at the center
satisfy
$
  norm([w^alpha](H_(S_Y)-H_(S_X))(z+w))<=e^(-X/2)
                    quad (abs(alpha)<=X/(20 E)) .           quad (10)
$
Use ordinary multivariate coefficients and total
order. This compares two truncations. We assert
no Taylor estimate in (10) for terms beyond $B$.

If the real count is $>=exp(delta n)$, $delta>0$
fixed, these hypotheses hold with $c=delta/4$
for components collectively carrying at least half the marks.
Indeed choose $F'$ by page ten of the #ex and a
regular $F$ between $e^(c n)$ and $2e^(c n)$.

#pagebreak()
= Proof of the cutoff

We have $R>=e^(c n)/3$. Take $t=E e^(-c n/3)$
in (3). For $D_j<=B$ choose $M_j=B+C log N$.
The right side of (3) is at most $n^C e^(5 c n/6)$
since $log^+ (1/t)<=c n/3$ and $E>=n$. This proves
(8) by continuity, including $j=1$ directly.

For (9) use Theorem 2 of the #co. If $D_j>X$
then $norm(W_j)<=exp(-min(D_j/5,B))<=e^(-X/5)$.
Also $norm(H)<=2e^(-F')$ by (1). Sum the errors
over at most $n$ terms. All estimates extend
to $overline(U)$ by continuity.

Finally for $D_j<=B$, (8) gives
$abs(G_j)>=e^(-1.1 E)$ at the center for large $n$.
On the closed polydisk $abs(w_k)<=e^(-2E)$ the
change in $G_j$ is bounded by $n^C e^(-2E)$.
Thus the required roots are holomorphic on a
neighborhood of the polydisk, with
$abs(G_j)>=e^(-1.2E)$. For $X<D_j<=Y$ the
corresponding $W_j$ has norm at most
$n^C exp(-X+1.8E)$ there. Sum and use Cauchy's
estimate to bound the left side of (10) by
$
              n^C exp(-X+1.8E+2E abs(alpha)).
$
For the stated orders this is at most $e^(-X/2)$.

The cutoff allows a very large range of strengths.
For labels beyond it the estimate on field terms
alone gives no derivative control. Neither the
distance bound nor the holomorphic extension has
been proved for those labels.
