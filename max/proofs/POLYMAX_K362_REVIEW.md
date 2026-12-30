# Stop the K362 sequence

**The unrestricted bound has not improved.** Write $M(n)$ for the maximum number of isolated physical equilibria on $n$ sites. Its upper bound remains [$10^{155}2^n n^2(\lfloor\sqrt n\rfloor+1)$](Max/Hypotheses/PolyMax/Challenge/Concentration/SquareRoot.lean#L45). There is no uniform base saving, proof of `Subexp`, or solution of `maxwell_conjecture.variants.polynomial_bound` here. I overstated progress by describing successive equivalent targets as closing a gap.

This is a mathematical assessment of `87c349c3..4f04d4a0` and the local fold and slope tests. It supersedes the recommendation to resume at K362. The range has 90 commits and 418 changed files. All [144 ledger entries from K232 through K375](Max/Hypotheses/PolyMax/Scratch/Maxima/Campaign/Ledger.lean#L1823) are pending review, including 116 marked proved, 20 conditional and 8 conjectures. Compilation does not confer review.

## Two results that end proposed shortcuts

* **K275–K276 rule out the advertised fractional shortening by K225 windows.** Under the fee $4\,\mathrm{fee}\le3n$, [the capacity is $8k\le9n$](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointWallCapacity.lean#L63) for distinct covered regular roots, counting all budgeted centers. For any fixed $D,B$, eventually [$Dk+Bn^2<M(n)$](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointWallLimit.lean#L36). This settles K229's capacity question and kills this use of the windows. K228 with a different way to preserve roots on a common smaller array remains open.
* **K280–K281 rule out treating the static minority as an easier estimate.** At all allowed levels $\ell\le18$ on the full witness, [the lower bound](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointGlobalKept.lean#L42) and [the upper bound](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointGlobalFraction.lean#L21) give
  $$2\mu\le |T|\le M,\qquad nM\le 2n\mu+140M+K n^{\max(56,3\ell+8)}.$$
  Hence $\mu/M\to1/2$ along any sequence where $M$ dominates every polynomial. A fixed saving from $M/2$ up to a polynomial error already [implies Polynomial Maxwell](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointGlobalFraction.lean#L84). A pair of signs in a cell does not identify a donor that actually connects them.

## 1. What is still unbounded

Fix [one prepared full maximizing witness](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointOrderTarget.lean#L20) and its receiver, bearing, original retained set $T$ and family $F$. Write $M=M(n)$ and $U$ for the subsequent [kept indices](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchRemainder.lean#L29). For $x,y\in U$, let $r_{xy}$ count the actual donors with mate $y$ after receipts at either end. The [bill](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchNet.lean#L21) is
$$
B_n=\sum_{x\in U}\left(\sum_{y\in U}\min(3,r_{xy})-6\right)_+
+\sum_{x,y\in U} e_{xy}.
$$
Here [$e_{xy}$](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointDoseNet.lean#L32) is $(r_{xy}-3)_+$ unless the linked and weak test pays it. Many donors sharing just one mate can give zero diversity and nearly $n$ excess at one root. Distinct mates can put nearly the whole cost in diversity. A quartet witnesses repetition. It is never the unit of the bill.

[The three test outcomes](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchReason.lean#L65) are per donor, endpoint and axis. A root can have several outcomes. The last three rows below refine `.noSignal`. High $S$ means $S\ge 2^{1-m}\sigma$. The two high-slope cases can overlap. Set $r_i=|x-p_i|$, $g=\min_i r_i$, $s_i=|q_i|/r_i^3$, $\sigma=\sum s_i$, $S=|\sum q_i/r_i^3|$, and $m=\lfloor n/(16(D+5))\rfloor$ for the fixed two-site constant $D$.

| Surviving case | What the test actually gives | Mechanism controlling a super-polynomial population? |
| --- | --- | --- |
| `.invisible` | The [normalized merge minor](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointOrderSides.lean#L44) is below $2^{-2n^{17}}\sigma^3$ on this axis. A different axis or the mate may still work. | **None.** Small cofactors can hide all directions. The strip demonstrates repeated physical connections before sparse removal. The distant mask below can hide an arbitrary regular inventory. |
| `.expensive` | A visible return has a pivotal pool. On a surviving trace [one named leader has capacity above twice demand](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchVerdict.lean#L65) at every valid probe on the axis. When leader and donor coincide, the component stays below time $1/2$. | **None.** The same label can appear at many points. Capacity is evaluated anew at each point. There is no sum bound across probes, no lower bound on common votes, and no gain from hitting the old summits. |
| `.noSignal` with $S<2^{1-m}\sigma$ | A visible donor has no pivotal sender in any pool omitting at most two senders. [Three fixed invisible names](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchTrio.lean#L47) dominate visible transfers in magnitude. The two-site signed margin fails at this precision. | **None.** The signed sum can cancel while the unsigned sum stays large. [K375's force pair and resolved-array exclusion](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointSignalArray.lean#L45) give no count in unresolved arrays. A force term is $r_i s_i$, so force rank gives no tail estimate. |
| High $S$ with [`NearNeutral`](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointSignalHub.lean#L30) | With $f=24n^2 2^{-n-1}\sigma$, one has $S\lvert\sum q_i\rvert\le nf\lvert q_j\rvert$ and $S^3\le(12n)^3\sigma s_j^2$. | **None.** `Ready.net` supplies nonvanishing. It gives no uniform ratio to $\lvert q_j\rvert$. A significant receiver contribution can occur at many roots. Removing that receiver while preserving a useful fraction of the full inventory is unproved. |
| High $S$ with several competing labels | Outside `NearNeutral`, [every leading sender is remote from a selected slope contributor](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointSignalGap.lean#L35). The remaining labels may live at very different radii. | **None.** Neither the shell separation nor the slab limits how many roots share such a configuration. Three sites still need a [small unsigned tail and a small field error](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointThreeSource.lean#L42), a signed margin and a near site. More sites can cancel collectively. |

### What the two local tests changed

The following is a record of two scratch experiments. The six local Lean files were discarded at retirement. Neither test contributed an unconditional saving.

**The common charge move pays zero incidences.** The test used `JointBatchSame.repeated` to keep the chosen unpaid donor in slot zero on the disjoint copies. At its actual fold $(q+t\delta,y)$, $\delta=\mathrm{merge}(q,i,j)-q=q_i(e_j-e_i)$, let $\rho(b)=C\langle v,F_b(y)\rangle$ for the axial cubic $C$ and unit kernel $v$. The local two-root side along the line through the fold is $s\rho(b)<0$. On the original ray the reading is $u\rho(b)-t\rho(\delta)$, with $t>0$ and $\rho(\delta)>0$. A nonnegative reading requires $\rho(b)>0$ and $u\ge t\rho(\delta)/\rho(b)$. A zero only tests a tangent plane. The single slot-zero transfer hits all its recorded peaks at distinct times, each a local $2\to0$ crossing. Reversing one supplies no net credit relative to $q$.

`Full` protects and exhausts the entire inventory locally. There is no quantitative radius. The first missing implication is from `Prepared`, `DeleteStart.Full` and the repeated `Trace` to enough **displaced birth crossings on one finite move from $q$**. Distinct new roots and losses elsewhere would then be required on that move. There is no counterexample here to that broader implication.

**The slope test has only polynomial scope.** At a no-signal root with $S\ge2^{1-m}\sigma$ and $W=(m+9)(D+4)+9$, at most two labels left by the geometric tests imply omitted unsigned slope at most $2^{-W-1}\sigma$. Removing the eligible roots $X$ costs at most $2n|U\cap X|=O(n^5)$ for the full bill and for the same-mate sum separately. I have no positive lower bound on newly covered incidences. On a surviving high-slope no-signal row, at least three remaining labels exceed $2^{-W-2}\sigma/n$ each, or exactly two do and both are farther than $2^m g$. Each must match the receiver-corrected projection or be deeper by a factor greater than $2^{\lfloor n/4\rfloor}$ than every leading sender. No bound on the population of either case follows.

## 2. An intermediate rate is possible in principle

The [fixed-coefficient K362 target](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchMidpoint.lean#L55) is equivalent to the public theorem. The underlying inequalities admit weaker conclusions. The following is a calculation on paper from the checked estimates.

Let $P_i$ be the maximum number of disjoint opposite pairs connected by transfer $i\to j$ on $T$, and $L$ the original dropped count. [The one-donor and summed inequalities](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointMixedMatch.lean#L51) use the full inventory to give
$$
M(n)-M(n-1)\le 2P_i+2L+1,\qquad L=O(M/n)+n^{O(1)}.
$$
This is where maximality matters. Every initial root is in the inventory, and distinct surviving ends of any one shortened array count against $M(n-1)$. The inequality forces many returns if growth is fast. It supplies no upper bound on returns. The bound on $L$ uses [the common bearing](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointMixedDropped.lean#L58) and [the polynomial crowding cost](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointPolynomialCrowd.lean#L51). For fixed campaign parameters, the comparison with the actual number of returning endpoints is
$$
B_n\le 2\sum_{i\ne j}P_i
\le B_n+(12H+4h+6)M+O(n^{60}+n^{56+a}).
$$
The left inequality follows by [charging each remaining user at most once](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchNet.lean#L33) per endpoint, [double counting $F$](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointMixedReuse.lean#L35), and [identifying the pool size with $\sum_iP_i$](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointMixedNetworkPrice.lean#L55). For the right inequality, [the preparation loss](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointCycleStarTarget.lean#L20) is at most $K n^{56+a}$ edges. The [star calculation](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchBudget.lean#L25) adds $6|T|$ for the caps, $4h|T|$ for weak pairs and $12H|T|$ for receipts. [The removed endpoints](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchRemainder.lean#L44) cost $O(n^{60})$. This comparison uses no hypothesized bound on $B_n$.

Consequently
$$
M(n)-M(n-1)\le \frac{B_n}{n-1}+O(M/n)+n^{O(1)}.
$$

| Desired consequence | Sufficient for one donor | Sufficient for the whole bill |
| --- | --- | --- |
| A base strictly below 2 | $P_i\le(1/4-\delta)M$ | $B_n\le(1/2-\delta)(n-1)M$ |
| `Subexp` | $P_i=o(M)$ | $B_n=o(nM)$ |
| Polynomial | $P_i=O(M/n)$ | $B_n=O(M)$ |

Each entry allows an additional fixed polynomial, on one qualifying witness at each sufficiently large size. Here $\delta>0$ is fixed. If the coefficient of $M$ in the increment is at most $c+o(1)$, $0<c<1$, rearranging gives any exponential base greater than $1/(1-c)$ by absorbing the polynomial into a geometric sum. For instance, $P_i\le0.24 M+\mathrm{poly}(n)$ would give $O(1.95^n)$. A vanishing coefficient gives every base above one. A coefficient $O(1/n)$ gives a polynomial by iteration.

**The gap is in the leading fraction.** There are at most $M/2$ pairs per donor. Even crediting the caps, a row with $r\le n-1$ users contributes at most $(r-3)_+$, since at least $\min(r,3)$ go into its capped count. This gives $B_n\le(n-4)M$ for $n\ge4$, still close to twice the base-saving threshold. Any one uncontrolled regime could consume that allowance. A global estimate on their sum would suffice.

Even a prefactor improvement requires precision. If the **entire** increment estimate, including the dropped roots and receipts, had coefficient $1/2+c/n$ on $M$ plus a fixed polynomial, iteration would give $O(2^n n^{2c})$ since $(1/2-c/n)^{-1}=2(1+2c/n+O(n^{-2}))$. Improving $5/2$ this way requires $c<5/4$. There is no such estimate.

To see the limitation of counting alone, take an even number $M\ge 2(n-1)$ of abstract starts, half of each sign. Let every donor use the same perfect matching and assume no receipts or weak-pair payments. Then $B_n=(n-4)M$, all in same-mate excess. Using $n-1$ disjoint cyclic matchings between the two sign classes instead gives $B_n=(n-7)M$ for large $n$, all in diversity. These examples test the incidence arithmetic only. They do not realize Coulomb trajectories or satisfy the campaign's geometric hypotheses.

### Where a global argument would have to enter

Suppose $\lambda=\limsup M(n)^{1/n}>1$. Fix $1<b<\lambda$ and take successive record highs of $M(n)/b^n$. Infinitely many exist. At every such record, $M(t)\le b^{t-n}M(n)$ for every $1\le t<n$. The polynomial errors are negligible there. On **every** prepared witness at these sizes,
$$
\frac{P_i}{M}\ge\frac{1-b^{-1}}2-O(1/n)\quad\text{for every donor},\qquad
\frac{B_n}{(n-1)M}\ge 1-b^{-1}-O(1/n).
$$
Thus if the true base were two, the obstruction would persist up to arbitrarily close to a quarter of $M$ in pairs per donor and half of all incidences, even after every current polynomial exclusion. This is a conditional lower bound. It gives no evidence for the existence of exponential examples.

The [batch step](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchGate.lean#L23) uses one common array of $t\le3n/4$ sites and gives $M(n)\le L_n(M(t)+C n^{55})$. At a record this demands $L_n\ge(1-o(1))b^{n/4}$. Conversely $L_n\le2^{\alpha n}$ for fixed $\alpha<1/4$ at all large sizes would force $\lambda\le2^{4\alpha}<2$. [Subexponential losses suffice for `Subexp`](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointBatchSubexp.lean#L49). There is no proof of the required coverage by distinct voters on the same deletion.

## 3. Why I recommend stopping

**The strip is a genuine local obstruction.** [R200](Max/Hypotheses/PolyMax/Scratch/Resolution/BranchPairsRaySendMatched.lean#L66) has at least $m-3$ connected pairs for each of $2m$ tested donors on one bearing, before sparse removal. The matching can vary. Its selected $2m$ roots on $2m+2$ sites are too few for the full inventory and [all are removed by sparsity](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointMixedStrip.lean#L71). Maximality of the entire strip array is unknown. The construction refutes treating physical connection and a common bearing as a scarcity principle. It supplies no counterexample to K231 or K362.

**The distant tetrahedron defeats a purely local count even at very fine precision.** [The checked construction](Max/Hypotheses/PolyMax/Occupancy.lean#L53) puts continuations of any finite selection of regular roots into one relative small-field component with four extra positive charges. Here is a further calculation on paper. Take unit regular tetrahedron vectors $u_a$, sites $Ru_a$ and charges $A R^3$. On any fixed bounded region, $\sum u_a=0$ and $\sum u_a u_a^\top=4I/3$ cancel the constant and linear terms of their field. For fixed $A$ the added field and its derivative are $O(A/R)$ there, while the added unsigned slope tends to $4A$. The selected roots persist. Choose $A$ large first, then $R$ large. Every normalized merge vector has [norm at most one](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointOrderCharge.lean#L83), so every cofactor reading divided by $\sigma^2$ can be made smaller than the visibility threshold, simultaneously on the selection. Each of the four new labels can carry almost a quarter of $\sigma$, so even the best three-site support leaves a large unsigned tail.

Add a second tetrahedron with charges $-A R^3$ on distinct directions at the same radius. The combined added signed slope tends to zero and the added unsigned slope to $8A$. This makes $S/\sigma$ arbitrarily small. Placing the second tetrahedron at radius $2R$ keeps zero added net charge and gives added slopes tending to $7A/2$ signed and $9A/2$ unsigned. In the latter case the largest receiver has $s_j\ge A/8-o(1)$ and the two `NearNeutral` inequalities hold for large $R$. Strict inequalities and regular roots persist under small perturbations, so [`Ready` can be imposed](Max/Hypotheses/PolyMax/Scratch/Diagonal/JointWeakDeleteGeneric.lean#L92). Consequently a bound on **all regular roots invisible on every axis for every donor transfer** of a `Ready` array would already bound an arbitrary regular selection with four extra sites, using just the positive tetrahedron. A bound on actual unpaid returns has a different hypothesis. These static examples establish neither `Full` nor membership in a surviving return. Their hidden directions do not provide an example of a visible `.noSignal` or `.expensive` trace.

At a record, roots inherited injectively from one common $(n-4)$-site array account for at most $b^{-4}M(n)$. That is the useful distinction supplied by the global maximum. The missing step is to recognize a comparably large family with **one common deletion and distinct surviving roots**, or to show a deficit in actual returns. The local tests give neither. Different deletions for different roots cannot spend the same smaller inventory.

**I have no non-circular population mechanism for any of the five regimes.** Stop this branch and preserve the two negative results. I would reopen it only for an argument that quantitatively changes the returned fraction or the size of a common surviving inventory. The present work does not justify another round of formalization.
