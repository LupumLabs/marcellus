# Arithmetic certificates

Use the decision you need to choose a proof entry point. The links below
refer to authored modules. Run commands from the repository root unless
the example changes directory.

## Which claims does the verifier establish?

| Decision | Lean entry point | Required evidence |
| --- | --- | --- |
| Construct a two-vector certificate for four logarithms | [constructExact_spec and cover_bound](Max/Arithmetic/FourLogFareySubmission.lean) | Captured signed inputs and budget. The cover has at most 2,033 lines. |
| Test one determinant threshold on a natural grid | [searchBox_iff](Max/Arithmetic/DyadicExchangeFast.lean) | Fixed bases, ordered rows and a threshold. The search covers a finite evaluation box. |
| Certify sharp depth on a polynomial disc | [sharp_on_disc](Max/Arithmetic/DyadicPackedRefinement.lean) | Complete box coverage, integer lifts, a row transform and one selected normalized minor. |
| Eliminate competing slopes | [universal_nine](Max/Arithmetic/DyadicDominance.lean) | Three ordinate powers, complete rows and V ≥ 3. One common slope suffices at every order. |
| Certify a universal threshold from blocks | [universal_of_replays](Max/Arithmetic/DyadicBlockRefinement.lean) | One successful raw replay at nine for every order from 1 through K, using the same U > 1 satisfying ν₂(U−1) = V. |
| Delete the quadratic term at slope nine | [deletion_criterion](Max/Arithmetic/DyadicDeletionExact.lean) | Positive order, V ≥ 4 or V = 3 with even order. |
| Locate the first stable depth at slope nine | [stable_iff and bound_iff](Max/Arithmetic/DyadicJetEndpoint.lean) | Positive order n and V ≥ 3. No samples required. |
| Bound exceptional depths | [exceptional_budget](Max/Arithmetic/DyadicPencilBudget.lean) | Order n ≥ 1 and depth V ≥ 3. At most 3n distinct integer depths have a tie. |
| Check concavity | [universal_concave](Max/Arithmetic/DyadicDeletionExact.lean) | Every prefix and every center V ≥ 4. |
| Minimize unrestricted integer readings | [subgroup_minimum](Max/Arithmetic/SeparatingReadings.lean) | A finite residual subgroup in a finite product of copies of ℚ/D. Its largest prime-torsion dimension is necessary and sufficient. |
| Correct faulty mixed readings | [exists_correcting_mixed_iff](Max/Arithmetic/RobustReadings.lean) | A finite separating family of additive readings from a finite abelian group into a common quotient ℚ/D, plus the allowed patterns of erasures and errors. |

The minimum above allows arbitrary integer mixtures. The proof chooses local
readings and combines them by the Chinese remainder theorem. Coefficients
can be taken below the product of the distinct prime divisors of the
group order. Sensor placement, sparsity and coefficient costs would change
the optimization problem.

## How many readings tolerate faults?

Throughout this section, start with finitely many additive readings that
separate a finite abelian group. Each returns a scalar in the same additive
quotient ℚ/D. Allow arbitrary integer mixtures of these readings.

Two explanations of a received vector must identify the same group
element. They share the erased positions and can disagree on which other
positions are corrupt. Keep the rows trusted by both explanations.
[Robust recovery](Max/Arithmetic/RobustReadings.lean) is possible exactly
when, at each prime p dividing the group order, a single linear encoder of
dimension equal to the p-torsion rank is injective on every required set
of such rows. CRT combines these encoders with the same coefficient bound
as above. This proves unique recovery and existence of a bounded mix.
It leaves construction costs and decoding to the implementation.

At maximum rank two, let p be the smallest prime attaining that rank.
[Color the rows](Max/Arithmetic/RobustReadingsPlane.lean) with p + 1 colors.
A mix exists exactly when each required set can be made to contain two
different colors simultaneously. With u known erasures and t arbitrary
errors, k readings suffice exactly when (p + 1)(u + 2t + 1) ≤ pk.
For p = 3, zero erasures and two errors, seven suffice and six fail.
The [vector control](Max/Arithmetic/RobustReadingsPlane.lean) shows why the
codomain matters. If one reading can return both coordinates of (ℤ/3ℤ)²,
five repetitions already correct two errors.

These results concern fixed integer mixtures. For sequential yes/no
experiments on a single unknown ladder, the
[harmonic lift budgets](README.md#identifying-a-harmonic-ladder-with-feedback)
depend on when the next probes can use the earlier answers.

## Why one slope works

For any odd integer g and U > 1, [adjacent](Max/Arithmetic/DyadicRestriction.lean)
proves that squaring g cannot decrease a block depth. Restricting x to
even values scales each degree-i row by 2ⁱ and squares g. The proof bounds
the index of this restriction from below by the entire row cost.

The [reflection argument](Max/Arithmetic/DyadicReflection.lean) uses
[integer columns](Max/Arithmetic/DyadicJetPair.lean) with two independent
abscissas and one shared branch label. Modulo the sum of the two shifts,
a step along one axis equals a negative step along the other. The
[shift determinant](Max/Arithmetic/DyadicJetPairShift.lean) has depth 3n².
Reflection consumes 3n bits and counts the relative index twice, leaving
at least 3n(n−1)/2 bits per restriction. This avoids computing a tensor
kernel or assuming a formula for the absolute depth.

For a prefix of length K, [restricted_iff](Max/Arithmetic/DyadicDominance.lean)
accounts for 3d times the binomial coefficient (K+1 choose 3) when x is
restricted to multiples of 2ᵈ. At V ≥ d+3, the first block alone gives a
gap of 3d between nine and 9^(2^d). For a nonempty prefix and positive d
this gives strict dominance. The [exact universal threshold](Max/Arithmetic/DyadicUniversalProfile.lean)
sums the slope-nine block depths and the free-variable factorial costs.

## Replay and trust boundary

For order n, a block has 3n rows indexed by 0 ≤ i < n and 0 ≤ ℓ < 3.
An entry is `x^i (g^x U^z)^ℓ`. Depth is the
exponent of two in the determinant, with infinite depth for zero. A family
bound means **every** determinant is divisible by the specified power.
A single minor at that depth establishes sharpness once the bound holds.

1. A producer can search at arbitrary precision. Keep its chosen bases,
   ordered rows, column indices, row transform H and per-row scales together.
   The producer and its pivot choices need no correctness assumption.
   For raw blocks, generate the rectangle 0 ≤ x < 3n and 0 ≤ z < 3 with
   [dyadic_block_entry](../crates/max-arith/src/dyadic.rs). The
   [residue theorem](Max/Arithmetic/DyadicResidueRefinement.lean) allows
   bases reduced modulo 2¹²⁸. The coordinates and exponents must be exact.
2. For each transformed row and **every** generator in the same box,
   [verify_dyadic_row_parity](../crates/max-arith/src/dyadic.rs) checks
   divisibility and returns the quotient bit. Signed values are supplied
   modulo 2¹²⁸. The limits are 30 entries and a scale of 127 per row.
   The sum of scales may exceed 127. Raw blocks fit through order ten.
3. Pack H modulo two and the selected minor of the returned bits separately.
   Supply each matrix by rows and its proposed inverse by columns. Coordinate
   zero is the low bit. [verify_spec](Max/Arithmetic/BinaryInverseRefinement.lean)
   checks the captured verifier for dimensions 1 through 128, zero padding
   and the entire identity product. Each product uses
   [binary_dot](Max/Arithmetic/BinaryDotRefinement.lean).
4. Bind these bit rows to the actual matrices and the word slices to their
   integer lifts. [BlockReplay](Max/Arithmetic/DyadicBlockRefinement.lean)
   requires a row bijection, a generated entry for every slot, acceptance
   of every parity check, and both packed inverses. The selected columns
   index that same table. A single call cannot certify coverage.
   No inverse is trusted, and a failed inverse check cannot prove singularity.

An accepted zero parity is valid data. Reject means this submission failed.
Overflow means the bounded verifier cannot decide it. Neither failure proves
that another certificate cannot succeed. Resolve each pivot before adding
its depth. The captured arithmetic leaves arbitrary-width search outside
the runtime.

The scalar check at depth V of U−1 also decides coefficientwise divisibility
after replacing U by U + 2^(V+b) X when V ≥ 2 and the number of ordinate
powers is at most 2^(b+1). See [search_disc_iff](Max/Arithmetic/DyadicRadiusSearch.lean).
For three powers b = 1 suffices. [exact_radius](Max/Arithmetic/DyadicRadiusSharp.lean)
shows that extending the uniform cutoff fails already on Vandermonde grids.

## What the counterexamples rule out

- **Affine extrapolation.** The [eighteen-column witness](Max/Arithmetic/DyadicWitnessProfile.lean)
  defeats the formula from depth nine on. Slope dominance is a separate claim.
  At twelve the [boundary reduction](Max/Arithmetic/DyadicCompetingSlope.lean)
  yields six rows, including padding for short blocks. The
  [exact loss](Max/Arithmetic/DyadicDefect.lean) has period 1,024. Orders
  1,023 and 1,025 refute the eight-residue rule.
- **Reusing the depth-twelve comparison.** At depth thirteen and order four,
  [the exact thresholds](Max/Arithmetic/DyadicThirteen.lean) are 110 at nine
  and 126 at 81. The affine comparison requires 128. Reflection bypasses
  this failed separator. For absolute depths,
  [progression certificates](Max/Arithmetic/DyadicProgression.lean) need
  4h²+1 samples per fixed target once the degree-h graph grading is proved.
- **Monotone layer surplus.** At depth twelve the [exact block depths](Max/Arithmetic/DyadicLayer.lean)
  at orders four and five are 106 and 153 for nine, 122 and 167 for 81.
  The surplus falls from 16 to 14. A lower bound on the whole block need
  not hold separately on every successive layer.
- **Inferring equality of spans from equality of indices.** Write A and B
  for the scaled linear and quadratic columns at the same abscissa. At
  order three and depth four, the [coupled and simplified spans](Max/Arithmetic/DyadicIndexThree.lean)
  have depth 39. The coupled list uses A+B, the simplified list uses A,
  and both include the value columns and 2B. Neither span contains the
  other even after allowing odd denominators. Allowing A and B independently
  gives their sum, the ambient span of depth 37. The Rust test
  `order_three_depth_four_replay` uses the raw nine-point witness.
- **Concavity from the generator shapes alone.** A [fixed-lattice family](Max/Arithmetic/DyadicIndex.lean)
  has three consecutive depths 3k+1, 3k+1 and 3k+2 for every k ≥ 3.
  It loses translation stability. The original slope-nine lattice has
  stronger guarantees below.

## When deletion is safe

For every positive order n at slope nine, [deletion_criterion](Max/Arithmetic/DyadicDeletionExact.lean)
preserves all determinant divisibility tests for V ≥ 4. At
[depth three](Max/Arithmetic/DyadicDeletionThree.lean) it succeeds exactly
at even orders. At odd orders the coupled depth is one higher.
Equality of the thresholds does not assert equality of the lattices.

The [weighted coefficient envelope](Max/Arithmetic/DyadicPencilWeighted.lean)
is exact for V ≥ 4, including ties between active coefficients. The
[universal threshold](Max/Arithmetic/DyadicDeletionExact.lean) sums those
bounds and the factorial costs. At V = 3 add ⌈K/2⌉ for a prefix of length K.
Every block and every prefix is concave at every center V ≥ 4. At center
four the depth-three correction matters. The [shallow formula](Max/Arithmetic/DyadicBlock.lean)
reduces the midpoint inequality to 2·gain(n,1) ≤ gain(n,2).

### Why dilation works

Reduce the [integral ambient lattice](Max/Arithmetic/DyadicPencilColumns.lean)
S modulo L + 2S, where L is the value span. Write α and β for the linear
and quadratic classes, X for translation minus identity, and h = 2^V.
[Shear dominance](Max/Arithmetic/DyadicDeletionShear.lean) asks whether
X^k killing α + bβ forces it to kill β. This is equivalent to deletion.

Suppose k + 2 ≤ n. The [outer jet relation](Max/Arithmetic/DyadicDeletionIterates.lean)
puts 2hT in the ideal generated by Xⁿ and (X − 80)ⁿ, with T congruent
to X^k modulo two. [Substitute 10X](Max/Arithmetic/DyadicDeletionDilation.lean).
The generators acquire a factor of 10ⁿ and the second node moves to 8.
Write T(10X) = 2^m H with H primitive at two. The coefficient at k
forces m ≤ k. Every coefficient above m is even in H. The two spare
bits give an integral relation

    (h/2) H = (X − 8)ⁿ D + Xⁿ S₀.

It lifts to XⁿDα + Hβ = 0 in the binary quotient. The original shear
relation and Xⁿβ = 0 imply Xⁿα = 0. Thus H kills β. Its first odd
coefficient can occur earlier than k, which only shortens the orbit.
For the last step use the [second difference](Max/Arithmetic/DyadicDeletionDifference.lean)
off the period and [full shear length](Max/Arithmetic/DyadicDeletionPeriodic.lean)
on the period.

The earlier [cofactor comparison](Max/Arithmetic/DyadicDeletionDifferenceBounds.lean)
proves the stronger survival estimate through depth fourteen. Its
[limits](Max/Arithmetic/DyadicDeletionLimits.lean) explain why dilation
transfers a relation instead of excluding it.

- At depth fifteen and order three, D = 32(X + 8) and E = 8(X + 80)
  pass the separate tests at step one but fail the common equation.
- For V ≥ 23 and n = 3 + j·2^(2V−5), the linear length is at most n−2.
  The quadratic length is n−3 and deletion still succeeds.

## Which information repeats with order?

Fix V ≥ 3 and T = 2^(2V−5). Increasing n by T multiplies every binary
[relation between the marked columns](Max/Arithmetic/DyadicPencilRelations.lean)
by X^T, where X acts as translation minus identity. The converse strips
this common factor. A [second difference](Max/Arithmetic/DyadicPencilReturn.lean)
at the three nodes saves two bits in the period exponent. The three
orbit lengths each grow by T. The quotient dimension grows by 2T and
[both quotient costs](Max/Arithmetic/DyadicPencilReturnCost.lean) grow by T.

For V ≥ 4 the [quadratic length](Max/Arithmetic/DyadicDeletionDifference.lean)
equals n exactly when T divides n. Otherwise it drops by at least one,
and by at least two for even n. Consequently T is the
[least common step](Max/Arithmetic/DyadicPencilReturnSharp.lean) for the
quadratic and coupled lengths, including depth three where the coupled
length forces the step. The deletion decision itself is constant for V ≥ 4
and depends only on parity at V = 3.

The [prefix gap](Max/Arithmetic/DyadicPrefixGap.lean) is the universal
depth minus the sum of the coefficient bounds and factorial costs.
Write K = jT + r with 0 ≤ r < T. The gap at K is j times the gap at T
plus the gap at r. A bounded gap forces exactness everywhere. At depth
three the gap is ⌈K/2⌉. Exactness at one full period at each neighboring
depth suffices for concavity of every prefix at that center.

A [captured replay](Max/Arithmetic/DyadicGapRefinement.lean) at order n
certifies the correction to the weighted coefficient bound at any positive
order m congruent to n modulo T. Both bases must have the same depth V
of U−1. The target still needs its own coefficient bound. Only the
representative has to fit the replay limits. At V = 5 the period is 32,
so the order-ten capacity alone cannot cover every residue.

## How many lattices share the deletion threshold?

In the binary quotient above, replace the middle generator by
α + F(X)β for any binary polynomial F. Take its forward differences and
lift their span back to the ambient lattice. This keeps the value columns
and doubles of all ambient columns. [Zero and one](Max/Arithmetic/DyadicFilterLattice.lean)
recover the simplified list and the additive ordinate grid respectively.

At positive order n and V ≥ 3, only the
[constant coefficient](Max/Arithmetic/DyadicFilter.lean) affects the
index. Write s for the simplified list's cost in bits above the ambient
depth. Wherever deletion holds, the first s coefficients label exactly
2^s pairwise incomparable lattices, all with the original threshold.
For V ≥ 4 the count reaches 2^n exactly at multiples of the rank period T.
At V = 4 and n = 8 this gives 256 lattices.

[Pooling columns](Max/Arithmetic/DyadicFilterLattice.lean) can lose that
divisibility. Choose any one filter in a nonempty family. The pooled
threshold retains k bits above the ambient depth exactly when that filter
costs at least k bits and every filter agrees with it in degrees below k.
For example, mixing zero and one leaves only the ambient depth. This
rule includes V = 3 at odd orders, where a zero constant costs n−1 bits
and a one costs n.

## How many translation-stable lattices are there?

Keep all value columns and doubles of ambient columns. Among sublattices
of S containing these columns and closed under translation, count those
whose exact determinant threshold is k bits above the ambient depth.
For n ≥ 1 and V ≥ 3 write p for the orbit length of α, s for the
simplified cost and D = p + s for the binary quotient dimension.
The [count](Max/Arithmetic/DyadicStableLattice.lean) is

    2^(1 + min(k, s, D − k)) − 1     for 0 ≤ k ≤ D.

There are none at higher cost. The maximum occurs exactly on s ≤ k ≤ p.
Both the simplified and coupled thresholds attain it, even when the
two thresholds differ at depth three. The underlying
[invariant subspace count](Max/Arithmetic/DyadicStablePencil.lean)
works over any finite field for two nilpotent orbits spanning the space.
Their intersection may be nonzero.

Where deletion holds, 2^s filters and 2^s − 1 other lattices attain the
common threshold. At V = 4 and n = 8 that gives 256 and 255 respectively.
For s > 0 a [single containment test](Max/Arithmetic/DyadicStableFilter.lean)
distinguishes them. Lift the sum of the orbits of Xα and β to an
index-two lattice. It contains all the nonfilters at this cost and
none of the filters. More generally, if a stable lattice at cost k
contains the filtered span for F, it equals the sum of the filtered
spans for F and F + X^k. This last statement also covers failed deletion.

Write C(n,k) for the count at fixed V. At k = n it reaches 2^(n+1) − 1
exactly when T divides n. A shift t satisfies

    C(n+t,k+t) + 1 = 2^t (C(n,k) + 1)

for all positive n and 0 ≤ k ≤ D exactly when T divides t. Thus the
counts recover the least rank period T = 2^(2V−5), including at V = 3.

[Pooling arbitrary stable lattices](Max/Arithmetic/DyadicStablePooling.lean)
also needs only two members. For any nonempty family, even an infinite
one, two of its members generate its entire sum. They may coincide.
Thus a determinant bound holds for the pool exactly when it holds for
each pair. This requires neither filters nor a common starting cost.
In the binary quotient the sum U has at most two dimensions modulo XU.
Choose members spanning those dimensions and use nilpotence to recover U.

Build with `lake build Max.Arithmetic.DyadicStablePooling`.

## When can two replays certify every greater depth?

Fix a positive order n and write D(V) for its actual threshold at slope
nine. Restricting to z = 0 gives the [exact ceiling](Max/Arithmetic/DyadicValueDepth.lean)

    L = 10n² + 3 ∑ (ν₂(i!) for 0 ≤ i < n).

The Newton basis uses the n copies of each node in turn. Its three
diagonal blocks contribute the factorial terms and the pairwise differences
8, 80 and 72 contribute 10n². Every column agrees with its z = 0 version
modulo 2^L once V ≥ L. This gives a sufficient depth for stabilization.

Take [two accepted block replays](Max/Arithmetic/DyadicPlateauRefinement.lean)
at V ≥ 3 and V + 1, with totals a and b. If b ≤ a + 1, then
[concavity and integrality](Max/Arithmetic/DyadicPlateau.lean) force

    D(W) = min(L, a + W − V)    for all W ≥ V.

Equal totals imply a = L. If b = a + 1 the first stable depth is
exactly V + (L − a). Only the two sample replays must fit the captured
word sizes. The target needs its depth and no new coefficient calculation.

## Where does the plateau start at slope nine?

For positive order n, [stable_iff](Max/Arithmetic/DyadicJetEndpoint.lean)
gives D(V) = L exactly when V ≥ S(n), for every V ≥ 3. Order one starts
at three. For n ≥ 2 the first stable depth is

    S(n) = 11n − 5 − popcount(n − 1) − 2(n mod 2).

[Integral interpolation](Max/Arithmetic/DyadicJetReciprocal.lean) translates
to the last node and rescales by −720. The two factors become geometric
series with ratios 9 and 10. A [carry bound](Max/Arithmetic/DyadicJetNumerator.lean)
leaves only four summands to check modulo eight relative to the central
binomial coefficient. At order three the sum is 1896, two bits deeper
than the central term 486. The correction moves the breakpoint from 27 to 25.

For n ≥ 2 the last projector costs S + 1 bits. The [middle separator](Max/Arithmetic/DyadicDeletionCutoff.lean)
costs at most 9n − 3, already affordable at S − 1. An
[odd relative index](Max/Arithmetic/DyadicJetPlateau.lean) is what converts
equal determinant depths back into integral interpolation after odd scaling.
The proof uses deletion only at V ≥ 4. At order one it starts directly
from the coupled depth at three.

### Computing the breakpoint

[`max_arith::dyadic_jet_onset`](../crates/max-arith/src/dyadic.rs)
returns `None` for zero and `Some(S)` for every positive `u64` order.
Compare S with the proposed depth V in `u128`. For example, at order
three `Some(25)` certifies stabilization at 25 and rules it out at 24.

The pinned backend treats `count_ones` as opaque. The captured loop
instead sums the digits in at most 64 iterations. The sum of the
accumulator and remaining word never increases. [onset_spec and
onset_threshold](Max/Arithmetic/DyadicJetCapture.lean) prove termination,
exact widening, and both directions of the original determinant test.
Only the order needs to fit the input word.

## How far apart are the leading projector exponents?

Write m = n − 1 and p = popcount(m). Reverse the rows of the last
projector’s reciprocal block, clear 11n − 4 bits and drop odd row and
column factors. Its [integer entries](Max/Arithmetic/DyadicJetConvolution.lean)
at row i and column j are 16^t N_(m−t), with t = i + j, zero for t > m.
Here N is the convolution of the two geometric powers above.

For m ≥ 1 the least entry depth is p + 2(n mod 2). The least
[two-minor depth](Max/Arithmetic/DyadicJetPairMinor.lean) is 2p + 6.
For m ≥ 3 the least [three-minor depth](Max/Arithmetic/DyadicJetGaps.lean)
exceeds their sum by 14 + ν₂(m). Thus the gaps from the first exponent
are 6 − 4(n mod 2) and 14 + ν₂(m).

At odd order, [differencing](Max/Arithmetic/DyadicJetDifferences.lean)
consecutive columns exposes ν₂(m). Starting with a repeated column
lets the [bound](Max/Arithmetic/DyadicJetThirdMinor.lean) reach every
triple, even with skipped columns. Differencing both ways at the
[corner](Max/Arithmetic/DyadicJetCorner.lean) leaves one term of
strictly least depth. At [even order](Max/Arithmetic/DyadicJetEvenMinor.lean)
the distance-three entry supplies the witness.

These minor theorems concern the last projector block. Transferring the
gaps to the marked sum requires a separate argument. At n = 3 the
projector corner has depth 24. Extending the formula would give 26.

### Can the marked problem split integrally?

Subtracting the identity from the mark changes no denominator class.
In the coordinate q = (s − 8)/9 the centered outputs are −f, 0 and f
at the jets −8/9, 0 and 8. The [reciprocal coordinate](Max/Arithmetic/DyadicJetSymmetry.lean)
t = q²/(1+q) sends both outer nodes to 64/9. Their order has basis 1, q
over the scalar order generated by t. The inverse of 1+q is integral,
so the change of coordinates works at two without averaging conjugates.

The [three congruences](Max/Arithmetic/DyadicJetSymmetryNodes.lean)
force the interpolant to have a factor qⁿ. For n = 2k+1, `odd_split`
identifies the quotient of inputs by those admitting an integral output
with two scalar denominator images. The multipliers are F and (t+4)F
in the order-n jet at 64/9, where (tᵏF)²t(t+4) = 1 with the prescribed
outer signs. For n = 2k, `even_test` retains a coupling term. In input
coordinates a + bq, put u = a − 2b. Both tFu and F(2u + (t+4)b)
must be integral. To eliminate the even coupling, consider a
[block tridiagonal chain](Max/Arithmetic/DyadicJetElimination.lean).
Its normalized diagonal blocks have rows (u, 0) and (2, u+4), with
u ≡ 64 modulo 128. The block at i has scale dᵢ, and the edge to i+1
has scale dᵢ₊₁ on both sides. Work over a commutative ring where
every 1 + 2x is a unit. If 2¹³dᵢ divides dᵢ₊₁, integral shears clear
the neighboring couplings. Invertible row and column operations,
including swaps and unit rescaling, yield diagonal entries 2dᵢ and
128dᵢ. Twelve bits can already lose rank.

### Where do the scalar pivots come from?

The [binomial determinant](Max/Arithmetic/DyadicJetVandermonde.lean)
reduces the unscaled coefficients of `(1-z)^(-k-1/2)` to polynomial
evaluation. The triangular reference fixes the common factor.
`leading_ne_zero` permits division by a leading minor, and `shift_ratio`
computes the change on moving its last row, including entries that vanish
because the index is negative.

For the [weighted factorization](Max/Arithmetic/DyadicJetWeighted.lean),
write Wᵢᵢ = wⁱ. Over an integral domain where every 1 + 2x is a unit,
suppose w ≠ 0 and a symmetric M satisfies MW = W(I+2A)D with D diagonal.
Then M has a lower unitriangular factor with entry (i,j) divisible by
`w^(i-j)` for i ≥ j, and diagonal pivots equal to those of D up to units.
Given this factorization for the reversed multiplication matrix of f,
`hankel_shift` shows the same basis puts the matrix of (c+z)f in
tridiagonal form with diagonal multipliers congruent to c modulo w. Here w = 128 and c = 64/9.

### How much of a paired spectrum needs evaluation?

The [marked spectrum](Max/Arithmetic/DyadicJetSpectrum.lean) has pair
starts at 11n − 5 − 2(n mod 2) − 16i + s₂(i) − s₂(n−1−i) for 0 ≤ i < n.
The second entry is smaller by six for even n and two for odd n.
Consecutive starts drop by 14 + ν₂(i+1) + ν₂(n−1−i). Keep only positive
entries. The last pair can be incomplete.

`scalar_loss` proves that `loss n V` computes the sum of positive excesses
over V for the signed scalar formula with these shifts. It uses two
binary searches and sums binary digit counts by halving. A 64-bit order
can produce a sum exceeding 128 bits.

Work over R, the rationals with odd denominator. For n ≥ 2 and V ≥ 0,
[the marked interpolation test](Max/Arithmetic/DyadicJetAffine.lean)
asks for a polynomial with residues 0, 2^V f and 2^(V+1) f at 0, 8
and 80, respectively, modulo the nth power of each linear factor.
In [DyadicJetMarked](Max/Arithmetic/DyadicJetMarked.lean), `mem_kernel`
identifies the successful inputs. The theorem `spectrum` decomposes
the quotient by this kernel into factors R/(2^e), with e = max(0, signed entry − V). Zero gives a trivial factor.
By [counting residues](Max/Arithmetic/DyadicJetCard.lean), `cardinality`
gives the exact quotient size 2^(loss n V).

The [minor valuations](Max/Arithmetic/DyadicJetCornerValuation.lean)
control the lower basis. [Both binomial factors](Max/Arithmetic/DyadicJetScalar.lean)
preserve the pivot depths after clearing a common denominator.
[Assembly](Max/Arithmetic/DyadicJetChannels.lean) uses separate bases
at odd order and one interleaved chain at even order. The
[input coordinates](Max/Arithmetic/DyadicJetInputs.lean) are surjective,
so all combinations of residues occur.

[marked_threshold](Max/Arithmetic/DyadicJetMarkedCapture.lean) connects
the captured Rust onset to successful interpolation for every input.
Only the threshold is shared with the original determinant test.
At order three and depth four, [`order_three`](Max/Arithmetic/DyadicJetShared.lean)
gives marked quotient size 2^50. Both the simplified generators and the
raw grid have sharp depth 39, a loss of 54 from the plateau of 93.

For two finite denominator images and a shared column of finite order
modulo their product, `shared` proves that assigning it to the better
of the two channels gives the exact enlarged size. Its scalar relations
are the intersection of two nested ideals. [The two assignments](Max/Arithmetic/DyadicJetScenarios.lean)
recover the marked loss from the scalar costs. At order four the winning
assignment switches between depths four and eight. Deriving the general
joint costs from the original lattice remains open in Lean.

The [last-branch rank formula](Max/Arithmetic/DyadicJetLastBranch.lean)
agrees on complete pairs. At odd order its unpaired endpoint is two bits
higher than continuing the pair starts. The two formulas give equal losses
for V ≥ 3n + 3. This arithmetic comparison does not extend the operator
transfer range. At order three and depth nine their losses are 33 and 31.
For n ≥ 2, `spectrum_threshold` connects vanishing of the signed sum to the
captured Rust onset, and does the same for the rank sum at V ≥ 9n − 3.
The identification of all last-branch Smith factors remains separate.

### When does the quadratic term add nothing?

Work over rationals integral at two. Let D have constant jets −1, 0, 1
at 0, 8, 80 and put h = 2^V. In the scaled column notation above,
h²D² = h² − hA + 2B, so modulo the value and linear columns this tests
the simplified quadratic term 2B. Write K for the inputs on which hD has an
integral interpolant, U = X − 8 and I = (U^n, X^n (X − 80)^n).
For n ≥ 2 and V ≥ 0 the [original-order test](Max/Arithmetic/DyadicJetFrontier.lean)
absorbs h²D²p into the integral and linear columns exactly when h²pK ⊆ I.
This follows from [duality](Max/Arithmetic/DyadicJetFrontierDual.lean)
using the top coefficient of the remainder modulo the three-jet polynomial.

Only [two inputs](Max/Arithmetic/DyadicJetFrontierPair.lean) are needed.
Choose an integral P interpolating 2^s hD. Write L(r) for that top
coefficient of Pr. A certificate consists of u, r and d with

- u and Ur in K,
- u(8)d = 2^s and L(r) ≡ d modulo 2^s.

Every such P admits a certificate. The same u and Ur generate K modulo
U^n as a polynomial ideal, so test h²pu and h²pUr in I. Taking p = 1
decides redundancy for the entire quadratic image. `first_depth`
certifies the switch by success and failure at adjacent depths, with
success alone at the chosen floor. Witness construction cost and the
exceptional depth-three determinant problem are separate.

### Recovering the entire quadratic orbit from the marked kernel

In P = R[X] write f = X^n (X − 8)^n (X − 80)^n. Regard K as an ideal
of P, before taking the quotient by f. The [ideal square criterion](Max/Arithmetic/DyadicJetOrbit.lean)
says that h²D²p is absorbed iff pf belongs to K². Thus the orbit is
isomorphic to the submodule generated by the class of f in K/K².
Redundancy at depth V is equivalent to f ∈ K². Reducing modulo f before squaring would erase the obstruction.

An integral lift (u,a) satisfies a = hDu in the rational jets. There
are lifts (u,a), (v,b) with va − ub = fe and e(8) = 1. Any such pair
gives K = (f,u,v) and the ideal J = (f,u,v,a,b) of all lift entries.
Absorption is equivalent to pfe² = Au² + Buv + Cv² for some A,B,C in P.

Write H = (K² : f) and let L be the marked length. For any polynomial
c, [scaled_identity](Max/Arithmetic/DyadicJetOrbitLength.lean) proves

    |P/(H : c)| · |P/(K + cJ)| = 2^L.

The first factor counts the orbit after multiplication by c. Taking
c = 1 gives the whole correction Δ as its base-two logarithm.
Since J ⊆ H, 2Δ ≤ L. Taking c = 2^t recovers the cyclic multiplicities
by successive differences of lengths. This is a size formula. It gives
no bit complexity bound for finding normalized lifts.

### How many column replacements can expose a loss?

For a rational basis B and incoming columns BA, a k-column exchange
changes the determinant by a k-row minor of A as a ratio.
[MinorDenominators](Max/Arithmetic/MinorDenominators.lean) proves that
for any prime p and allowance b ≥ 0, testing exchanges through size b+1
is exact. Old columns can be arbitrary p-integral combinations of B.
With zero allowance check the entries. With one digit also check pairs.

In a first violating minor of size k+1, every cofactor has valuation
at least −b. The determinant of its adjugate has valuation at least
−(k+1)b, but equals the kth power of the original determinant.
Discreteness gives k ≤ b. The scaled identity I/p attains the cutoff
for every b. This bounds witness size, leaving the search for positions
as a separate question.

[MinorExchange](Max/Arithmetic/MinorExchange.lean) proves a stronger
test for two competing bases. Suppose the preferred basis lies in the
other lattice plus multiples of a single vector. Check the incoming
entries in both bases, allowing zero loss in the preferred basis and
any fixed deficit in the other. These checks suffice for all minors.
After the preferred check passes, one pivot clears the common direction
in every other incoming column by integral operations. This applies when
two lattices extend a common lattice by one generator each. Without the
hypothesis, even a one-digit allowance can hide a failing pair.

### Streaming one-bit test

[MinorResidues](Max/Arithmetic/MinorResidues.lean) proves an exact test on
arbitrary rational matrices. A valuation below −1 immediately exceeds
one bit. Otherwise reduce twice each column modulo two. The one-bit
budget holds for every square minor iff the nonempty supports coincide.
This uses the two-element residue field. A second independent diagonal
block with a nonempty support exceeds the combined budget even when the
two local masks coincide.

The [captured kernel](Max/Arithmetic/DyadicMinorCapture.lean) uses a
`DyadicMinors::Pattern(u128)` per column, setting precisely the bits of
valuation −1, or `Excess` for a deeper pole. Use one row numbering per
block, padding with zero rows up to 128. Fold from `Pattern(0)` with
`merge`, then use `loss` and combine independent blocks with `direct_sum`.
The producer must establish the classifications and coverage. Never
truncate a wider support or treat row chunks as independent blocks.

### Which determinants survive the second binomial factor?

In degree coordinates 0 through n−1, take columns from (1+w)^x and
S(w)(1+w)^(y+1/2) with x and y integral at two. If S has constant
term one and all positive-degree coefficients are divisible by two, every
full determinant agrees up to a dyadic unit with its value at S = 1.
[DyadicJetSlow](Max/Arithmetic/DyadicJetSlow.lean) proves this without
assuming distinct arguments. Both (1 + 16w/25)^(±1/2) qualify.

Extract the integer Vandermonde and clear the mixed factors of two.
Multiplication by w on a moving column becomes a forward difference
in y. The remaining polynomial family still reduces to the monomials
modulo two. Reduction by the monic node polynomial gives a change of
basis congruent to the identity even when the nodes collide modulo two.

[Cramer ratios](Max/Arithmetic/DyadicJetSlowCramer.lean) therefore
preserve zero and valuation for every coordinate minor in a nonsingular
basis, including exchanges changing the number of moving columns.
Two [counterexamples](Max/Arithmetic/DyadicJetSlowControl.lean) delimit
the statement. Skipping degree one can change a coefficient minor from
zero to −16/25. Allowing opposite slow signs within one determinant can
change the full determinant from 16 to 416/25, raising its valuation by one.

### How many positions need testing in the scalar model?

[DyadicJetExchange](Max/Arithmetic/DyadicJetExchange.lean) computes the
least additional scaling exponent that passes all single replacements
in the scalar Vandermonde calculation. [The optimal counts](Max/Arithmetic/DyadicJetScenarios.lean)
use binary search even with the one-time charge. At even order let u be
the smallest positive scalar surplus, or zero if absent. The left assignment
trails by one exactly for 2 ≤ u ≤ 6, the right by one exactly for u ≥ 8.
Otherwise the corresponding deficit is zero.

For an incoming index −d and m > 0 ordinary columns, check at most
1 + ⌊ν₂(binomial(d+m−2,m−1))/6⌋ positions from the right. Moving i
positions left costs 6i plus two nonnegative carry counts relative to
the base weight. Only the final half-integer position needs testing.
`required_le` proves equivalence to all the factorial inequalities.

[DyadicJetIncoming](Max/Arithmetic/DyadicJetIncoming.lean) proves that
only the furthest incoming index for each fee needs testing. The
minimizing outgoing row can change. At even order, if all single
replacements pass, the simple poles of each scaled assignment occupy
at most one row across both channels. At surplus eight the right
exception can move to the last ordinary row. The [matrix test](Max/Arithmetic/DyadicJetIncomingMatrix.lean)
therefore bounds all minors without a separate rank scan.

[DyadicJetInterpolation](Max/Arithmetic/DyadicJetInterpolation.lean)
connects the test to rational matrices of the actual two binomial
factors in normalized scalar coordinates. The column scales are powers
of two, with odd units removed. Weighted [Lagrange products](Max/Arithmetic/DyadicJetLagrange.lean)
give the factorial changes. [Old-column integrality](Max/Arithmetic/DyadicJetLagrangeOld.lean)
and the common-factor theorem show that the chosen columns form a basis
of the old scalar lattice. For n ≥ 2, `even_channels` and `odd_channels`
identify `required n V ≤ s` exactly with the assignment budgets on every
minor after scaling the incoming columns by 2^s. Order six needs the
right allowance on a half row at depth four and an ordinary row at seven.

This is a scaling exponent, distinct from the length of the orbit.
Connecting these normalized channels and their common reference lattice
to `Absorbed` on the original polynomial order remains open in Lean.

### What can a finite tail computation omit?

The [distance bound](Max/Arithmetic/DyadicJetTail.lean) applies to every
k-row minor. Each determinant product contains at least kp + 3k(k − 1)
bits. For even n ≥ 4 the first three exponents cost 3p + 20 in total,
so the fourth costs at least p + 16.

After dividing each integer entry by 2^p, [corner_mod](Max/Arithmetic/DyadicJetTail.lean)
preserves the entire matrix modulo 2^T using only the first ⌈T/3⌉
anti-diagonals.

For n ≥ 2 and 3 ≤ V ≤ S, put w = S − V. At V = 3 use the original
coupled value 10n + 3 ∑ (ν₂(i!) for 0 ≤ i < n). For V ≥ 4, use the
following tests before reducing to a single projector.

- If V ≥ 9n − 3 and 2V ≥ S, the middle and quadratic contributions
  are integral. The remaining precision is T = w + 2(n mod 2).
- Otherwise [exceptional_order](Max/Arithmetic/DyadicJetTail.lean)
  bounds n by w + 2. Joint interpolation is then bounded in terms of w.

The matrix truncation and order bound are mechanized. A full tail
verifier would also need the integral change of basis, short coefficient
products and a certified modular Smith reduction.

## Recheck a change

With the [capture tools](README.md#rust-capture-tools) configured, check both
the extraction surface and the generated source consumed by the proofs.

```sh
cargo test --locked -p max-arith dyadic
merci capture check max-arith-direct max-arith-closure dyadic-jet dyadic-minor
cd proofs
lean --run ProofImpact.lean --build Max.Generated.MaxArithClosureSource
lake build Max.Arithmetic.DyadicTwelve Max.Arithmetic.DyadicDefect Max.Arithmetic.DyadicThirteen
lake build Max.Arithmetic.DyadicLayer Max.Arithmetic.DyadicPlateauRefinement
lake build Max.Arithmetic.DyadicJetCapture Max.Arithmetic.DyadicJetTail
lake build Max.Arithmetic.DyadicJetSymmetryNodes
lake build Max.Arithmetic.DyadicJetMarkedCapture Max.Arithmetic.DyadicJetScenarios
lake build Max.Arithmetic.DyadicJetShared Max.Arithmetic.MinorDenominators
lake build Max.Arithmetic.DyadicJetFrontierPair Max.Arithmetic.DyadicJetOrbitLength
lake build Max.Arithmetic.MinorExchange Max.Arithmetic.DyadicJetExchange
lake build Max.Arithmetic.DyadicMinorCapture
lake build Max.Arithmetic.DyadicJetSlowCramer Max.Arithmetic.DyadicJetSlowControl
lake build Max.Arithmetic.DyadicJetInterpolation
lake build Max.Arithmetic.DyadicJetElimination Max.Arithmetic.DyadicJetSpectrum
lake build Max.Arithmetic.DyadicJetVandermonde Max.Arithmetic.DyadicJetWeighted
lake build Max.Arithmetic.DyadicDeletionThree Max.Arithmetic.DyadicDeletionFour
lake build Max.Arithmetic.DyadicDeletionExact Max.Arithmetic.DyadicDeletionLimits
lake build Max.Arithmetic.DyadicFilterLattice
lake build Max.Arithmetic.DyadicProgression Max.Arithmetic.RobustReadingsPlane
```

Follow [the build guide](DEVELOPMENT.md) before a full build. Use
`lake env sh audit-axioms.sh Max.Arithmetic.DyadicPackedRefinement` to
check the built module or `#print axioms` for an individual theorem.
