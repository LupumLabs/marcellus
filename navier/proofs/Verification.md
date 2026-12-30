# What Navier verifies

## Flow in 0.5.0

A balance printed by `Flow::step` is a measurement on the stored grid.
To see what follows from it, start with the quantity in the left column.
The linked sections give the hypotheses, theorem names and executable
checks. The [release notes](../CHANGELOG.md#numerical-fixes) list the
numerical failures that motivated the changes.

| Question | Result | What the caller or adapter supplies |
| --- | --- | --- |
| [Will an index fit?](#verify-grid-storage) | The padded size check rejects overflow. Cell and face addresses have inverses on their data ranges. Neighbour offsets fit. | A valid logical index, physical grid and the correct worker slice. |
| [Can workers reorder a sum?](#verify-the-fixed-point-accumulator) | Within capacity, merging the same signed terms preserves the exact value and the final nearest-even word. | Finite terms, their multiplicities, scale and divisor. Ordinary rounded partial sums have a different contract. |
| [Which steps are admitted?](#verify-the-stability-limit) | The computed limit bounds the reciprocal from below and the admitted finite steps contract the specified frozen modes. | Matched scans and fields and the stated modal assumptions. A nonlinear trajectory can leave those frozen conditions. |
| [How much energy changed?](#rk3-and-the-ledgers) | The projected RK3 interval keeps the signed time defect and accounts for measured divergence and pressure correction. | Finite readings at the prescribed stages, matching faces, step size, volume and mesh data. |
| [What did the bodies do?](#verify-immersed-drag) | Reaction and work use the same held samples. Stationary drags cannot add energy. A moving target can. | The held faces, rates, stage velocities and partition coverage. |
| [Where did the scalar go?](#scalar-mass-and-wall-transfer) | The binary64 mass bound includes the state writes, injection, held-wall gradient, area and final report rounding. | The recorded mass words, wall rows in scan order and the source field used throughout the step. |
| [How much heat crosses the plates?](#verify-wall-heat-transfer) | The held flux rounds after scaling. The signed heat ratio retains the plate difference until the final division. | The wall-adjacent cells, counts, scale words and signed accumulator inputs. |
| [How much scalar energy was lost?](#scalar-dissipation-from-measured-divergence) | Two endpoints enclose the integrated loss on the grid links. The estimate includes the signed RK3 time defect and divergence readings. | The same transport record and either measured rows or the stated projection bounds. Nonnegative diffusion alone does not guarantee monotone decay of the reported norm. |
| [What does the pressure solve remove?](#verify-the-pressure-modes) | In real arithmetic the Laplacian of the synthesized pressure recovers the input minus its mean. The word-level bound covers individual divisions. | The FFT implementation of the stated sums, channel layout and supplied coefficient and eigenvalue words. |
| [Can a point sample overshoot?](#verify-point-interpolation) | With correct finite corner values, each rounded blend and the tensor stay in their range. Positive physical gaps survive the stated normalization. | Physical bracket selection, the wall quotient and the field values. |
| [Where are line readings taken?](#verify-physical-line-coordinates) | Each interior coordinate rounds once. The grid stays in the segment's bounding box, with identical words in reverse traversal. | Finite physical endpoints, valid indices and the Rust stencil collection. |
| [What does a velocity plot hide?](#verify-velocity-at-cell-centres) | Averaging opposite faces removes a squared difference in real arithmetic. Rounding can reverse a small energy comparison. | The correct component and opposite faces, midpoint rounding and grid weights. |
| [Did the dye mix?](#verify-spatial-and-temporal-statistics) | A permutation preserves the variance. Replacing two readings by their common midpoint reduces it by a known amount. | The measured population. A change can include numerical diffusion. |
| [Can the variance be negative?](#verify-spatial-and-temporal-statistics) | The real population identity and the scaled binary64 update give nonnegative variance under their respective bounds. | Finite scaled differences, counts, component extraction, rescaling and the library square root. |
| [Will a restart repeat a sample?](#verify-a-sampling-schedule) | The resolution check separates all times. The search keeps just the future suffix of the remaining grid. | The original grid, fused rounding, comparisons and alignment test. |
| [What is the time mean?](#verify-physical-time-statistics) | Linear interpolation weights each interval by its duration. An affine signal has its exact real mean even on uneven time grids. | A strictly increasing suffix, finite readings and the signed division adapters. |
| [How steady is a sampled signal?](#verify-a-sampled-range) | The exact range decision is equivalent to bounding every pair of measured values in the window. | Finite readings, the chosen time window and tolerances. Unmeasured motion can remain. |
| [What does the checkpoint reader admit?](#verify-checkpoint-v1) | Extracted integer arithmetic checks the exact frame size and both resource caps. The CRC agrees with bitwise folding across chunks. | Parsed header words and the true file length. Rust also validates the field contents and divergence. |

### Reproduce the checks

The [capture registry](capture.toml) pins the extraction tools and
[verification suites](verify.toml) name their Lean targets. Note that
[`lakefile.toml`](lakefile.toml) declares a local sibling Lake dependency
`Minerva` at `../../minerva-2dc23bc282902d39d17b546b6ade786cc97f5647/proofs`
(relative to `navier/proofs/`). A fresh clone of `LupumLabs/marcellus` does not
bundle that historical Minerva proof snapshot, so `lake build` requires placing
a matching checkout of that pinned Minerva revision at that relative path first.
From the `navier/` root, with those tools and sibling dependencies in place, run

```sh
merci capture check --all --verify-profiles --manifest "$PWD/proofs/capture.toml" --repo-root "$PWD"
(cd proofs && lake build)
(cd proofs && lake env leanchecker -v Navier HomPolyLedger RoutedPotentialFixture)
```

The first command compares the checked-in extractions across both Rust
profiles, with the declared comparison for the check-only arithmetic
target. The second builds the library. The last replays each module's
declarations in the Lean kernel against its imports. A successful replay
can still admit an axiom. Check dependencies separately with
`#print axioms` or `Lean.collectAxioms`, including the declarations of
generated modules. Inspect each module in its own import context when
independent captures reuse a generated name.

The 0.5.0 proof audit takes **all declarations** in the changed modules
relative to the `v0.4.1` tree, including generated definitions and helper
theorems. Its allowed set is `propext`, `Classical.choice` and `Quot.sound`.
A `sorryAx` dependency fails this check. A hypothesis in a theorem's type
still has to be discharged by its user. In particular, a clean axiom
report cannot establish that the FFT implements the stated sums or that
Rust supplied the right slices.

### Historical boundaries

The complete library has additional dependencies outside the 0.5.0
changes. In a clean archive they affect 82 declarations, including 32 of
theorem kind. These counts include the external declarations themselves.

- [Free-surface geometry](Navier/FreeSurfaceGeometrySource/README.adoc)
  treats the Rust cancellation token as an external observation.
  [TypesExternal](Navier/FreeSurfaceGeometrySource/TypesExternal.lean)
  declares `Arc`, `Atomic` and `Align1`.
  [FunsExternal](Navier/FreeSurfaceGeometrySource/FunsExternal.lean)
  declares `is_cancelled`. Their dependencies reach 55 declarations,
  including 24 of theorem kind.
- Seven unused declarations are in the
  [mixed-charge](Navier/FreeSurfaceResponsePiecewiseMixedChargeSource/FunsExternal_Template.lean)
  and [port](Navier/FreeSurfaceResponsePiecewisePortSource/FunsExternal_Template.lean)
  templates. They are generated examples of external interfaces. No
  theorem depends on them.
- The generated debug formatters in
  [PowerDecision](Navier/KineticPowerSource/PowerDecision.lean) and
  [Decision](Navier/ReciprocalGraphDecisionSource/Decision.lean)
  account for 20 declarations. Their string literals generate eight
  `native.decide` axioms and eight helper proofs. Four formatter
  definitions also use Aeneas's external `core.fmt.Formatter`. These
  dependencies do not reach the numerical decision theorems.

On a development checkout, six `Navier/FreeSurfaceResponse*Source/`
directories can contain `FunsExternal_Template.lean`. The suffixes and
counts below distinguish those local files from the archive.

| Suffix between `FreeSurfaceResponse` and `Source` | Declarations | In Git |
| --- | ---: | --- |
| `DetailBound` | 3 | No |
| `PiecewiseCharge` | 4 | No |
| `PiecewiseMixedCharge` | 4 | Yes |
| `PiecewisePort` | 3 | Yes |
| `SurfaceNormal` | 3 | No |
| `SurfaceObservation` | 3 | No |

The pinned Aeneas dependency emits four `sorry` warnings in
`Aeneas.Std.Slice` and `Aeneas.Std.StringIter`. The transitive check found
no `sorryAx` in the Navier library. Dependency source warnings and the
axioms used by a Navier declaration answer different questions.

### After 0.5.0

Two questions remain for later proof work. Can the mean wall shear and
friction Reynolds diagnostics be bounded all the way through the norm
and square root? Can the mode estimates be extended through the floating
point transforms to an error bound for the complete elliptic solve?
The current release tests those paths numerically.

## Verify the shear bounds

From the repository root, put a trusted `merci` with support for
[verify.toml](verify.toml) on PATH and set `MERCI_AENEAS_ROOT` to the
tool bundle pinned in [capture.toml](capture.toml). Use the pinned Lean
toolchain and a checkout with the sibling dependencies in place.

```sh
(cd proofs && lean --run VerifyShear.lean)
```

[VerifyShear](VerifyShear.lean) stops on the first failed command. It
checks five captures across compiler profiles, builds the `shear-proofs`
suite and runs the Rust tests with the Lean exporters enabled. It skips
only the local amplitude timing experiment in those test binaries.
The suite includes the analytic import audit and the shear premise
inventory. A passing run checks the correspondence of the finite
operands. The inventory records the separate analytic inputs.

For iteration on the proofs or residual arithmetic alone, run the
corresponding subset from the repository root.

```sh
merci verify run shear-proofs --repo-root "$PWD"
cargo test --locked -p navier-arith --test shear_tangent replay::branch::
```

## Verify the fixed-point accumulator

The [integer kernel](../crates/navier-core/src/staggered/sum/kulisch.rs)
serves `ExactSum::add`, `merge` and `merge_negated`. With the pinned tool
bundle, check the [capture](capture.toml) before building the proof suite.

```sh
merci capture check exact-sum --verify-profiles --repo-root "$PWD"
merci capture check exact-round --verify-profiles --repo-root "$PWD"
merci capture check wide-normalize --verify-profiles --repo-root "$PWD"
merci verify run exact-sum-proofs --repo-root "$PWD"
cargo test --locked -p navier-core --lib -- staggered::sum::tests staggered::wide::tests
cargo test --locked -p navier-core --test staggered exact_sum::
```

The [staggered suite](#verify-the-staggered-operators) also checks
the row, layer and energy-ledger applications of these kernels.

[Decode](Navier/ExactSumCapture/Decode.lean) proves that `unpack` maps
every finite binary64 word, including subnormals and both zeros, to the
magnitude in [Word](Navier/Word.lean) shifted left by 3278 bits. One
accumulator unit is `2^-4352`.

[Columns](Navier/ExactSumCapture/Columns.lean) proves termination and
the exact integer result of the extracted carry and borrow loop. In
`exact_update`, both slices start at the same weight and the destination
covers the source. The extra high word and its sign extension complete
the result even across a change of sign. The axiom assertions on both
theorems permit only the standard Lean axioms.

[Shift](Navier/ExactSumCapture/Shift.lean) verifies the left shift of
up to four input words, including the carry and removal of high zeros.
[Placement](Navier/ExactSumCapture/Placement.lean) relates a shifted
significand to its real value. For fewer than `2^192` terms of up to four
finite binary64 factors, even the sum of absolute values fits below word
135. The proof uses integer products for the multi-factor bound.

[Products](Navier/ExactSumCapture/Products.lean) proves the extracted
integer arithmetic behind the pair and triple products. The two-word
coefficient is exact for both a full product and a halved face term.
`times_spec` permits every 64-bit multiplier, including an entire digit of
a worker sum. It accounts for both halves of the first wide product and
the carry into the second. `pair_real` and `triple_real` interpret the
signed digits at the fixed binary point even if the product itself
would underflow or overflow a binary64.

[Aligned](Navier/ExactSumCapture/Aligned.lean) composes the extracted
operations in `add_finite`. Starting at the bits of a finite scalar,
the aligned update adds precisely its integer encoding, leaving the low
prefix untouched.

[Window](Navier/ExactSumCapture/Window.lean) and
[Update](Navier/ExactSumCapture/Update.lean) verify the full 136-word
storage update. For a valid destination and a source ending below the
guard, `update_spec` proves that the stored integer changes by exactly
the signed source at its weight. The borrow of the destination slice,
widening, trimming and clearing unused words are part of the theorem.
`guard_iff` proves the guard stays clear exactly when the new magnitude
is less than `2^8640` units, including at the negative endpoint.

[Input](Navier/ExactSumCapture/Input.lean) proves `add_bits` and `merge`
from the extracted code, including signed zeros, the empty accumulator
and negated partials. [Unique](Navier/ExactSumCapture/Unique.lean)
shows that equal stored integers force equal arrays and metadata.

[Order](Navier/ExactSumCapture/Order.lean) verifies the captured
`sign` and `less` used to select spatial extrema. The comparison
extends each sign to a common width. The first differing word in
descending order dominates all remaining low words. This includes
a negative power of the radix with a single active sign word.
[Extrema](Navier/ExactSumCapture/Extrema.lean) models the finite
branches of [`WalledBounds`](../crates/navier-core/src/staggered/sum.rs)
using those operations. Empty slabs are identities. All merge trees
over the same samples select identical exact endpoints and hence the
same common offset, the projection of zero onto the interval.

In [Partition](Navier/ExactSumCapture/Partition.lean), `serial_exact`
covers any list of finite binary64 words whose sum of absolute values
is strictly below `2^4288`. For fewer than `2^192` words,
`partition_invariant` discharges that budget and proves exact real
summation and equality of **all stored words** for any permutation and
partition, including empty workers. `Plan.same_result` also covers
arbitrary binary merge trees and existing valid partial sums. Each plan
must fit the sum of the absolute values of its leaves. This suffices for
every grouping, even if a particular tree could fit by cancellation.

The input boundary is the IEEE word returned by `to_bits`. In Flow, changing
the number of workers can regroup ledger contributions without changing
the final word. This requires the same exact contributions and enough
capacity at every intermediate sum. Only the final conversion rounds.

[Insert](Navier/ExactSumCapture/Insert.lean) follows the extracted
product insertion, including the binary point, the trimmed shift and
the update of the signed window. `Contribution.add_spec` inserts a full
or half pair or a triple. For these inputs the shift starts inside the
window and even its extra digit fits below the guard. Skipping a zero
product gives the same representation. The adapter maps a placement
error to a nonfinite status and checks the result guard separately.

[Ledger](Navier/ExactSumCapture/Ledger.lean) extends the reduction trees
to mix products and direct words. `Plan.ledger` proves exactness and
bitwise equality for two schedules with permuted integer contributions.
The same count bound applies when each supplied partial is at most
`2^8448` units in magnitude. `Plan.same_real` handles different
decompositions of the same real sum under the absolute budgets.
The Rust property test distributes two half products to different
workers and compares every word to a serial ledger with full products.

[Magnitude](Navier/ExactSumCapture/Magnitude.lean) uses the canonical
nonzero low digit. For a negative source the carry is consumed at that
digit, and the remaining digits need only inversion. The extracted
`magnitude_digit` supplies both worker scaling and the magnitude used for
final conversion. Each digit extends the signed prefix exactly.

[ScaledDigit](Navier/ExactSumCapture/ScaledDigit.lean) proves the
extracted read, zero skip, sign, exponent and multiplication for every
active index of a finite worker. The product uses the full digit even
when its value is larger than a binary64 significand. Each scaled
prefix lies between the two endpoint totals, so an in-range starting
and ending sum cannot overflow at an intermediate prefix.

[ScaledLoop](Navier/ExactSumCapture/ScaledLoop.lean) proves the captured
`add_scaled` loop up to the guard check. `apply_spec` composes it with
the finite adapter's choice of a direct update or a staged merge.
It requires successful digit placement and room for the staged product
and final total. In particular, destination cancellation cannot rescue
an overflowing staged product.

[ScaledLedger](Navier/ExactSumCapture/ScaledLedger.lean) discharges
placement for worker windows within words 34 through 101 and any two
finite scale factors. `Worker.regroup` proves equality of every word and
the window for different worker lists with equal sums and admissible
intermediate totals. `merge_amount` supplies that equality of sums for
the captured merge. Rust properties also compare the two evaluation
orders on a nonzero destination.

[WorkerBounds](Navier/ExactSumCapture/WorkerBounds.lean) derives the
active window from the integer grid and magnitude, including negative
sums and complete cancellation. For any batch of fewer than `2^64`
finite words and full or half products,
[WorkerInput](Navier/ExactSumCapture/WorkerInput.lean) proves the
required placement automatically. Each entry is a multiple of
`2^-2149` in real units and has magnitude at most `2^2048`.

[WorkerPartition](Navier/ExactSumCapture/WorkerPartition.lean) proves
`Worker.partition_invariant` for a finite initial word, two finite scale
factors and fewer than `2^64` entries in total. One serial batch or any
permutation and partition, including empty workers and swapped scale
factors, gives the same complete storage and exact real ledger. No
intermediate fit hypotheses remain in this theorem. A Rust regression
recovers bit 55 after cancellation of workers containing maximal products
and a half product of two least subnormals.

[Face](Navier/ExactSumCapture/Face.lean) allows a signed tree of merges
within each face, including subtraction of a hydrostatic offset built
from a different face. [FaceWork](Navier/ExactSumCapture/FaceWork.lean)
then allows each visit its own finite RK weight and velocity.
`Worker.Ledger.permutation` proves the exact work and equality of every
word and the window under arbitrary regrouping. The two counts, each
strictly below `2^64`, are the number of words and pairs per face
(including any reference) and the number of visits per ledger.
Every staged product and intermediate merge fits. The Rust property
`spatial_work_matches_rationals_across_workers` compares these words
with independent signed rationals and the serial traversal.

The scaled-worker theorems exclude placements starting below the low
word and nonfinite arithmetic. Rust properties cover both placement
boundaries. The final conversion by `ExactSum::total` after worker
accumulation is proved below.

### Final binary64 rounding

[`ExactSum::total` and `scaled_total_div`](../crates/navier-core/src/staggered/sum.rs)
use the same [integer conversion](../crates/navier-core/src/staggered/sum/rounding.rs).
[Grid](Navier/ExactRoundCapture/Grid.lean) checks the leading-zero count
of the highest nonzero limb. It selects zero below exponent -1075 and
infinity above 1023. Between them the guard index is in 11 through 127,
including the half-subnormal case.

[Pair](Navier/ExactRoundCapture/Pair.lean) proves that the top pair
provides at most 53 retained bits and a guard bit. A nonzero fractional
tail below the pair changes only the sticky flag.
[Pack](Navier/ExactRoundCapture/Pack.lean) proves nearest-even selection
in units of the chosen spacing and verifies the captured word packing.
The sign is independent of the rounded index. A carry out of the
significand increments the encoded exponent, including at the last
finite midpoint.

[Scan](Navier/ExactRoundCapture/Scan.lean) proves that trimming high
zeros preserves the value and that the low scan detects precisely a
nonzero prefix. [Convert](Navier/ExactRoundCapture/Convert.lean)
combines both loops with the high pair and the exact fractional tail.
If the low word has unit `2^b`, the represented magnitude is
`(sum_i word[i] * 2^(64i) + r) * 2^b`. Here `0 ≤ r < 1`, the remainder
flag means `r > 0`, and a nonzero remainder requires at least two used
limbs. The bit positions from `b` through `b + 64 * len` must lie
within `[-2^31, 2^31]`. This includes the extended exponents used in
the energy rates.

[`binary64_correct`](Navier/ExactRoundCapture/Correct.lean)
proves totality and nearest-even rounding of this signed quantity.
For a finite result the real distance is minimal among **all** finite
binary64 words, including across binades and signs. A tie between
distinct real values selects the even low bit. The sign survives zero,
the magnitude rounds to zero through `2^-1075`, and infinity starts at
`2^1024 - 2^970`. No result is NaN. For a finite output rounding the
exact signed value `x`, the absolute error is at most
`max(2^-1075, |x| / 2^53)`.

[NearestEven](Navier/ExactRoundCapture/NearestEven.lean) constructs the
unique result for an arbitrary real input, including the exact zero sign
specified by an instruction. It selects the lowest spacing whose upper
endpoint exceeds the magnitude, constructs the prefix and sticky bit,
and uses the captured packer. It proves exact conversion of integer
literals below `2^53`.

[Binary](Navier/ExactRoundCapture/Binary.lean) uses that result for
the four arithmetic traits. `Op.agrees` identifies any instruction
satisfying the same signed nearest-even specification. For finite
operands and a nonzero divisor, `Op.finite_iff` detects overflow at
the exact midpoint. Outside this domain the model keeps a nonfinite
marker. It makes no claim about NaN payloads or division by infinity.
Comparison with zero bounds the local cost by the smaller of the
absolute input and the error bound above. For addition, either original
operand also gives a competitor.

[MagnitudeLoop](Navier/ExactSumCapture/MagnitudeLoop.lean) and
[SignedMagnitude](Navier/ExactSumCapture/SignedMagnitude.lean) prove
that the captured `kulisch::magnitude` supplies the exact value and
bit position from any valid 136-word state. A positive window borrows
its active slice. A negative one overwrites just that interval in
scratch. Exact cancellation yields an empty positive magnitude.

[Total](Navier/ExactSumCapture/Total.lean) composes the two captures
in the order used by the finite branch of `ExactSum::total`. The proof
ends at the word passed to `f64::from_bits`. The branch on nonfinite
status, the two-call adapter and the bit casts remain Rust boundaries.
[`Correct.unique`](Navier/ExactRoundCapture/Unique.lean) forces bitwise
equality, even with different scratch contents. `partition_total`,
`Worker.partition_total` and `Worker.Ledger.total_eq` give a single
nearest-even word for the serial and parallel reductions above.
`Plan.total_eq` also covers differently decomposed sums under their
absolute budgets.

### Scaled reporting

[`padded_product`](Navier/ExactSumCapture/PaddedProduct.lean)
streams two 64-bit multiplications with independent carries and
initializes every output digit. Two low zero words shift the product
left by 128 bits. [Divide](Navier/ExactSumCapture/Divide.lean)
proves in-place Euclidean division of the whole slice by any positive
`u32`. The remainder flag is true exactly when the remainder is nonzero.
[Precision](Navier/ExactSumCapture/Precision.lean) combines these
captures. Even the smallest nonzero product leaves at least 97 quotient
bits, enough for the leading pair and the sticky tail. The real value
at the adjusted exponent is the exact rational quotient.

[Factors](Navier/ExactSumCapture/Factors.lean) and
[Quotient](Navier/ExactSumCapture/Quotient.lean) verify the captured
`kulisch::scaled`, including the zero branches, the borrow of at most
139 scratch words and the adjusted exponent. In
[ScaledTotal](Navier/ExactSumCapture/ScaledTotal.lean),
`Report.scaled_total_div` proves nearest-even rounding of
`(sum * a * b) / d` for every valid window, finite binary64 factors and
positive `u32` divisor. The sign is the XOR of the exact sum's sign and
both factor signs, including signed zero factors. The divisor-one case
is `scaled_total`. The Rust adapter supplies `NonZeroU32::get` and the
two finite bit patterns, calls both captured kernels and returns
`f64::from_bits`. Nonfinite propagation is separate.

Rust properties check the quotient and remainder flag against independent
rational arithmetic before comparing the rounded word with its finite
neighbors. Named tests cover the minimum 97-bit quotient, divide-by-six
ties, signed zero and all 64 alignments of a halfway significand.

### Counts in planar and temporal averages

[Divide](Navier/ExactSumCapture/Divide.lean) verifies long division by
any nonzero `u64` count and the original `u32` adapter.
[Population](Navier/ExactSumCapture/Population.lean) composes those
captured divisions. The quotient is the floor for the product of all
counts, and the combined sticky bit records exactly whether any fraction
remains. For a magnitude in units of `2^-4352`, zero or at least
`2^2202` units, and a count product at most `2^192`, it proves nearest-even
rounding through the captured converter. Products of face midpoints
lie on the `2^-2150` grid, and the profile formulas use at most three
`u64` counts. Rust supplies that magnitude, sign and list of counts.
The compact storage round trip and the count iterator are tested in Rust.

### Kinetic measurements

[velocity_squares_in](../crates/navier-core/src/staggered/sum.rs)
adds each finite face square as an unsigned product. The worker needs
no window search until the end of a slab. [SquareColumns](Navier/ExactSumCapture/SquareColumns.lean)
and [SquareInsert](Navier/ExactSumCapture/SquareInsert.lean) check the
captured three-word insertion, including carries and the guard word.
[SquareSlab](Navier/ExactSumCapture/SquareSlab.lean) proves an exact
sum, even if individual binary64 squares would underflow or overflow.
[SquareReport](Navier/ExactSumCapture/SquareReport.lean) proves identical
storage and conversion for every permutation and binary merge tree of
fewer than `2^64` finite samples. Each of at most three padded face
arrays fits in a Rust allocation on the supported 32- and 64-bit hosts.

[KineticReports](Navier/RK3Capture/KineticReports.lean) requires the
adapter's slabs to visit each component and cell once, including the
stored wall-normal zeros and excluding ghosts. It proves nearest-even
rounding of the global sum times one half and the stored cell volume.
[`kinetic_energy_in`](../crates/navier-core/src/staggered/energy.rs)
rounds an individual layer separately. Adding those rounded values
can lose a representable result, as in the
[subnormal restart test](../tests/flow/checkpoint.rs).

### Velocity jumps in the energy rates

[energy_rates_in](../crates/navier-core/src/staggered/energy.rs)
takes differences of stored finite face and ghost values. The
[row reductions](../crates/navier-core/src/staggered/sum/jumps.rs)
precede the multiplication by the physical rate factors. Their
exponent range matters even on a unit grid. At rest with one moving
lid, four faces of unit area and unit spacing give both a dissipation
and a wall power of `8 ν U²`. The tests include `U = 2^560` and
`ν = 2^-200`, where an isolated square would overflow even though the
rate is `2^923`. They also check the corresponding underflow case.

[Extended](Navier/ExactRoundCapture/Extended.lean) places the binary
point above the highest used word. Nonzero magnitudes are then
in `[2^-64, 1)`. [FromSum](Navier/WideCapture/FromSum.lean) restores
the exponent through the captured normalizer and proves a relative
error of at most `2^-53` across the full accumulator range, with
exact zero preserved. [Jumps](Navier/WideCapture/Jumps.lean) models
the finite insertions for the signed moving-wall sum and for
`u² + v² - uv - uv` per link. It accounts for skipped zero products.
Up to four entries per sample fit by the slice length bound.

[RowChoice](Navier/WideCapture/RowChoice.lean) proves that the captured
test accepts only finite squared sums at least `2^-961`. On a row of
at most `2^60` links the combined half-spacing allowances for rounded
products and additions are then at most `2^-53` times the computed
sum. [RowError](Navier/WideCapture/RowError.lean) adds the relative
terms and propagates the subtraction errors through the squares,
assuming a finite nearest-even trace in iteration order.
[SquareRows](Navier/WideCapture/SquareRows.lean) requires that trace
only on the accepted path. Rejected results use the exact expansion
unless the sum is zero and the two rows agree elementwise.
The [positive subnormal regression](../crates/navier-core/src/staggered/sum/tests/rounding.rs)
squares jumps of `2^-537` and `2^-538`. A zero-only fallback would
lose one fifth of the exact sum before the physical factors enter.
Traversal, ghost construction, hardware arithmetic and later rounding
in the weighted row and layer sums are separate from this row bound.

### Extended stage rates

[Wide::new](../crates/navier-core/src/staggered/wide.rs) passes the
binary64 bits and an `i64` shift to the captured
[normalizer](../crates/navier-core/src/staggered/wide/normalize.rs).
[Mantissa](Navier/WideCapture/Mantissa.lean) proves exact recovery
of the leading bit down to the least subnormal. [Rescale](Navier/WideCapture/Rescale.lean)
checks the comparisons before exponent addition, including both extreme
shifts. [Split](Navier/WideCapture/Split.lean) covers every bit pattern.
A nonfinite input keeps its bits and both zeros keep their signs. The
new leading exponent of any finite nonzero input selects signed infinity
above `2^20`, signed zero below `-2^20` and an exact normalized pair at
and between the limits. Every finite `Wide::from(f64)` is exact.

[Finite](Navier/WideCapture/Finite.lean) characterizes the finite outputs
and proves the input invariant of the three-rate kernel. For the three
last normalizations, [WideInputs](Navier/RK3Capture/WideInputs.lean)
composes that result with the weighted RK3 report, including saturation
to zero. The binary64 inputs to those normalizations already contain
the rounding of earlier row arithmetic and extended additions.

[Separation](Navier/WideCapture/Separation.lean) gives a sharp
`2^-53` minimum distance from a unit-binade significand to a distinct
binary64 value. [Alignment](Navier/WideCapture/Alignment.lean) checks
the captured `align` call on nonzero finite operands. At an exponent
gap of 54 an opposite-sign term can still reach the predecessor
of 1. Beyond 54 the term lies strictly inside the midpoint on either
side. Replacing it by zero preserves the nearest-even comparison with
every finite alternative. All closer terms shift exactly.

[Roundoff](Navier/WideCapture/Roundoff.lean) bounds the error after
the captured split. For exact operation result `x` the allowance is
`|x| / 2^53` above the least extended magnitude `2^(-2^20)`, and
`|x|` at or below it, including exact cancellation.
[WideArithmetic](Navier/RK3Capture/WideArithmetic.lean) applies this
to addition and multiplication and proves preservation of nonnegativity.
These results assume finite nearest-even hardware operations on the
significands and finite stored outputs. The Rust branches around
`align` and `split`, and the sum of the two widened powers for
multiplication, are modeled explicitly. The integer kernels themselves
come from the `wide-normalize` capture.

### From stored jumps to a stage rate

[Reflection](Navier/WideCapture/Reflection.lean) proves that a finite
nearest-even doubling of a wall speed is exact, including the transition
from subnormal to normal. [RateVisits](Navier/RK3Capture/RateVisits.lean)
interprets the captured `stencil::ghost` with rounded operators.
A mirrored ghost contributes no error. At a no-slip wall only the
subtraction in `2 * speed - face` may round. Its allowance multiplies
the absolute sum of the stored and ideal jumps for a squared term.
[RateRows](Navier/RK3Capture/RateRows.lean) adds those allowances to
the computed row bound. The returned square sum is nonnegative on
the ordinary, identical and exact expansion paths.

[RateError](Navier/RK3Capture/RateError.lean) propagates absolute
allowances through finite `Wide` operations. For stored values `x, y`
with allowances `a, b`, addition carries `a + b` and multiplication
carries `|x| b + (|y| + b) a`. Each operation adds its own roundoff
at the stored operands. No relative accuracy of a cancelling sum is
required. [RateFactors](Navier/RK3Capture/RateFactors.lean) follows
`(g * g) * nu`, then the wall share or signed wall velocity and the
row product in [energy_rates_in](../crates/navier-core/src/staggered/energy.rs).

[RateLayers](Navier/RK3Capture/RateLayers.lean) uses separate ordered
folds for each row, each layer and the final
[sum_stage_rates](../src/flow/step.rs). With nonzero viscosity, cell
volume multiplies each layer once. Both channels use the same segments.
Only a nonzero tangential no-slip speed activates wall work.
`ReducedStage.close`
bounds the discrepancy from the exact physical sum of the listed
visits. `ReducedStage.nonneg` proves the stored loss nonnegative
for nonnegative viscosity and volume. The adapter supplies positive
inverse spacings, finite hardware observations, the called reductions
and the ordered visit lists. Allowances are proof terms computed from
those traces and add no runtime state.

### Weighted conversion of three rates

[RateTerms](Navier/ExactSumCapture/RateTerms.lean) starts with
the normalized finite `Wide` inputs to
[weighted_total_3](../crates/navier-core/src/staggered/wide.rs).
A zero ignores its exponent. Otherwise the magnitude of the digits
lies in `[1, 2)` and the separate exponent is in `[-2^20, 2^20]`.
The extracted multiplication by any `u32` weight gives an exact
85-bit integer or smaller.
[RateOrder](Navier/ExactSumCapture/RateOrder.lean) verifies all three
comparisons, the signed separation test and the zero-sign rule.
A zero sum takes a negative sign before scaling exactly when at
least one weight is active and every active input is negative zero.

[Borrow](Navier/ExactSumCapture/Borrow.lean) and
[TailDivision](Navier/ExactSumCapture/TailDivision.lean) treat a
nonzero integer magnitude with a signed fractional remainder. A remote
term opposing the head lowers the padded dividend's integer part by one.
The captured borrow propagates through as many zero words as needed.
After division the sticky bit covers both the Euclidean remainder
and the fraction left by the remote term.

[WideScale](Navier/ExactSumCapture/WideScale.lean) proves that
`kulisch::scaled_wide` followed by the captured binary64 conversion
rounds the entire signed quantity once for any finite nonzero scale
and positive `u32` divisor. The omitted part must be smaller than
`2^-181` in units of bit zero of the head. Multiplying by the 53-bit
significand and padding by 128 bits then leaves less than one unit.

[RateWindow](Navier/ExactSumCapture/RateWindow.lean) and
[RateAlignment](Navier/ExactSumCapture/RateAlignment.lean) verify
the split made by `kulisch::aligned`. Two gaps of at most 320 bits
fit three weighted significands in 727 bits, including carries.
The exact window is clear after cancellation of a leading pair,
so the last term can restart at its own exponent.
[RateTails](Navier/ExactSumCapture/RateTails.lean) computes the sign
of two distant terms even when weighting reverses their order by
magnitude. Their combined absolute value is strictly below one group
unit times `2^-235`.

[RateReduce](Navier/ExactSumCapture/RateReduce.lean) proves that
`kulisch::stage_sum` returns zero exactly for a zero real sum and
otherwise gives its true sign. Every live head is an integer number
of group units. The first active limb therefore starts at or above
word 68. [RateHead](Navier/ExactSumCapture/RateHead.lean) derives the
`2^-181` bound needed by the conversion theorem in the units of that
limb, including an opposing tail. The absolute exponent of the
smallest input need not be close to that of the head.

[RateSum](Navier/ExactSumCapture/RateSum.lean) follows the captured
`kulisch::scaled_rates` through the base adjustment and the final
`rounding::binary64` call. `Stage.weighted_total` proves a single
nearest-even rounding of the exact weighted sum times any finite scale
divided by any positive `u32`. The two zero paths preserve the product
sign. [RatePermutation](Navier/ExactSumCapture/RatePermutation.lean)
proves equality of the output bits for all permutations of the three
rate and weight pairs and arbitrary initial scratch contents. Nonfinite
inputs follow separate IEEE operations in Rust outside this theorem.

Rust properties compare the complete integer quotient, remainder flag
and rounded output against rational arithmetic. Named tests exercise
signed zeros, both sides of the grouping threshold, unequal weights in
all six orders and both tail signs at underflow and overflow. Ties at
zero and at 1.5 subnormal units distinguish a tail that cancels from
a tail that opposes the head.

## Verify the staggered operators

```sh
merci capture check staggered --verify-profiles --repo-root "$PWD"
merci capture check flow-peak --verify-profiles --repo-root "$PWD"
merci capture check flow-rk3 --verify-profiles --repo-root "$PWD"
merci capture check exact-sum --verify-profiles --repo-root "$PWD"
merci capture check exact-round --verify-profiles --repo-root "$PWD"
merci capture check wide-normalize --verify-profiles --repo-root "$PWD"
merci verify run staggered-proofs --repo-root "$PWD"
cargo test --locked -p navier-core --test staggered -- balances:: momentum:: scalar::
cargo test --locked -p navier --no-default-features --features io --lib -- flow::step::tests flow::poisson::tests flow::peak:: flow::io::checkpoint::
cargo test --locked -p navier --no-default-features --features io --test flow -- ledger:: source::
```

[Row](Navier/StaggeredCapture/Row.lean) instantiates the standard Rust
arithmetic traits in the [extracted stencils](Navier/StaggeredCapture/Funs.lean)
with exact real operations. These are the same expressions used with
`f64` in [operators.rs](../crates/navier-core/src/staggered/operators.rs).
`Mesh.transport_row` connects the lower and upper fluxes at each index
to the Aeneas result, including the fixed-size array reads.

[Advection](Navier/StaggeredCapture/Advection.lean) proves summation by
parts, negative adjointness of gradient and divergence, scalar mass
conservation and the full bilinear skew defect. A scalar uses the same
carrier twice. Component `a` sees the average of the divergences of
the cells on either side of its face. Thus a divergence-free carrier
gives a skew-adjoint operator on both grids.

[Walls](Navier/StaggeredCapture/Walls.lean) constructs the mesh on a
product of finite coordinates. Zero normal data identify the upper and
lower wall faces at a cyclic seam. Scalar and tangential advective flux
there vanishes for any ghost, including a moving lid or free slip.
Skipping fixed normal faces preserves the pairing. The theorem
`Walls.inviscid_energy` gives zero net work from convection and pressure.

[Links](Navier/StaggeredCapture/Links.lean) verifies the extracted ghost
formula, second difference and wall-flux slice selector. Each cut link
joins two independent conditions at opposite ends of an axis. A held
value incurs half the squared jump to the ghost. Insulation and free slip
incur none. A prescribed inward flux gives `q/h` and power `c q/h` in the
adjacent cell, including at zero diffusivity.

[Diffusion](Navier/StaggeredCapture/Diffusion.lean) proves mass balance
and the rate of half the scalar squared norm in `add_transport`.
`Walls.scalar_defect` retains the divergence term for arbitrary carriers.
[Source](Navier/StaggeredCapture/Source.lean) adds the signed source
of [`sourced_transport`](../crates/navier-core/src/staggered/scalar.rs).
The pairing of the current field and the source gives its contribution
to the rate of half the scalar squared norm. `sourced_exchange` accounts for the change
of the scalar moment in a buoyancy potential.
[Corner](Navier/StaggeredCapture/Corner.lean) checks the extracted
`at_wall` and `end_flux` selectors. Given the finite wall rates and
transport rate already evaluated by the stencil, `exact_corner` runs
the captured additions for a row with up to two fixed axes. It proves
the exact operand before conversion, even at a three-wall corner. Rust
assembles the wall slots and uses ordinary addition in cells with no
wall injection.

[FluxRow](Navier/StaggeredCapture/FluxRow.lean) composes `at_wall`
with the captured [`add_flux` loop](../crates/navier-core/src/staggered/stencil.rs).
An unsourced cell receives a separate addition for each selected
nonzero flux in axis order. Unselected cells keep their bits.

[InjectionRow](Navier/StaggeredCapture/InjectionRow.lean) checks
the sourced loop with its dense input slice and two endpoint rates.
[BinaryInjection](Navier/StaggeredCapture/BinaryInjection.lean) and
[SourcedRow](Navier/StaggeredCapture/SourcedRow.lean) prove the
binary64 result at each lane. A row has one shared rate per outer
axis, a zero slot for the last axis and a separate endpoint rate.
With only zero rates of either sign, Rust adds the source directly.
Otherwise `Applied.accumulated` identifies the callback word with
the captured `ExactSum` additions and final report on any scratch
buffer. Both paths round once, with the direct addition retaining
its own signed-zero rule. A finite output requires finite operands,
including the wall products before cancellation.

These results take row placement, the shared slots and the
nonfinite marker behavior of the Rust wrapper as inputs. The
[scalar regressions](../crates/navier-core/tests/staggered/scalar.rs)
distinguish a zero source from no source at a cancelling corner
and check the two nearest rounding boundaries against rationals.

[BinaryFlux](Navier/StaggeredCapture/BinaryFlux.lean) and
[ScalarInjection](Navier/StaggeredCapture/ScalarInjection.lean)
propagate the transport and wall product errors through both paths.
Without a source, the ordered sum charges each addition, including
a nonzero prescribed flux whose product underflows to zero. With a
source, permuting the packed slots preserves the zero test and the
exact sum, so the endpoint can move to the front. Only the final
addition or conversion is charged beyond the input errors.

[ScalarDirection](Navier/RK3Capture/ScalarDirection.lean) and
[ScalarGrid](Navier/RK3Capture/ScalarGrid.lean) start both paths
with the positive zero used by Flow. A face supplies both copies
of its carrier. At a cut, zero normal velocity removes the ghost
from the real advection target. Diffusion uses a reflection at a
held wall and a copy at an insulated or flux wall. The separate
injection supplies exactly the prescribed part of the **real
target**, even when diffusivity is zero. The actual word still pays
for every rounded intermediate.

[ScalarRates](Navier/RK3Capture/ScalarRates.lean) follows these
rates through the three captured writes. Given finite final cells,
`Transport.Run.safe` recovers intermediate safety and `mass` and
`power` bound the rate errors in the sum and scalar pairing.
`Run.agree` derives identical rates, samples and final words across
placements for the same transport inputs, initial words, timestep
and stage carriers. The adapter supplies the ordered axes, stored
inverse spacings, distinct wall planes, closed carriers and lane
placement, including the incident slots. These are conditional
results about the modeled operations.

[Energy](Navier/StaggeredCapture/Energy.lean) proves the work identity
for `add_viscosity` with the link weights of `energy_rates_in`. Normal
components meet a fixed face a full spacing away, tangential ones meet
the wall halfway. Pinned rows own no tangential links. For solenoidal
velocity, `Walls.energy_balance` and `Walls.scalar_balance` give the
two work identities with nonnegative losses at nonnegative diffusivity
or viscosity. Force work and moving-wall power can have either sign.

[Hydrostatic](Navier/StaggeredCapture/Hydrostatic.lean) constructs the
pressure potential of a constant acceleration on walled axes. With zero
divergence it does no work. [Buoyancy](Navier/StaggeredCapture/Buoyancy.lean)
proves that `Flow` can remove this part of the acceleration and fold the
periodic part into the drive. `Mesh.axis_ledger` identifies the exact
polynomial in `add_buoyancy_work_in` on any subset of the moving faces.
For a buoyancy vector with a potential, `Walls.coupled_balance` subtracts
the corresponding scalar moment from kinetic energy. Centred transport
cancels the buoyancy work, leaving the diffusion and wall source terms.

[Driving](Navier/StaggeredCapture/Driving.lean) adds any finite number of
overlapping drags. The three exact work polynomials combine into the work
of the exact total acceleration. Stationary walls and drags toward rest
cannot increase kinetic energy on their own. In the Rust ledger,
`driven_work` instead uses the rounded applied acceleration at each face.

[FaceTerms](Navier/ExactSumCapture/FaceTerms.lean) builds the signed
inputs to [`push_exact`](../crates/navier-core/src/staggered/sum.rs).
It derives the force, averaged buoyancy and overlapping drag polynomials
from the binary64 words, including the exact sign change at zero.
[Spatial](Navier/StaggeredCapture/Spatial.lean) connects the captured
accumulator to [`BodyForce::push`](../src/flow/body_force.rs).
`stored_work` uses scaled face sums for the individual ledgers.
`stored_applied` uses triples of the weight, rounded acceleration and
velocity. Given the moving-face visits and zero wall-normal velocity,
it expresses the result as the three exact work terms plus the work
of face rounding and a potential times the residual divergence.
Only the latter correction vanishes for every solenoidal field.
The report conversion uses the three stage samples below.

These are spatial identities in exact arithmetic, per unit cell volume.
They leave layout, wall dispatch, traversal, reductions and roundoff to
separate checks. [The Rust tests](../crates/navier-core/tests/staggered/balances.rs)
check the assembled rows and boundary indexing on dyadic grids, with
exact equality even for velocities with nonzero divergence.

[RowUpdate](Navier/RowUpdate.lean) proves the common in-place loop
invariant for RK3, pressure correction, divergence, convection and
diffusion. Each captured body proves its own read order, arithmetic,
update and stop case. In
[GradientRow](Navier/StaggeredCapture/GradientRow.lean) both pressure
slices cover the moving output row. On a periodic last axis,
[PeriodicGradient](Navier/StaggeredCapture/PeriodicGradient.lean) takes
the jump across the seam first. It proves that writing the remaining
slice back preserves that first result, even with a longer pressure
buffer containing other rows.

[BinaryGradient](Navier/StaggeredCapture/BinaryGradient.lean) instantiates
both captured paths of
[`subtract_gradient`](../crates/navier-core/src/staggered/operators.rs).
For a moving face, `Applied.finite_iff` checks the raw pressure difference,
its product with the stored inverse spacing and the final subtraction
in order. A finite lane incurs three nearest-even allowances, with the
first scaled by the inverse spacing. Equal real potentials contribute
zero error, though a zero velocity can change sign. The adapter supplies
the moving rows, cell neighbours and inverse spacing. Rust tests compare
every stored face to individual cell reads and cover the seam, raw jump
overflow, unfused arithmetic and wall-normal reset at closure.

[ConvectionRow](Navier/StaggeredCapture/ConvectionRow.lean) and
[ViscosityRow](Navier/StaggeredCapture/ViscosityRow.lean) track
the in-place additions in [momentum](../crates/navier-core/src/staggered/operators.rs)
and [scalar transport](../crates/navier-core/src/staggered/scalar.rs).
The convection adapter reads three transported values and two pairs
of carriers at each position. The two carriers of a pair can share a
slice, as they do for a scalar. One call adds **one** directional
increment to the old rate. Diffusion instead starts at positive zero,
folds all the directions, then adds the result to the old rate once.
The proofs preserve this order for arbitrary total arithmetic,
including nonassociative addition. They assume the adapters supply
the covering slices and the layout order.
[Word comparisons](../crates/navier-core/tests/staggered/momentum.rs)
reconstruct both passes on physical faces, including moving and
free-slip walls, corners, periodic seams and untouched normal slots.
At a base of `2^54`, the two different groupings of the increments
`-2^54` and `1` produce `1` for convection and `0` for viscosity.

[Rounded](Navier/StaggeredCapture/Rounded.lean) pairs a binary64
word with its real target, an error allowance and a safety condition.
An operation is safe iff its operands are safe and the exact operation
on their **decoded words** lies strictly between the overflow
midpoints. This is equivalent to finiteness of the result. The
allowance applies only in that case. A product uses the smaller of
the two bounds from expanding its input errors in opposite orders.
This lets a zero carrier with zero allowance eliminate the error in
a finite transported ghost.

[RoundedFold](Navier/StaggeredCapture/RoundedFold.lean) charges
each partial sum at its rounded inputs.
[BinaryConvection](Navier/StaggeredCapture/BinaryConvection.lean)
chains the captured directional updates in order.
[BinaryViscosity](Navier/StaggeredCapture/BinaryViscosity.lean)
keeps the separate positive-zero fold. Each invocation allows an
individual row placement, including an arbitrary split into slabs.

[BinaryMomentum](Navier/StaggeredCapture/BinaryMomentum.lean)
ties these calls together on one moving face. It uses the stored push,
the same neighbours for both passes and the same inverse spacing
`g` in `0.25 * g` and `nu * (g * g)`. `Lane.Applied.same` fixes the
modeled word. On a nonfinite operand the model propagates a marker.
It distinguishes finite results from nonfinite ones without
predicting a NaN payload or infinity sign. `finite_iff` tests all
intermediate operations,
including ghost and coefficient construction when supplied as
rounded expressions. `error` bounds the difference from the real
stencils on the supplied targets. Each directional sum includes
its own rounding allowances, followed by one addition between
passes. The [regressions](../crates/navier-core/tests/staggered/momentum.rs)
cover coefficient underflow, partial sum overflow and a nonfinite
ghost multiplied by zero.

[QuarterSpacing](Navier/StaggeredCapture/QuarterSpacing.lean)
uses the [layout check](../crates/navier-core/src/staggered/layout.rs)
that the rounded inverse square is normal. This implies that the
inverse has a biased exponent of at least three. Reducing that
exponent by two preserves the entire significand. The quarter
factor therefore has zero error. The square and its multiplication
by viscosity still carry their own allowances.

[BinaryGhost](Navier/StaggeredCapture/BinaryGhost.lean) evaluates the
captured ghost on the actual word of the adjacent face. A free-slip
wall copies it, including the sign of zero. For a prescribed
tangential speed, doubling must stay in range and is then exact.
Only the subtraction can round.
[MomentumLinks](Navier/StaggeredCapture/MomentumLinks.lean)
identifies these neighbours with the two ends in the viscous
balance. The tangential carriers at a cut both vanish. Thus the
real advection target agrees with the cyclic formula even at a
moving wall. This cancellation does not license ignoring an
overflowed ghost.

[MomentumDirection](Navier/StaggeredCapture/MomentumDirection.lean)
and [MomentumGrid](Navier/StaggeredCapture/MomentumGrid.lean) turn
the two row calls into a bound at each physical moving face and a
work bound against any closed test field. The adapter supplies the
physical grid, closure, ordered row inputs, applied push and the
correspondence between word positions and faces. The two passes
share one ordering. `Grid.Applied.same` permits different partitions
with those inputs. Fixed normal rate slots are discarded by closure
and need no finiteness premise.

[DivergenceRow](Navier/StaggeredCapture/DivergenceRow.lean) follows
both loops in [`divergence_row`](../crates/navier-core/src/staggered/stencil.rs).
The adapter supplies the two face slices per axis and models the
closure by checked array and slice reads. The loops overwrite every
lane independently of the old output. Each cell starts at positive
zero and accumulates in layout order. Reordering axes can lose a
different term.

[BinaryDivergence](Navier/StaggeredCapture/BinaryDivergence.lean)
charges the raw jump, its product with the stored inverse spacing and
the addition to each rounded partial sum. `Applied.finite_iff` requires
every intermediate to stay below the overflow midpoint in magnitude.
Scaling can come too late to rescue a jump. The
[Rust tests](../crates/navier-core/tests/staggered/balances.rs)
check the read adapter on split slabs, walls and periodic seams in
two and three dimensions. This is the ordinary
[`divergence`](../crates/navier-core/src/staggered/operators.rs)
used for the Poisson right hand side. `divergence_of_sum` uses a
separate expansion.

[Maximum](Navier/PeakCapture/Maximum.lean) proves the
[maximum magnitude scan](../src/flow/peak.rs) used in
[`Flow::max_divergence`](../src/flow.rs), the projection potential
and the [checkpoint reader](../src/flow/io/checkpoint.rs).
The sign bit is cleared before comparing words. Any infinity or NaN
makes the result positive infinity, so a finite limit rejects an
unrepresentable cell even when all the face values are finite.
`Capped.le_iff` equates a bound on the finite result with the same
bound on every absolute sample. The adapter models `f64::to_bits`
and `from_bits` as identities on the stored words.

[MeasuredDivergence](Navier/StaggeredCapture/MeasuredDivergence.lean)
fixes the order of the axes, matches each lane to the two incident
faces, and takes the maximum over a bijective enumeration of the
cells. `Evaluation.peak_safe` characterizes a finite diagnostic by the
operands and intermediate operations in every row. Given that check,
the diagnostic differs from the real maximum on the stored velocities
and inverse spacings by at most the largest cell allowance. For an
individual cell, `cell_bound` needs only its own allowance.
This is a measurement error bound. It places no condition on the
accuracy of the elliptic solve.

### RK3 and the ledgers

[Kernel](Navier/RK3Capture/Kernel.lean) proves the order, weights, divisor
and entire row loop in [rk3.rs](../src/flow/rk3.rs). `Stage::update` is
shared by scalar and velocity in serial and pooled steps. The loop accepts
a longer committed slice and leaves the unread tail alone until its turn.
[Quadrature](Navier/RK3Capture/Quadrature.lean) composes the three extracted
scalar loops. The final increment equals `dt (a + b + 4 c) / 6` for successive
rates `a, b, c`. Half the squared norm has an additional time defect, per
degree of freedom,

```text
dt² / 72 · [3 (a - b)² + 2 (2 c - a - b) (4 c + a + b)].
```

It is fourth order for bounded rates with `a - b = O(dt)` and
`2 c - a - b = O(dt²)`. [Balance](Navier/RK3Capture/Balance.lean) combines
the spatial laws with this identity. Scalar mass has no time defect.
Scalar and velocity squared norms retain the defect and the nonnegative
weighted diffusion losses. For projected velocities the hypotheses include
the three closed, solenoidal stage samples and the effective rates with the
stage pressure correction. The projection algorithm and floating-point
stage evaluations remain outside these proofs.

[Shares](Navier/RK3Capture/Shares.lean) evaluates both divisions on
binary64 words. The quarter is exact. The last share has bits
`0x3fe5555555555555` and lies below `2/3` by `1/(3 · 2^53)`.
[BinaryAdvance](Navier/RK3Capture/BinaryAdvance.lean) instantiates
the arithmetic traits of `Stage::advance` with these word operations.
A finite lane implies finite contributing operands. The first stage
can overwrite any scratch value. `Binary64.observed` bounds the lane's
difference from the real update at the stored inputs. It charges the
rounded product and final addition, and in the later stages the
difference from the base, addition of the product and multiplication by
the share. Only the last stage adds the share shortfall times the
magnitude of the rounded change. The [Rust tests](../src/flow/step/tests.rs)
check this bound with exact rationals, half-subnormal ties and a product
that would leave a different result under fused arithmetic. The adapter
assumes separate nearest-even instructions with gradual underflow.

[BinaryRow](Navier/RK3Capture/BinaryRow.lean) specializes the same
`Row.map` proof to binary64. Each observed word refers to one index
in the four slices of a completed row call. For
[ScalarSlabs](Navier/RK3Capture/ScalarSlabs.lean) the second and third
writes consume the previous output without an intervening projection.
The adapter assigns each physical cell a slab and slot.
`Field.Scalar.agree` proves equality of the three stages and final
words across assignments with equal committed words and equal rate
words at each stage. It does not establish equality of rate computation
or worker synchronization.

[UpdateDrift](Navier/RK3Capture/UpdateDrift.lean) needs only the final
cell words to be finite to recover finite stage inputs. Errors in the
three state writes reach the final mass with weights `1/6, 2/3, 1`.
These differ from the weights on the stage rates. The Rust regressions
compare full and split rows, including empty slabs, and check the
overflow midpoint from both signs.

[Projection](Navier/RK3Capture/Projection.lean) follows each moving
velocity through the captured update and pressure rows. The adapter
supplies the common face index, the unscaled potentials after each
solve, the stored inverse spacings and the positive zeros imposed by
[closure](../crates/navier-core/src/staggered/fields.rs). A
[worker slab](../src/flow/pool.rs) can retain arbitrary raw values on
the fixed normal faces. Equal moving inputs, rates, inverse spacings and
potentials suffice for bitwise agreement of all assembled velocities.

[SampleWord](Navier/RK3Capture/SampleWord.lean) shows that no nonfinite
word can have the same integer decoding as a finite sample.
[ProjectionInputs](Navier/RK3Capture/ProjectionInputs.lean) uses this
to recover finite output words from the kinetic measurement.
Following the three rows backwards then gives finite stage velocities,
active rates, predictions and pressure operands. In a nonempty box
with isolated cuts every cell touches a moving face, so
all potential words are finite. [ProjectedStep](Navier/RK3Capture/ProjectedStep.lean)
uses the exact span `share · dt` to express the measured correction as
an effective pressure gradient. Its division is purely mathematical.
The rounding of the third share is already charged in the prediction.
A moving face pays both the prediction and gradient allowances. A
fixed face pays zero. [The rational checks](../src/flow/step/tests/projection.rs)
compare each write and the final increment at the periodic seam, down
to a time step where dividing the potential in hardware would overflow.

[Kinetic](Navier/RK3Capture/Kinetic.lean) drops the exact update and
solenoidal hypotheses. At closed stage velocities, `Kinetic.balance`
separates the time defect from three perturbations. A state update error
changes both the final energy and the samples used for work. A rate error
does work against the sampled velocity. Divergence couples to pressure
and to the squared speed on each incident face. All three corrections
vanish under the original exact stage hypotheses.

[DivergencePower](Navier/RK3Capture/DivergencePower.lean) gathers the
advection defect at each cell. Its coefficient `K` is one quarter of
the sum of the squares of the two incident velocities on every axis.
[ProjectionWork](Navier/RK3Capture/ProjectionWork.lean) pairs
`potential - share · dt · K` with the discrete divergence of the
velocity sampled **before** that stage. The potential comes from the
solve **after** that stage's prediction. These three pairings have
weights `1/6, 2/3, 1` because pressure is subtracted after blending.
A constant shift of the decoded potential drops out of each exact
pairing. The remaining rate discrepancy concerns the pre-projection
forcing, convection and viscosity. The elliptic solve is unconstrained.
Here divergence is evaluated in real arithmetic on stored words.

[SharedGradient](Navier/StaggeredCapture/SharedGradient.lean) compares
the pressure correction on the prediction with the same correction
on zero faces. The second result is the exact negative of the rounded
gradient in real arithmetic. Both calls use the same potential words
and spacing, so the difference from adding that result to the prediction
costs only the final subtraction. A fixed normal face costs nothing.

[ProjectionStencil](Navier/RK3Capture/ProjectionStencil.lean) follows the
[Poisson right hand side](../src/flow.rs) after normal closure and
the [stencil check](../src/flow/poisson/tests.rs) on the measured
potential. Let `r` denote the rounded divergence of the prediction,
`z` the pressure correction from zero, and `a` the rounded divergence
of `z`. The solve residual has sign `r + a`. No bound on its size
is assumed. At each cell, the real divergence of the projected
velocity differs from this sum by at most the two divergence
allowances plus the inverse-spacing-weighted subtraction allowances on
both faces of every axis. A fresh floating-point divergence reading
adds its own allowance. The adapter supplies the pressure words
and aligned moving rows. The proof does not verify the FFT.

[StencilReport](Navier/RK3Capture/StencilReport.lean) models the two
separate roundings of `a + (r - level)` used in the stencil check.
A finite comparison implies finite inputs. A finite measured maximum
bounds the difference of each exact projected divergence from
`level` up to the local allowance. [ProjectionMean](Navier/RK3Capture/ProjectionMean.lean)
proves that the exact divergence sums to zero and that the mean of
`r` is covered by the mean of its cell allowances. Subtracting the
real mean of the comparison words removes any constant level, even
an inaccurate one, at the cost of the mean allowance. With only
the peak, twice its value plus the local and mean allowances suffice.
These projection bounds assume a valid stage run and finite final
velocity words.
The [rational tests](../src/flow/step/tests/stencil.rs) run the actual
solver, including a split solve with a deliberately inaccurate level
in the comparison.

[EnergyWord](Navier/RK3Capture/EnergyWord.lean) follows the five finite
fields in [EnergyLedger::residual](../src/flow/step.rs) through captured
addition and conversion. The signed list uses the applied work, which
can differ from the sum of the three separate work diagnostics. Sign
changes are modeled as exact negations of binary64 words. Both ledgers
use `ledger_sum`. Its single nearest-even conversion returns zero exactly
on cancellation, always with positive sign, since every term is an
integer multiple of the least subnormal. The exact sum is finite after
conversion iff its magnitude is below `2^1024 - 2^970`, irrespective of
partial sums. Rust propagates nonfinite inputs and checks the residual
before committing the step.

[EnergyLedger](Navier/RK3Capture/EnergyLedger.lean) decomposes this sum
on the recorded velocities and rates. `EnergyWord.ledger_error` bounds
the finite word's distance to the time defect. It includes the three
perturbations, the weighted discrepancy of the extended stage reductions
and six conversion bounds. These cover the two kinetic measurements,
the three weighted reports and the residual. It takes the observed
driven word from a certified work schedule.
[Wide](Navier/RK3Capture/Wide.lean) applies the captured stage order,
weights and divisor to the stored dissipation and wall rates. These
already include cell volume. The conversion proofs use the two observed
kernel results, including when a rate falls below the binary64 range.
A finite dissipation report remains nonnegative for nonnegative time
and stage losses.

[RateGrid](Navier/RK3Capture/RateGrid.lean) and
[RateOwners](Navier/RK3Capture/RateOwners.lean) give the connection
between the row traversal and the physical grid. The lower normal face
is fixed in storage. The upper normal face is a zero in a ghost layer.
Each contributes a full link. A tangential seam contributes two half
links, except on a pinned row, where both links are absent. Reassigning
the upper visit to the preceding moving face is a permutation of the
records before pricing. The required separation of pinned faces follows
from the minimum Cartesian width of three.

[RateReduction](Navier/RK3Capture/RateReduction.lean) binds one pair
of reductions per stage to the stored rates. Its adapter supplies
closed velocities. For nonzero viscosity the observed segments must
cover the moving faces, with face and ideal neighbor values, wall kind,
speed and inverse spacing intact.
[RateReports](Navier/RK3Capture/RateReports.lean) bounds each finite
field and their difference relative to discrete viscous work. It
derives the sign of the dissipated field from nonnegative time,
volume and viscosity.

[CertifiedEnergy](Navier/RK3Capture/CertifiedEnergy.lean) closes
the rate term in the preceding decomposition.
`EnergyWord.certified_error` bounds the residual's distance to the
time defect by the absolute dynamical perturbation, six conversion
allowances and

```text
|dt| (B₁ + B₂ + 4 B₃) / 6.
```

Each `B` is the sum of the two stage allowances obtained by propagating
the local errors through ordered reductions. `measured_error` keeps the
signed dynamical perturbation with the time defect. `exact_dynamics`
removes it under the exact update, rate and solenoidal hypotheses,
without assuming exact diagnostics. `finite_residual` gives a sufficient
strict overflow test for every scratch buffer. These are bounds for the
observed arithmetic on finite inputs. They do not verify the padded
slice traversal, the hardware or the pressure solver.

[Inviscid](Navier/RK3Capture/Inviscid.lean) covers either sign of zero
viscosity in [Equations::account](../src/flow.rs). The adapter supplies
one zero per layer, with no row visits. `ReducedStage.inviscid`
characterizes this fold for any number of layers. The sign rule for
adding two zeros gives positive zero unless both operands are negative.
The captured split preserves the power sentinel. For a positive time
step, `Recorded.inviscid` gives the positive zero word for both wall
work and dissipation. `inviscid_error` needs just four conversion
allowances, for the kinetic pair, applied work and residual.

`EnergyWord.Recorded.agree` fixes all five report words and the residual
bits across certified schedules with common velocity samples, stage
rates, applied work, time step and volume. The extended rate reductions
themselves need not be exact. The [regressions](../tests/flow/ledger.rs)
compare exact rational distances
and scale a moving-wall step until its gain plus loss exceeds the
binary64 range while every reported entry remains finite.

[QuadraticCharges](Navier/RK3Capture/QuadraticCharges.lean) propagates
the write allowances into kinetic energy. For final velocity
component `u` and effective rates `b, c` in stages two and three,
the sensitivities multiplying the three weighted errors are

```text
u - dt (b + c),    u - dt c,    u.
```

The exact drift in the balance is their weighted dot product with
the errors, less half the squared final state drift. Only the lower
endpoint needs that square. The [cancellation regression](../src/flow/step/tests/projection.rs)
sets all three samples and the final velocity to zero. Subtracting
the rounded third share after a unit kick leaves an energy error of
exactly `-1/2 · (1/(3 · 2^53))²`.

[ProjectionInterval](Navier/RK3Capture/ProjectionInterval.lean) sums
both endpoints over the faces. [ProjectedEnergy](Navier/RK3Capture/ProjectedEnergy.lean)
centers the residual interval on the time defect plus the signed
divergence and rate contributions. `EnergyWord.Projected.interval`
includes the measured reductions, all six conversions, and the
asymmetric state allowances. `Projected.finite` requires the interval
**before** the last conversion to lie strictly between the two overflow
midpoints. It gives the same finite word on every scratch buffer.

[ProjectionCases](Navier/RK3Capture/ProjectionCases.lean) specializes
the bound to zero viscosity and to exact nonpressure rates with
solenoidal samples. The latter still charges the stage and pressure
rounding. With fixed moving inputs, potentials, spacings, forcing,
time and volume, changing the slab assignment preserves all five
ledger words and the residual when the extended rates agree.
Inviscid flow needs no separate rate comparison. These results retain
the hardware, solver and placement assumptions described above.

[DivergenceEstimate](Navier/RK3Capture/DivergenceEstimate.lean) uses
one constant offset per sample. Each sample can use its own rounded
divergence. Alternatively, `Readings` takes the initial divergence
and the stencil observations from solves **one and two**. Each solve
controls the next sample. The third potential enters the coefficient
of the third sample, but its projected velocity only enters the final
state. The comparison probes are optional observations. Stepping
does not compute or store them.

[DivergencePairing](Navier/RK3Capture/DivergencePairing.lean) centers
each stage's coefficient `q = potential - share · dt · K` in real
arithmetic. The exact divergence sums to zero, so this preserves its
work. The centered coefficient also sums to zero, cancelling the
unknown constant in the observations. For readings `y` and local
allowances `e`, the stage estimate and its error bound are

```text
sum (q - mean q) · y,    sum |q - mean q| · e.
```

Changing a binary64 level **before** rounding can change the
comparison words and their allowances. This result only removes the
constant after decoding.

[SampledEnergy](Navier/RK3Capture/SampledEnergy.lean) combines the
three signed estimates and allowances with weights `1/6, 2/3, 1`
and the cell volume. `Projected.sampled_interval` and
`Projected.sampled_finite` preserve the distinct state endpoints and
the strict overflow tests. The nonpressure rate discrepancy remains
in the center. [PeakEnergy](Navier/RK3Capture/PeakEnergy.lean) replaces
the signed cells by their three maxima. For each stage this adds
`peak · sum |q - mean q|` to the local error bound and removes the
signed estimate. No factor of two or mean allowance is needed for
work. The proof still uses the row allowances and the actual
potential words. The [three-stage regression](../src/flow/step/tests/stencil.rs)
checks both bounds and verifies that omitting the centering would
break the signed estimate for its chosen level.

[MomentumPower](Navier/RK3Capture/MomentumPower.lean) specializes
the rate discrepancy to the two captured passes with the mesh
links above. Each stage starts its moving rows at the same applied
push used for driven work. A finite committed velocity forces
finite inputs back through the stage and pressure calls, then
through both passes. If `e` is the local momentum allowance, its
contribution to either endpoint is

```text
P(s) = sum over moving faces of |sample(s)| · e(s)
volume · dt · (P(first) + P(second) + 4 P(third)) / 6.
```

[MomentumEnergy](Navier/RK3Capture/MomentumEnergy.lean) thus removes
the unknown rate work from the center. `Projected.momentum_interval`
keeps the signed divergence estimate and the time defect.
[MomentumPeaks](Navier/RK3Capture/MomentumPeaks.lean) centers
`Projected.momentum_peak` on the time defect alone. Both versions
give strict pre-conversion overflow tests and a zero-viscosity
specialization. The three-stage regression independently sums
face fluxes paired with velocity jumps and subtracts pressure work
after undoing each stage blend. It leaves half the projection
uncorrected so that both later samples exercise the pairing.
The [rate check](../src/flow/step/tests/stencil/momentum.rs)
runs both Rust passes before each update. It checks the moving
words, each local allowance and the integrated power error using
exact rationals. An independent check starts from the actual kinetic
energy change. It subtracts pressure and transport work, applied push,
viscous link work, state write errors and squared stage increments.
This recovers the integrated rate error without reusing the RK3 rate
weights or their volume and time scale.

[MomentumAgreement](Navier/RK3Capture/MomentumAgreement.lean) proves
bitwise rate agreement **in stage order** on the same mesh with
the same cuts, viscosity and timestep. Both runs share the initial
moving faces, axis order, wall words, spacings, applied push words
and potentials. Normal scratch rates may differ.
`Projected.momentum_agree` also fixes the cell volume to compare
ledger words and the residual across schedules. Nonzero viscosity
still requires agreement of the separate extended work reductions.
The relation to Rust assumes correct row placement, forcing inputs
and pressure outputs. It does not certify the FFT or how those
pushes were built.

[WeightWords](Navier/RK3Capture/WeightWords.lean) relates the exact
binary64 words of one and four to the captured stage weights.
[WorkReports](Navier/RK3Capture/WorkReports.lean) uses the captured
order and divisor to prove the final word for two schedules visiting
the same weighted moving-face rows. The individual ledgers scale full
face accumulators. The applied ledger takes triples with the actual
rounded acceleration. Both compute one nearest-even conversion of
`volume * dt * (a + b + 4 c) / 6`. The visit correspondence, closed
stage velocities and the floating-point face samples are inputs.

[GroupGrid](Navier/ExactSumCapture/GroupGrid.lean) and
[GroupUpdates](Navier/ExactSumCapture/GroupUpdates.lean) cover another
scaling after a partial has already absorbed three factors. The low
word follows from divisibility and the high word from magnitude.
The actual scale exponent determines how many words have to be free.
A tree with fewer than `2^64` updates fits, including all its subtrees.

[GroupSamples](Navier/RK3Capture/GroupSamples.lean) verifies the
velocity sum in [`Equations::account`](../src/flow.rs).
[GroupBuoyancy](Navier/RK3Capture/GroupBuoyancy.lean) follows
[`add_buoyancy_work_in`](../crates/navier-core/src/staggered/scalar.rs)
through both triple products per face, two optional subtractions of
the neutral contribution, the half coefficient and the stage weight.
The grid after the half is `2^-3223`. The last scale uses exponent
`-104` or `-102`, so it preserves even the bottom bit.
[GroupReports](Navier/RK3Capture/GroupReports.lean) proves
`force_reports` and `buoyancy_reports` from a permutation of stage,
axis and cell indices. They allow different groupings in each run.
The adapter supplies finite velocity, coefficient and field samples,
the stored periodic drive, and a reference only where a nonzero
walled neutral is subtracted. It supplies the row traversal, with
`2 · rows + 2 < 2^64` for each slab. The comparison in
[balances.rs](../crates/navier-core/tests/staggered/balances.rs)
subtracts facewise and grouped results before any rounding.

### Scalar mass and wall transfer

[Source](Navier/RK3Capture/Source.lean) treats the volumetric source as
fixed during a step, as in [`Carried::ledger`](../src/flow/scalar.rs).
`source_mass` separates wall inflow and `dt · volume · ∑ q`. The
source power samples all three scalar fields. `source_energy` retains
both the divergence correction and time defect. For closed solenoidal
stage velocities and a compatible buoyancy potential, `source_coupled`
cancels the kinetic and scalar exchange and keeps the source moment.

[Residual](Navier/RK3Capture/Residual.lean) and
[ScalarLedger](Navier/RK3Capture/ScalarLedger.lean) also cover inexact
stage samples. Rate errors carry weights `dt (1, 1, 4) / 6`. Errors in
the stage results propagate with weights `(1, 4, 6) / 6`.
`cell_integral` proves the exact accumulator value for finite samples
given one visit per cell.
[CellWorkers](Navier/RK3Capture/CellWorkers.lean) checks the captured
`Stage::completes_step` selector. For any assignment of those slabs
to workers, `Dispatch.integral` proves equality of all 136 words and
the active window with the serial integral at the last stage. This
assumes the pool hands out each slab once and the slabs cover the
grid once. Synchronization and unwinding remain Rust obligations.
`Report.decomposition` runs the signed
accumulation of the four finite ledger words and expresses its value
before final conversion as the sum of transport and reporting errors.
[CellReports](Navier/RK3Capture/CellReports.lean) finishes conversion
of the serial and pooled mass, the sampled source and the four-word
residual. `Report.residual_error` bounds a finite residual's distance
from the transport error by the reporting discrepancy plus one
rounding bound on the exact four-term remainder. This separates the
final rounding from errors in the stencil and wall-rate evaluation.
[Inflow](Navier/RK3Capture/Inflow.lean) models the actual branches of
[`Carried::add_inflow_rate`](../src/flow/scalar.rs). Prescribed flux
uses one triple product even at zero diffusivity. A held side with
positive diffusivity prepares the unrounded product of diffusivity and
the sampled gradient, then scales by weight and area. Periodic axes,
insulation and inactive held sides contribute no terms. Each run uses
one axis permutation for all three stages. With fewer than `2^61`
axes, all such orders give the same word for `dt · (a + b + 4 c) / 6`.

[WallRates](Navier/RK3Capture/WallRates.lean) relates those samples to
the two ends of each cut link. The exact evaluation discrepancy is
the area error times the sampled inward flux plus the integrated
error in the held gradient at the ideal area. This identity holds
for arbitrary finite area and active gradient words, supplied sides
and mesh cuts, and nonnegative diffusivity.

[HeldRow](Navier/StaggeredCapture/HeldRow.lean) checks the captured
row reduction in [`wall_gradient`](../crates/navier-core/src/staggered/scalar.rs).
Each row sums `held - cell` from negative zero. The plane adds each
completed row to a sum starting at positive zero. A last-axis wall
visits one cell per row. [RoundedDivision](Navier/StaggeredCapture/RoundedDivision.lean)
charges for conversion of the face count beyond the consecutive
integer range and for division by that word.
[HeldGradient](Navier/StaggeredCapture/HeldGradient.lean) checks
`(2 * inverse) * (gaps / faces)` and bounds the error in the mean
times the exact face count. Only the real sum can ignore row order.
The adapter identifies the nonempty plane, its packed rows in the
order read, and one visit per adjacent cell.

[WallArea](Navier/RK3Capture/WallArea.lean) checks the captured
`faces * (volume / spacing)`. It bounds the difference from
`volume · stored inverse · face count`, including the rounding of
`1 / spacing` and any face-count conversion. The [area regression](../tests/flow/source.rs)
distinguishes all three evaluation orders on a 10 by 4 channel.
These bounds take the stored positive spacing, cell volume and the
integer face count as geometry inputs. They assume nearest-even
conversions and operations, including the cast from the integer count.

[LedgerInputs](Navier/RK3Capture/LedgerInputs.lean) checks serial
and carried mass words and the optional source. In
[InflowBalance](Navier/RK3Capture/InflowBalance.lean),
`Report.ledger_error` bounds a finite residual relative to the discrete
transport error by the signed wall discrepancy in absolute value and
five rounding bounds. Under exact stage and wall evaluation only the
conversion bounds remain. The mixed-wall tests in
[source.rs](../tests/flow/source.rs) check changing stage gradients
and a held contribution below the least subnormal that survives
integration beside a prescribed flux.

[ScalarResidual](Navier/RK3Capture/ScalarResidual.lean) replaces the
state update error in that transport term with the propagated charges
from the binary64 row calls. As for the kinetic measurement, the
recorded mass supplies finite output samples for either traversal.
The signed center of `Report.scalar_error` is the volume-scaled integrated
rate discrepancy minus the integrated wall evaluation discrepancy.
The remaining allowance consists of the volume-scaled state charges
and the five conversions. `finite_scalar`
gives a sufficient condition for a finite result on any scratch buffer.

[WallScan](Navier/RK3Capture/WallScan.lean) ties both ends to the
same plane count and inverse spacing used for transport. A held end
needs rows only for positive diffusivity. The upper end samples the
predecessors of the lower seam. The area error multiplies the signed
sum of the two evaluated intensities before taking its magnitude.

[ScalarMass](Navier/RK3Capture/ScalarMass.lean) combines these bounds
with both injection paths. `Transport.Measured.mass` bounds the absolute
remainder of the four recorded words by their conversion costs, state
writes, rates and wall evaluations. `residual` adds the last signed
rounding for a finite report. `finite` proves that report exists for
any scratch buffer when the bound is below the overflow threshold.
Neither result assumes a divergence-free velocity or an exact pressure
solve. They require the same ordered inputs, row coverage, finite
samples, geometry and recorded entries throughout the step.

### Scalar dissipation from measured divergence

[ScalarPower](Navier/RK3Capture/ScalarPower.lean) applies the quadratic
balance to the actual stage samples and rates. Write `I` for the RK3
rate integral, `E = ∑ c²/2`, `W` for wall power plus `⟨c,q⟩`, and `T`
for the signed time defect computed from the rounded rates. For a
divergence reading `d` at each sample the predicted loss per cell
volume is

```text
I(W - ⟨c² - mean(c²), d⟩/2) + T - (E_after - E_before).
```

Centering the square removes one unknown offset per reading because
the exact grid divergence sums to zero. [ScalarDissipation](Navier/RK3Capture/ScalarDissipation.lean)
bounds the integrated link loss about this prediction, scaling both
by cell volume. Rate and divergence errors widen both endpoints. The
write cost uses the final state and the later rates. Only the lower
endpoint pays half the squared drift bound. Nonnegative time, cell
volume and diffusivity allow a lower floor of zero.

[ScalarReadings](Navier/RK3Capture/ScalarReadings.lean) takes finite
outputs from the same mass record. It accepts direct divergence rows
or the initial field followed by the first two projection probes.
With peaks alone the measured divergence term moves entirely into
the allowances. This is an interval on the real link loss of the
decoded step. It adds no runtime diagnostic and implies no general
monotone decay of the scalar norm.

The [rational regression](../src/flow/step/tests/stencil/scalar.rs)
checks the mass and dissipation intervals on the same three stages.
It counts physical links once, samples two deliberately incomplete
projections, and checks that dropping either signed contribution
would miss the interval. The cases cover both injection paths, a
two-flux corner, an insulated wall and a held wall with zero or
positive diffusivity.

## Verify the stability limit

```sh
merci capture check exact-sum --verify-profiles --repo-root "$PWD"
merci capture check exact-round --verify-profiles --repo-root "$PWD"
merci capture check staggered --verify-profiles --repo-root "$PWD"
merci capture check flow-rk3 --verify-profiles --repo-root "$PWD"
merci capture check step-envelope --verify-profiles --repo-root "$PWD"
merci capture check step-roots --verify-profiles --repo-root "$PWD"
merci capture check step-significand --verify-profiles --repo-root "$PWD"
merci capture check step-reciprocal --verify-profiles --repo-root "$PWD"
merci verify run step-limit-proofs --repo-root "$PWD"
cargo test --locked -p navier --no-default-features --features io --lib -- flow::step::scaled flow::drag
cargo test --locked -p navier --no-default-features --features io --test flow step_limit
```

Run [drag-proofs](#verify-immersed-drag) as well to check how the
held-face scan supplies the drag ceiling used by the step limit.

[Decode](Navier/StepSignificandCapture/Decode.lean) proves that the
positive input to `Scaled::from_f64` is represented exactly, including
all subnormals, and that zero maps to the zero sentinel.
[Difference](Navier/StepSignificandCapture/Difference.lean) proves the
least upward bound for strictly ordered like-sign magnitudes. At most 52
doublings normalize a cancellation residue.
[Distance](Navier/StepSignificandCapture/Distance.lean) verifies the sign
test, sorting, cancellation, exponent arithmetic and sum or difference
dispatch for arbitrary finite signed words. Both signed zeros agree.
Rust handles `to_bits`, `from_bits` and nonfinite inputs outside the capture.

[Ceiling](Navier/StepSignificandCapture/Ceiling.lean) proves the extracted
[integer ceiling](../src/flow/step/scaled/significand.rs), including the
smaller spacing immediately below each power of two.
[Arithmetic](Navier/StepSignificandCapture/Arithmetic.lean) and
[Sum](Navier/StepSignificandCapture/Sum.lean) specialize it to products,
quotients and sums of positive normalized rates. The returned significand
and exponent adjustment give the least enclosing value. The sum proof
covers every `u32` exponent gap, even when the low term affects only the
rounding direction. These results use integer exponents before the Rust
wrapper handles an out-of-range `i32` scale. The wrapper and exceptional
inputs are covered by the Rust tests.

[Search](Navier/StepRootsCapture/Search.lean) proves termination and
adjacent brackets for the [extracted search](../src/flow/step/scaled/roots.rs)
for every possible library hint. A miss switches to bisection.
[Square](Navier/StepRootsCapture/Square.lean) checks the comparison
closure, perfect squares, and the exponent change at a power of two.
`sqrt_spec` bounds the exact input by the square of the returned value
from above for a numerator and below for a denominator. Its input exponent
is `2 e + odd`, the Euclidean split used by `Scaled` even for subnormals.

[Hypot](Navier/StepRootsCapture/Hypot.lean) proves that rounding the
aligned low square up to an integer preserves comparison with every
integer square. Even when the exponents are maximally separated, the
returned norm is the least enclosing grid point. Its predecessor is
too small, including across the change in spacing at two.
[Cube](Navier/StepRootsCapture/Cube.lean) verifies the multiword product
and its strict and non-strict comparisons. `cbrt_spec` gives the two
directions for the cube roots in the prescribed-flux bound, with
`3 e + j` as the input exponent for any `j` in `0..3`. Both proofs
use the same search and accept arbitrary hints.

[Quotient](Navier/StepReciprocalCapture/Quotient.lean) proves the
[extracted reciprocal](../src/flow/step/scaled/reciprocal.rs) for every
positive normalized significand and every `i32` exponent. The integer
division floors the exact quotient on the output grid.
[Grid](Navier/StepReciprocalCapture/Grid.lean) accounts for the boundary
between normal and subnormal words and carries across powers of two.

[Floor](Navier/StepReciprocalCapture/Floor.lean) relates the word order to
the exact real product. `reciprocal_floor` proves that a nonnegative finite
step is at or below the result if and only if its product with the supplied
rate is at most one. An infinite result gives a strict inequality for all
finite steps. `accepts_only_safe` transfers the guarantee to any exact rate
bounded above by the supplied rate. These results take the two fields of
a positive `Scaled` at the conversion boundary. Zero and nonfinite input
rates are dispatched separately by `recip_to_f64`.

[Forms](Navier/StepLimit/Forms.lean) bounds the symmetric and skew parts
of the frozen staggered operator on the real and imaginary components of
a mode. A paired diffusion link costs at most twice the sum of its endpoint
squares, as do the two half-spacing walls at a cut. The two transport
pairings share one oriented area per link. Keeping them together gives
the factor one in `A`. [Spectrum](Navier/StepLimit/Spectrum.lean) proves
the box `[-V, 0] × [-A, A]` for the scalar and projected velocity blocks
with a solenoidal carrier. Prescribed flux and fixed wall and drag targets
cancel in perturbations. The drag bound is on the sum at each face.
The velocity modes must be closed and solenoidal. The pressure gradient
then drops out of all four pairings.

[Ellipse](Navier/RK3Capture/Ellipse.lean) evaluates the three RK3 stages
on a frozen complex mode. An exact Bernstein expansion proves that the
squared modulus cannot grow anywhere in the closed half ellipse with
semi-axes `25127 / 10000` and `sqrt(3)`.
[Stability](Navier/StepLimit/Stability.lean) decodes the captured inward
binary64 endpoint and checks its successor. `Rates.box_iff` gives the exact
criterion for the enlarged box with imaginary reach
`A + sqrt(10 (G + F²))`. `Rates.accepted_modes` applies the reciprocal
proof to every finite admitted time step given an upper bound on that
rate. These are modal statements in real arithmetic. They do not bound
transient growth of a nonnormal operator or the coupled, changing flow.

[Policy](Navier/StepEnvelopeCapture/Policy.lean) executes the extracted
[`inverse_limit`](../src/flow/step/envelope.rs) with an interpretation of
the private `Bound` operations. [Value](Navier/StepEnvelopeCapture/Value.lean),
[Aligned](Navier/StepEnvelopeCapture/Aligned.lean) and
[Arithmetic](Navier/StepEnvelopeCapture/Arithmetic.lean) dispatch to the
extracted integer kernels. They account for exponent order, carry, saturation
at both ends of `i32`, zero and infinity. The theorem `accepted` composes
the directed roots, arithmetic, actual region constants and reciprocal.
Every admitted finite word satisfies the exact ellipse criterion and the
modal contraction bound. This assumes `Encloses` for the six inputs from
the field scans. Dispatch in `impl Bound for Scaled` and conversion of the
two small integer constants to binary64 are modeled in Lean. The combined
channel tests exercise that Rust boundary against exact rationals, including
independent exponents for all six rates.

[Axes](Navier/StepEnvelopeCapture/Axes.lean) verifies the extracted
advection and diffusion updates and folds them in axis order. The resulting
bounds dominate both the exact mesh rates and the sums using the supplied
finite stencil coefficients. [Assembly](Navier/StepEnvelopeCapture/Assembly.lean)
applies them to the pressure-projected velocity and scalar mode boxes.
`Fields.admitted` handles zero diffusivity, missing scalar transport and
nonfinite diffusion coefficients. It takes the face and wall speed maxima,
the reciprocal and stencil values, and the drag, change and flux measurements
as inputs. Field iteration, IEEE stencil evaluation and the early returns
are modeled at that boundary.

[Merge](Navier/StepEnvelopeCapture/Merge.lean) models the ordered streams in
[`highest_drag_rate`](../src/flow/drag.rs) and the min-heap contract. A pop
advances exactly one stream and precedes all remaining heads. These local
conditions suffice for global ordering and conservation of every face total.
The single-stream maximum uses uniqueness of faces within a drag.
[Overlap](Navier/StepEnvelopeCapture/Overlap.lean) runs the extracted
`DragRates` updates. Every prefix retains an upper bound for the open face
and for every face seen so far. `admitted_velocity` passes the resulting
peak through `velocity_box` to the RK3 response of a projected eigenmode.
The heap, iterator and face-key comparison remain Rust boundaries. A sparse
merge property test compares the actual peak with dense integer face totals.

[Drag](Navier/StepSignificandCapture/Drag.lean) proves that two binary64
successors of a normal finite peak cover nearest rounding of both the
velocity difference and its product with a positive rate, even across a
power of two. The difference lies on the least-subnormal grid. [Peak](Navier/DragCapture/Peak.lean)
supplies the ordering from the captured `highest_drag` loop. The sign-cleared
maximum maps any nonfinite pull to infinity. For a normal peak with two
finite successors, [Nearest](Navier/DragCapture/Nearest.lean) derives both
nearest-rounding witnesses from the binary64 operations. The comparison
includes the virtual successor of the largest finite value.
[Rescan](Navier/StepEnvelopeCapture/Rescan.lean) follows the extracted
guard and fallback updates. For a tiny peak or insufficient headroom it
recomputes the mathematical pull from the signed words and includes each
finite rounded stencil pull. `drag_change` carries both paths through the
spacing division and directed square root.
[Envelope](Navier/DragCapture/Envelope.lean) constructs these inputs from
the same held samples as the fast scan. Rust supplies matching component
slices and reuses the same operands in the fallback.

[Flux](Navier/StepEnvelopeCapture/Flux.lean) verifies the effective
buoyancy norm and the sum of cube roots for prescribed wall fluxes.
`corner` bounds the signed scalar injection into any cell given the
per-axis peaks. A layout has at least three cells per axis, so opposite
walls on one axis never inject into the same cell.
[Injection](Navier/StepEnvelopeCapture/Injection.lean) verifies the extracted
`source_injection` branch. A fixed volumetric source contributes the cube
root of its peak absolute rate. `covers_cell` bounds the signed sum of
that source and the incident fluxes, even when diffusivity is zero.
Downward cube roots of spacing and the final norm give `F`.
The zero shortcuts exclude indeterminate products. Component
magnitudes, rounded half coefficients, wall maxima and any finite
rounded stencil injection enter at the field-scan boundary. The wall
scan retains the largest finite product separately even if the opposite
wall overflows. `pair_rate` shows this gives the maximum of the two
wall bounds. The anisotropic corner regression checks the complete
Rust policy.

[Buoyancy](Navier/StepEnvelopeCapture/Buoyancy.lean) instantiates the
captured face stencil with deterministic nearest rounding to finite
values. Saturation extends the order through overflow for the scan.
The two diagonal samples bound every interior pair for either sign of
the coefficient. A periodic axis uses two signed references, one for
buoyancy and one for the combined push. A walled axis subtracts one
common hydrostatic offset. The word-level distance bound applies to
each reference, including cancellation and subnormal differences.

[Push](Navier/StepEnvelopeCapture/Push.lean) proves the extracted
`bound_push` update and its scan. It keeps the buoyancy norm and
componentwise applied peaks separate. The adapter supplies the scalar
range (including diffusive held walls), the signed endpoint samples,
the rounded half coefficient and the common reference words. In
particular, the proof assumes the diagonal samples agree with the
rounded stencil. It does not verify hardware rounding or fused
multiply-add. The Rust property test samples signed interior pairs.

[Change](Navier/StepEnvelopeCapture/Change.lean) verifies the extracted
`change_axis` kernel, including the downward spacing root shared by three
quotients. The fold preserves the Rust order of the two separate sums,
takes the maximum with the applied acceleration and adds each drag peak.
`base_formula` and `value_formula` recover the part of `G` without a
spatial body force.

[Spatial](Navier/StepEnvelopeCapture/Spatial.lean) takes the extrema
sampled by `Flow::set_body_force`. `Band.offset` gives the reference
between walls, and `Band.face` bounds every sampled acceleration relative
to it. `Band.cached` uses the extracted signed distance for both endpoints.
`measurement` includes the extracted `spatial_change` update for each
axis after the drag scan. A second fold starts from zero with the measured
peak of the combined push. `Applied.face` bounds every face after subtracting
the common offset and rounding once. `fused` and `walled` cover the diagonal
samples for both kinds of axis, including held values and a cell reference
that differs from the reference for pressure. The maximum of both folds
bounds both the separate terms and the applied push.

[Inputs](Navier/StepEnvelopeCapture/Spatial/Inputs.lean) expands the
finite operands of the scan and the work observer, including the
periodic drive, skipped uniform fields, two scalar samples, the neutral
reference and fewer than `2^61` matching drags per face.
[FaceWord](Navier/StepEnvelopeCapture/Spatial/FaceWord.lean) proves
that flat insertion and merging the separate terms give identical
accumulators. With a common pressure offset they produce the same
nearest-even word for any conversion scratch contents.

[Saturation](Navier/StepEnvelopeCapture/Spatial/Saturation.lean) and
[PeakWord](Navier/StepEnvelopeCapture/Spatial/PeakWord.lean) connect
the endpoint words to the measured maximum. Only the peak scan clamps
overflow to the largest finite magnitude. The actual write retains
infinity. [Peak](Navier/StepEnvelopeCapture/Spatial/Peak.lean) derives
`Applied` for an axis from the exact extrema and the selected offset.
`Push.peak` allows different slab trees over the same faces and bounds
each finite word written on those visits.

[Driven](Navier/StepEnvelopeCapture/Spatial/Driven.lean) connects
the observer to the weighted work report. Given the compatible offsets,
finite face words, closed velocities and fewer than `2^64` visits to
moving faces across the three stages, any two partitions of those
visits give identical reports. `Push.integrated_error` bounds a finite
report against work of the exact post-offset pushes. It charges the
local conversion errors weighted by absolute speed and one final
rounding. The scan at the start of the step does not bound later stages.
The [Rust tests](../crates/navier-core/tests/staggered/balances.rs)
compare reversed slab reductions, actual face writes and observer words.

[Certified](Navier/StepEnvelopeCapture/Certified.lean) is the entry point.
`Inputs.admitted` starts with the field data and an ordered merge of the
drag streams. It constructs all six channel bounds, then proves for the
returned word that

* the result lies between zero and positive infinity,
* a finite result is at most the exact reciprocal when the rate is positive,
* infinity implies strict slack for every finite binary64 step, and
* every admitted finite step obeys the exact rate inequality and contracts
  all frozen modes in the two boxes. `Inputs.scalar` and `Inputs.velocity`
  specialize this to the homogeneous scalar and projected velocity operators.

The proof is conditional on the scan inputs described above representing
the same flow, including the two views of each drag, the held-wall and
buoyancy samples, the absolute source peak over all cells, the same
moving faces and operands in the spatial scans and equal mesh spacings
in the scans and operators.
Rust traverses the fields, filters faces and caches the overlap maximum.
Lean models these interfaces and the iterator order. It runs the extracted
arithmetic kernels. The full-flow regressions compare squared limits with
exact rational rates for simultaneous drives and for a flux corner.

## Verify point interpolation

Run `merci verify run probe-proofs --repo-root "$PWD"` with the pinned tools.

[Weights](Navier/ProbeCapture/Weights.lean) checks the extracted
[clamp and bracket](../src/flow/probes/interpolate.rs). For ordered,
finite, nonnegative physical coordinates, the two differences and span
stay finite. The fraction uses the shorter distance, skips division at
either limit and lies in `[0, 1]` when decoded. A collapsed bracket
selects the first endpoint. If the initial quotient is subnormal or
rounds to zero at a positive gap, the kernel scales the numerator before
dividing again. For a gap of at least `2^-1074` and a span of at most
`2^576`, the stored weight in units of `2^-640` is at least the smallest
normal word. The span bound uses the layout's normal squared inverse
spacings and the machine cell count. Rust supplies those dimensions.

[Blend](Navier/ProbeCapture/Blend.lean) interprets the Rust callback as
the endpoint shortcuts or a word and two signed triple products in
`ExactSum`. The scale factor enters those products exactly.
It proves nearest rounding of `a + t * (b - a)` on the accumulator path
and containment between the active endpoints on every path. The
difference itself need not fit in a float.
[Tensor](Navier/ProbeCapture/Tensor.lean) proves that the real products
of the axis weights are nonnegative and sum to one. The extracted
bilinear and trilinear evaluations, rounding after **each** axis, stay
in any interval containing every active finite corner. Inactive corners
may use arbitrary finite placeholders.

[Wall](Navier/ProbeCapture/Wall.lean) proves that products of the other
distances give the convex inverse-distance mixture for two or three
positive distances. Rust chooses the physical bracket and boundaries,
handles zero distances and implements the callback and primitive
comparisons. Construction caches the wall values, leaving only the
field reads and tensor evaluation for each sample. The [wall quotient
search](#verify-wall-heat-transfer) uses exact signed products.
Rust tests compare its answers with independent rational midpoints. Lean assumes the supplied
field and wall values and binary64 primitives. It gives no
single-rounding guarantee for the whole tensor or lower bound on a
nonzero contribution after intermediate rounding.

## Verify wall heat transfer

Run `merci verify run ratio-proofs --repo-root "$PWD"` with the pinned tools.

For a plate with `A` faces, diffusivity `k` and grid inverse spacing
`g`, the inward flux is `2 g k sum(wall - cell) / A`.
[Flux](Navier/RatioCapture/Flux.lean) follows the captured insertions,
scaling and division by the face count. The signed magnitude digits
recover the exact stored integer. Even with three binary64 factors
there are enough low zero bits for the quotient and sticky bit in
[Population](Navier/ExactSumCapture/Population.lean). The result rounds
once, including signed underflow. An empty accumulator returns zero.

The two inward fluxes have opposite orientations. With `n` layers, wall
values `L` and `U` and adjacent cell sums `sL` and `sU`, their signed
mean divided by conduction reduces to

```text
n (A (L - U) + sU - sL) / (A (L - U)).
```

[Transfer](Navier/RatioCapture/Transfer.lean) proves this identity and
the signed comparison rule. [Search](Navier/RatioCapture/Search.lean)
proves termination and the greatest admissible encoding for the
[captured loop](../src/flow/ratio/search.rs).
[Bits](Navier/RatioCapture/Bits.lean) connects adjacent midpoints to the
global nearest-even specification. The overflow tie at `MAX + 2^970`
rounds to infinity. [Products](Navier/RatioCapture/Products.lean)
instantiates the comparisons with exact scaled additions and sign reads.
Its `rounded` theorem gives the magnitude bits. The same division is
used for the wall mixture in point probes.

Rust supplies the wall traversal, finite operand words, correct counts,
negated samples, magnitude slice layout, zero shortcuts and the two
accumulators. The quotient assumes a nonzero denominator with at most
2176 fractional bits and magnitude at most `2^2100`, and a numerator
of magnitude at most `2^4160`. Rust supplies the sign and half factors,
the adjacent words or overflow offset, and the final sign application.
[Heat regressions](../tests/flow/heat.rs) check both measurements against
rational intervals. These are instantaneous diagnostics. The step ledger
continues to use the row-wise gradient described
[above](#scalar-mass-and-wall-transfer).

## Verify physical line coordinates

Run `merci verify run line-proofs --repo-root "$PWD"` with the pinned tools.

[Grid](Navier/LineCapture/Grid.lean) checks the extracted
[spacing kernel](../src/flow/probes/line/spacing.rs). The accepted point
counts are 2 through 65,536. For `n` intervals and index `i` between zero
and `n`, the endpoints retain their exact bits. Every interior coordinate
is the nearest-even binary64 value of `((n-i) a + i b) / n`. Swapping
the endpoints and replacing `i` with `n-i` gives the same word.

[Mean](Navier/LineCapture/Mean.lean) instantiates the averaging callback
with the exact product ledger and the captured count division. A positive
sum of nonnegative integer multiples of finite binary64 coordinates is
at least one subnormal unit. This supplies the lower bound required for
rounding the quotient. [Bounds](Navier/LineCapture/Bounds.lean) proves
containment between the endpoint coordinates and monotonicity for
increasing coordinates. Reversal covers decreasing coordinates.

Rounding can collapse adjacent positions. Rust validates endpoints,
rejects repeated points and builds the [line](../src/flow/probes/line.rs)
from point stencils. It supplies the indices, bit conversions, accumulator
prefix and list of counts. The proof covers one coordinate at a time.
It gives no guarantee that a field is resolved between samples.

## Verify velocity at cell centres

Run `merci verify run cell-proofs --repo-root "$PWD"` with the pinned tools.

[Selection](Navier/CellCapture/Selection.lean) checks the captured
[face pair](../src/flow/probes/cell/pair.rs). A valid cell index needs
only reads below the row length. The last cell uses the first face on
a periodic axis and zero at an impermeable upper wall.

[Energy](Navier/CellCapture/Energy.lean) sums one component along its
own axis. Given the selected faces `a, b` of each cell, the real
midpoint is `m = (a + b) / 2`. For unit cell volume, the kinetic energy
of the stored faces exceeds the energy of these midpoints by exactly
`Σ (a - b)² / 8`. The energies agree precisely when all paired faces
agree. The lower normal velocity must also be zero on a walled axis.

[Binary](Navier/CellCapture/Binary.lean) assumes correctly rounded
binary64 midpoints of finite faces. Each result stays finite and
between its inputs. The real energy of the rounded values can lie
on either side of the ideal midpoint energy. The absolute difference
is at most `Σ max(|a|, |b|) max(2⁻¹⁰⁷⁵, |m| / 2⁵³)`. This excludes
rounding a subsequent sum of squares.

Rust supplies the closed velocity, row indexing, wall tags, final
`f64::midpoint` and the mapping between components and output fields.
[Regressions](../tests/flow/cell.rs) cover a divergence-free mode that
vanishes in the plot and a tie that raises its energy by one unit in
the last place. The solver measures energy on the staggered faces.

## Verify spatial and temporal statistics

Run `merci verify run statistics-proofs --repo-root "$PWD"` with the pinned tools.

[Population](Navier/StatisticsCapture/Population.lean) proves the captured
[counter](../src/flow/probes/stats/kernel.rs) advances exactly once or
fails at `u64::MAX`. Over real samples it identifies the spatial numerator
`n Σx² - (Σx)²` with `n` times the sum of squared deviations. The extracted
Welford correction updates that sum when adding a sample. Division by
the population size gives a nonnegative variance equal to the square
of the RMS. The empty population gives zero.

[Binary](Navier/StatisticsCapture/Binary.lean) interprets the same update
with binary64 operations. Given a finite scaled difference of magnitude
at most `2^400`, ordered finite counts with positive new count, and an
old nonnegative sum bounded by `n * 2^804`, the result stays finite and
nonnegative with the bound for `n + 1`, up to the counter limit. The
rounded variance in those units is finite and nonnegative, so its real
square root exists. The argument uses the old sum as a candidate for
nearest rounding at every addition.

[Survey](Navier/StatisticsCapture/Survey.lean) checks the extracted
whole-grid scan. The first scalar value starts both extrema and counts
once. Each remaining word appears once, in order. The minimum and
maximum occur in the grid and enclose every value. A face row appends
its words to those of the preceding rows.

[Volume](Navier/StatisticsCapture/Volume.lean) connects this sequence
to the exact sum and the exact sum of squares of finite inputs. The
population numerator divided by `n²` is the spatial variance, even
when the mean is unrepresentable. Any partition of one component's
lower faces gives the same real sum if the rows contain the same words
with their multiplicities. [Mixing](Navier/StatisticsCapture/Mixing.lean)
proves that this sum equals the sum of the exact cell midpoints on
each periodic or impermeable row. A permutation preserves both mean
and variance. Replacing two values `x, y` by their common midpoint
reduces population variance by `(x-y)² / (2n)`. These are identities
of sampled values. A solver step can introduce numerical diffusion.

Rust supplies the samples, component decomposition, compact sums,
count conversions, choice of units, rescaling and library square root.
For whole-grid statistics it also supplies the row partition and axis,
finite comparisons, zero-product shortcuts, and the fixed-point
construction of `n Σx² - (Σx)²` from the two sums.
[Count division](#counts-in-planar-and-temporal-averages) covers the
integer quotient and final rounding under its stated input bounds.
Profiles retain exact spatial numerators. Field averages keep four
leading components per cell and can lose a smaller tail. The update
bound gives no cumulative error estimate. An unscaled second moment
can overflow or underflow while the RMS remains representable.

## Verify a sampling schedule

Run `merci verify run sampling-proofs --repo-root "$PWD"` with the pinned tools.

A `SampleTimes` grid fixes its origin even when the solver stops between
observations. Its target at zero-based index `i` rounds
`origin + (i + 1) * interval` once. For a finite last target let `h` be
the distance to its successor, or to its predecessor at the largest
finite value. The [resolution test](../src/flow/sampling/grid.rs) accepts
intervals greater than `h` and equal intervals with an aligned origin.
With an unaligned origin, two consecutive midpoints can round to the
same even word. The test is sufficient and can reject usable short grids.

[Clock](Navier/SamplingCapture/Clock.lean) derives the gap from adjacent
binary64 encodings, including carries and subnormals. At earlier times the
rounding error is at most `h/2` and multiples of `h` are exact.
[Resolution](Navier/SamplingCapture/Resolution.lean) proves the spacing
subtraction and index conversion exact. Given a nonnegative origin, a
positive interval, a finite final target and a successful check, every
target is finite, strictly after the origin and strictly after its
predecessors. [Search](Navier/SamplingCapture/Search.lean) proves the
captured binary search terminates without overflow even with `u32::MAX`
samples. It keeps exactly the remaining targets strictly after the clock.
Repeated cuts intersect the future sets. No delivered index returns.

Rust validates the inputs and supplies adjacent words, comparisons,
the remainder test for a whole number of spacings, fused nearest-even
arithmetic and the iterator state. Restart tests compare checkpoint
bytes after fixed and adaptive steps, including worker changes.
Forcing a new landing time can change the solver steps and solution.

## Verify a sampled range

Run `merci verify run trace-proofs --repo-root "$PWD"` with the pinned tools.

[Range](Navier/TraceCapture/Range.lean) proves the captured
[scan](../src/flow/diagnostics/trace/kernel.rs) selects two actual
readings that enclose the whole nonempty window.
[Excess](Navier/TraceCapture/Excess.lean) proves the fixed-point sum of
three binary64 terms and one product fits the accumulator and returns
the sign of the exact excess, even if a rounded difference or product
would overflow or underflow. [Decision](Navier/TraceCapture/Decision.lean)
proves that `steady` succeeds exactly when every pair of readings differs
by at most `absolute + relative * peak`, where `peak` is the largest
magnitude observed in that window.

Rust checks that readings and times are finite, times strictly increase,
both tolerances are finite and nonnegative and the requested suffix of
at least two readings fits. It supplies the suffix, binary64 comparisons,
sign changes and accumulator adapter. Until the window fills, `is_steady`
returns `None`. The result applies only to those readings. Sampling can
miss oscillations, and this test gives no PDE convergence guarantee.
The schedule, period estimator and Python bindings are tested separately.

### Verify physical-time statistics

The same suite checks `Trace::time_integral` and `Trace::time_mean`.
[Fold](Navier/TraceCapture/Fold.lean) proves the extracted loop visits
each adjacent pair once and submits both endpoint contributions.
For readings `(s, u)` and `(t, v)` those four signed products represent
`(t - s)(u + v)`, twice the signed trapezoid area. The callback uses
the same [difference products](Navier/DragCapture/Visits.lean)
as the drag-force reductions.

[Area](Navier/TraceCapture/Area.lean) proves a positive span for
a strictly increasing window with at least two samples. Its real
time mean lies between the smallest and largest readings. For affine
data it is the value at the temporal midpoint, however uneven the
spacing. [TimeReport](Navier/TraceCapture/TimeReport.lean) follows the
products into the exact sums. The integral rounds once after scaling
by one half. For the mean, `mean_inputs` establishes the accumulator
and range hypotheses of the [signed division](#verify-wall-heat-transfer)
for twice the area divided by twice the span. Neither operand has
to fit in binary64.

Rust supplies the validated suffix, the closure that feeds both
products, and the sign and midpoint adapters for division. The signal
between observations is modeled by straight segments. No bound on
unobserved curvature or sampling error follows from these results.

## Verify the pressure modes

Run `merci verify run poisson-proofs --repo-root "$PWD"` with the pinned tools.

[Symbol](Navier/PoissonCapture/Symbol.lean) checks the captured
[frequency, squared sine and normalization kernels](../src/flow/poisson/mode.rs).
Folding a periodic wave into the lower half preserves its sine. The real
symbol of the negative second difference is `4 sin²(θ) / h²`, with
`θ = π k / n` on a periodic axis and half that angle between walls.
It is positive except at zero frequency. [Stencil](Navier/PoissonCapture/Stencil.lean)
derives the second difference for Hartley and cosine basis functions,
including wrapped or reflected neighbours. A telescoping sum proves
that every nonconstant basis function has mean zero.

[Solve](Navier/PoissonCapture/Solve.lean) verifies both evaluation orders
and the extracted two-line division. Only the real channel at the origin
is discarded. The imaginary channel uses its own shift, with a positive
fallback for the padding of an odd last line.
[Grid](Navier/PoissonCapture/Grid.lean) lifts the axis identities to a
tensor grid, proves that the constant is the unique zero mode and
diagonalizes the stencil.

[Inversion](Navier/PoissonCapture/Inversion.lean) derives the inverse of
the unweighted analysis sums. Synthesis multiplies by two for each
walled axis with a nonzero cosine frequency. The constant cosine and
the periodic Hartley modes have weight one. On a three-cell line the
samples `[1, -2, 1]` have coefficient 3 at frequency 2. Synthesis gives
`[3, -6, 3]`. The [executable tests](../src/flow/poisson/tests.rs) check
that line and its products on mixed and fully walled grids.

[Projection](Navier/PoissonCapture/Projection.lean) proves that these
real sums recover the original samples multiplied by the cell count.
The paired division acts on the unweighted coefficients. Synthesizing
the resulting pressure gives zero mean, and its Laplacian equals the
right-hand side minus its spatial mean.

[Binary](Navier/PoissonCapture/Binary.lean) proves the negative reciprocal
scale lies in magnitude between `2^-64` and one for a finite count word
in `[1, 2^64]`. For a finite coefficient, a scale in that range and a
positive normal eigenvalue, the captured solve has relative error at
most `3 / 2^53` if the exact result on those words has magnitude between
`2^-1022` and `2^1023`. This includes tiny inputs that would vanish if
normalized first. It excludes the error in the input words themselves.

Rust supplies the grid, line ordering, counts, angles, sine evaluation,
eigenvalue sums, channel selection and binary64 primitives. Neither
the FFT implementation nor the accumulated error of a complete binary64
projection is verified. Stencil residuals and bitwise thread agreement
are also tested on the executable.

## Verify grid storage

Run `merci verify run layout-proofs --repo-root "$PWD"` with the pinned tools.

[Size](Navier/LayoutCapture/Size.lean) proves that the extracted
[grid check](../crates/navier-core/src/staggered/layout/geometry.rs)
accepts exactly when eight times the product of the padded widths fits
the byte budget. An overflowing addition or product must fail the check.
[Span](Navier/LayoutCapture/Span.lean) proves the index test and the
remaining products used for the block length and strides.
[Offset](Navier/LayoutCapture/Offset.lean) bounds every intermediate in
the row-major fold, for both storage schemes.

[Digits](Navier/LayoutCapture/Digits.lean) proves a bijection from logical
indices to dense cell addresses and another to the data addresses of
each padded face component. A cell and its low face share an index.
The padded image excludes every ghost. [Index](Navier/LayoutCapture/Index.lean)
recovers each original coordinate using the extracted stride, division
and remainder operations. [Stencil](Navier/LayoutCapture/Stencil.lean)
bounds the whole remaining contiguous row after any combination of
one forward and one backward stride per axis. This includes corners
and both ghost layers. The proofs apply to both 2D and 3D layouts.

Rust selects the dimension, supplies `isize::MAX / size_of::<f64>()`,
checks physical parameters and selects the data rows and moving faces.
The theorems cover storage offsets in a full component. They assume the
caller provides a valid index, uses the indicated strides and translates
block offsets correctly for a worker slice. They do not establish the
values of the ghost cells or the success of a memory allocation.

## Verify immersed drag

Run `merci verify run drag-proofs --repo-root "$PWD"` with the pinned tools.

[Visits](Navier/DragCapture/Visits.lean) follows the extracted
[loops](../crates/navier-core/src/staggered/drag/kernel.rs) over a component
or a nonempty row. Each visit loads the held speed and emits two products.
The row result also identifies the layer after the lower ghost.

[Diagnostics](Navier/DragCapture/Diagnostics.lean) identifies the reaction
as `k (u - v)` per unit volume and the fluid power as its negative times
the fluid speed `u`. Adding the body's power leaves `-k (u - v)²` for
target speed `v`. A stationary body cannot supply energy. A moving one can.
[Reduction](Navier/DragCapture/Reduction.lean) proves bit identity for
arbitrary partitions, orders and merges of those products, through the
last scale and rounding. `drag_force` scales by volume, `drag_work` by
time and volume. Each `drag_work_rows` value rounds after time scaling.
For a partition-independent total, merge the exact sums from `drag_power_in`.

The theorem assumes matching layouts, in-bounds held offsets, finite
samples and scales, positive rates and at most three components. Rust
selects the slices, groups rows, checks the layouts and connects the
callbacks to the verified exact-sum operations. The schedules must
include every contribution with its multiplicity.

[Ledger](Navier/DragCapture/Ledger.lean) builds each fluid acceleration
from the captured pair of products. [Report](Navier/DragCapture/Report.lean)
proves that summing overlapping drags first or visiting them separately
gives the same `EnergyLedger.drag_work` word for the same stage samples.
It accounts for the zero-work skips, stage weights 1, 1 and 4, step size,
cell volume and division by six. The finite result is nonpositive for
stationary bodies and nonnegative time and volume. The capacity bounds
are fewer than `2^63` holds per face and fewer than `2^64` work entries.
The worker schedules must cover their respective visits. The proof does
not equate different velocity trajectories. `driven_work` uses the rounded
applied acceleration, which can differ from the sum of individual terms.

[Envelope](Navier/DragCapture/Envelope.lean) applies the extracted peak
scan to those held faces. `Block.envelope` bounds the square root of
peak absolute pull divided by spacing, including the rescan when the
first peak is tiny, nonfinite or too close to overflow. This connection
is in `drag-proofs`. The [step-limit suite](#verify-the-stability-limit)
checks the policy that consumes the bound.

## Verify checkpoint v1

Run `merci verify run checkpoint-proofs --repo-root "$PWD"` from the
repository root with the pinned tools.

[Size](Navier/CheckpointCapture/Size.lean) proves exact cell multiplication
or explicit refusal on overflow. For the two-dimensional reader the
third factor is one. The complete byte count fits in 128 bits even for
maximal 64-bit counts. [Admission](Navier/CheckpointCapture/Admission.lean)
checks the prefix and the six allowed field masks. Its `admission` theorem
proves that the extracted size gate succeeds exactly when both caller
caps hold and the declared file length matches the header, both checksums,
four words per held face and every selected field.

[Table](Navier/CrcCapture/Table.lean) checks every CRC-64/XZ entry against
eight reflected bit steps. [Stream](Navier/CrcCapture/Stream.lean) proves
that the captured loop folds those steps over the input bytes, in order.
`accepts_spec` permits any split into two chunks and checks the final
complemented word. A checksum detects corruption. A writer can recompute
it for arbitrary input.

Rust supplies the parsed words, file length and limits. It checks the
grid, parameters, field values, wall tags, drag order and divergence.
These checks, the correspondence between the writer and the size formula,
and the order of reads and allocations remain outside this proof. The
[reader tests](../src/flow/io/checkpoint/tests.rs) include altered payloads
with freshly computed checksums.

### Compare branches and restarts

[Branching](../src/flow/fork.rs) copies a trusted live state and its
held-face limit. A checkpoint reader instead takes resource limits
from the caller for that load. Each starts on one worker. Neither
repeats setup callbacks or performs another velocity projection.

The [fork tests](../tests/flow/fork.rs) compare whole v1 files before
and after advancing the two branches on the same grid. They also
check independent wall and forcing edits. The
[allocation test](../tests/flow_allocation.rs) refuses each reservation
in turn and steps the original flow after the failures. The
[schedule tests](../tests/flow/sampling.rs) split a run repeatedly at
committed steps and compare bytes with an uninterrupted run. These
are executable checks on a shared build and processor. The schedule
theorems cover target times and index selection. They do not prove
the equality of two solver trajectories.

## Select verification targets

For partial commits, test the selected sources in an isolated checkout.
Build the affected consumers, including top-level entry points, with Lake.
Import counts describe potential invalidation. Time the actual dependent
targets with the same toolchain, job count, cache state and machine load.
Keep cold builds and warm rebuilds separate.

For a correctness boundary, import the protected roots together in a dedicated
Lean audit module and call `Navier.Evidence.checkImports` with the disallowed
module prefixes. This checks the complete elaborated environment, including
external packages. Keep extraction-specific implications in separate modules
that import both the analytic result and the generated code.

[VerificationFrontier.lean](Navier/Analysis/VerificationFrontier.lean)
proves the least-cover property for finite acyclic import graphs. Its
hypotheses require complete graphs and change flags. The earlier Python
planner has been retired. Include executable links, captures, fixture
replays and tests that read files outside the import graph. Changes to
`Stokes3Analytic` require fresh elaboration of the source scans, which
read files and directory listings. Keep clean builds and independent
verification at release boundaries.

## Reproduce a boundary check

Use a clean checkout of the revision being measured. Record the revision,
toolchain versions, local cache state and wall time for each command. Run the
same Lake command twice to separate work needed on the first pass from
up-to-date validation. A first pass with a populated cache is still warm.

```sh
git rev-parse HEAD
(cd proofs && lean --version)
time merci capture check --all --verify-profiles --repo-root "$PWD" --manifest "$PWD/proofs/capture.toml"
cd proofs
time env LEAN_NUM_THREADS=4 lake build Navier.Arithmetic.LimbAudit Navier.Semantics.FreeSurfaceAnalysisAudit Navier.CyclicTail.AnalysisAudit
time env LEAN_NUM_THREADS=4 lake build HomPolyLedger Navier.CyclicTail.Evidence
```

Use the trusted verifier and pinned tool bundle described in `capture.toml`.
The timing example assumes a trusted checkout. For independent verification
of a candidate, keep `--repo-root` on the candidate and pass `--manifest`
from a separately trusted checkout.
Extraction compares generated bytes. The import audits enforce dependency
boundaries. The ledgers check theorem statements, premises and axioms.
Historical source profiles also pin authored bytes. To replay one, use its
original source revision and supplier layout. A successful extraction alone
does not validate those pins.

## Combined mathematical inventory

[Catalogue.lean](Navier/Evidence/Catalogue.lean) combines the audited
[Fourier](Navier/Evidence/Fourier.lean), [peak times and gauges](Navier/Evidence/Peak.lean),
[Hall radius](Navier/Evidence/Hall.lean) and [nonvertical shear](Navier/Evidence/Shear.lean)
collections. Build each alone
for a local snapshot, or build the catalogue to check shared labels and
reductions. The peak, Hall and shear collections stay on the analytic
side of the capture boundary.

The shear collection tracks the price intervals, the original
neighborhoods and the radius limit for the original wide weights.
`Principal.benchmark` uses a signed tangent on one resolved axis.
`Competitive.eight` and `Competitive.challenger` cover the full
rectangle using a finite correction to ordinary energy. The exporter
compares both weight regimes, the four-axis matrix and all 61 pairs.
The construction of the rows remains external. `Budget.endpoints` takes
the trial bounds and the energy tests. `Bounds.work` also takes the weak
balances in the data parameter `e : BranchWork.Tests`. The comparison
requires a velocity path, including the weight tests. The separate
[captured comparisons](Navier/HomPolyCapture/Meaning/ShearNonvertical.lean)
check 38 numerical inequalities. Applying them still requires identifying
the quantities with the computed endpoints. The independent
[panel replay](Navier/HomPolyCapture/Meaning/ShearPanel.lean) checks
384 strict caps and two frozen price comparisons. The exporter checks
all their operands against the decimal ledger and dyadic fixtures.
The panel residual enclosures remain external. The
[ellipse obstruction](Navier/HomPolyCapture/Meaning/ShearEllipse.lean)
adds six comparisons for a short base and tangent cell. Its continuum
energy and projected time-mean tests remain inputs. The
[ensemble replay](Navier/HomPolyCapture/Meaning/ShearEnsemble.lean)
checks six more residuals. The kernel establishes the two-slab
endpoint bound directly. Its implication for quadratic certificates
requires the all-state contract and the stated Fourier probes.
The [exterior comparison](Navier/HomPolyCapture/Meaning/ShearReachable.lean)
checks two passing disks and their rejected neighbors. The finite
storage, coefficient bounds and path tests remain external. See the
[derivation and remaining inputs](Navier/Analysis/Shear.md#unresolved-velocity-launches).

In the Hall collection, `Threshold.exact_radius` requires an obstruction,
a realization and four domain conditions. The concrete `minimum_radius`
supplies those inputs and retains only the restriction on K. The inventory
guards the selected physical definitions and proof interfaces. Build
`Navier.Hall.Audit` to check the separate import constraint.

```sh
cd proofs
lake build Navier.Evidence.Catalogue Navier.Evidence.ObligationsRegression
lake env lean --stdin <<'LEAN'
import Navier.Evidence.Catalogue
run_cmd Lean.Elab.Command.liftTermElabM do
  IO.println (← Navier.Evidence.reviewedCatalogue).graph.compress
LEAN
```

The JSON groups claims and selected definition hashes by collection.
Each claim lists top-level proof inputs and direct references to other
selected claims in `uses`. Each obligation lists distinct consumers and
the total number of binder occurrences. Two endpoints in one theorem
can consume the same schema twice. A label shared by two collections
must agree in role and proposition schema. High use counts tell us where
a common estimate might help. They do not count independent open problems.

A `reductions` entry identifies an original claim, an omitted binder and
a second proved claim. Lean checks the retained classifications, the
residual statement up to definitional equality, and a direct reference
to the original. This establishes the reduced endpoint without requiring
the omitted input from the caller. It does not infer that a particular
argument supplied inside the proof is the only possible one.

The compactness, gauge, complexity and peak time finiteness claims share
strict contraction at 7/10. The log peak is strongly convex on the open rate
interval in `ratePeak_strongConvex` under the numerical terminal cap.
The 1.017 envelope bound and both uniqueness routes use the stronger
`PeakNodes` observations. The abstract sector route requires positivity,
inclusion, a local certificate, height and both exclusions. The fixed
sector route uses 19 rival nodes, two interior heights, two outer
interval tests, local curvature bounds and an open rate interval.
The [measured route](Navier/CyclicTail/Capture/MeasuredPeak.lean) retains
the grid, rivals, heights, interval tests and rate restriction. It derives
both local curvature bounds and the slope from [center actions and one
hyperplane cap](Navier/CyclicTail/PeakCenter.lean) on the deleted fixed
sector. Both measured vectors must lie in that sector. The lattice
[supplies the derivative caps](Navier/CyclicTail/PeakDerivatives.lean).
This route uses the captured strict comparison, so its premise
snapshot belongs to [CyclicTail/Evidence.lean](Navier/CyclicTail/Evidence.lean).
The [analysis audit](Navier/CyclicTail/AnalysisAudit.lean) covers branch
selection, the measurement transfer and the Hall modal theorems without
importing either capture.
The crossing reduction concerns a different metric test and supplies
neither terminal observation.

## Hall cycle certificates

For every live real mode in [HallModal](Navier/Analysis/HallModal.lean)
require **0 < s ≤ 1**, set h = s² and use one positive rate λ for all modes.
[HallTrial](Navier/Analysis/HallTrial.lean) divides one polynomial gain g of
degree at most d, with d ≥ 1 and g(0) = 0, by 2λh.
With α = g − 1 and γ = 7/5 − g, the
[captured comparison](Navier/HomPolyCapture/Meaning/Hall.lean) checks

```text
ceil(15g²) ceil(4γ + hα) < 64 floor(λhα) floor(λhγ).
```

Each row uses four unsigned 256-bit words at one positive dyadic scale.
The left factors are upper bounds and the right factors are lower bounds
for the scaled quantities. Valid enclosures and strict acceptance at every
live mode imply both open gain margins, strict residual positivity and the
storage window. A failed comparison can reflect rounding alone.

The mode range matters. At s = 4, λ = 1 and g(h) = 3h/40, unit-scale
rounding gives 22 × 4 < 64 × 3 × 3. Yet the residual on (0,1,0,0) is
1/5 − (15/4)(3/80)² × 49 < 0.

[HallRule](Navier/Analysis/HallRule.lean) uses a different argument for
exclusion. Given the degree bound on the magnetic coupling, a signed rule
at degree ⌊R/2⌋ + 1 gives the weighted necessary rate bound.
[HallObstruction](Navier/Analysis/HallObstruction.lean) includes the
eight-site trace contradiction to inferring radius two from a perfect
degree-two scalar fit. These results start at normalized modal symbols.
The physical construction below handles the two-degree witness separately.

Use a finite sample of distinct nonzero nodes and closed bands sharing
a common point. With at least d+1 nodes the [one-knot exchange](Navier/Analysis/HallFrontier.lean)
proves finite dual attainment at degree at most d. With at most d nodes,
`arbitrary_origin` realizes every missing value, so extrapolation has no
finite maximum. The [zero-at-origin gain criterion](Navier/Analysis/HallFrontierGain.lean)
covers both cases when the common point is positive.
For the open Hall band and d ≥ 1, a divided
trial at some common positive rate exists exactly when every d+1-node
Lagrange rule has variation above six. This does not prescribe the rate.

To certify a [weighted optimum](Navier/Analysis/HallFrontierWeighted.lean),
use positive costs aᵢ and the quotient t of a d+1-node rule with W > 6.
Check aᵢ ≤ 2t everywhere. Interpolate t − aᵢ at positive knots and −t
at negative knots. Membership in [−t,t − aᵢ] at every node is equivalent
to positive surplus and a quotient at most t for every reproducing rule.
Strict slack away from the knots forces uniqueness of the weights.
The obstruction uses d = ⌊R/2⌋ + 1. The divided construction at radius
2d uses its own degree d.

### The 1,200-site rate cap

[HallRadius442](Navier/Analysis/HallRadius442.lean) separates the
degree budgets at radius 442. The degree-221 interpolant A and the
degree-222 Chebyshev series B both vanish at zero. Set g = 0.51A + 0.49B,
q = 1.0026A and b = 0.9995A. With λ = 720000, the even polynomials are
u = g/(2λh) and z = u − (q+b)/(8λ). The odd symbols multiply s by the
polynomials q/(4λh) and −b/(4λh). All three divisions are exact.

[HallRadiusModal](Navier/Analysis/HallRadiusModal.lean) splits the residual
into two symmetric blocks. For each block, round the diagonals down to
unsigned words a and b and the absolute cross term up to r on one dyadic
grid. The [captured test](Navier/HomPolyCapture/Meaning/HallRadius.lean)
compares r² < ab with zero shifts. Strict acceptance forces positive
diagonals and determinant. To obtain `Realized`, `certified442` also needs
the interpolation data, the coefficient sum, enclosures for the same
polynomials at every sample and absolute entry bounds of 1/20.
The Rust fixtures test the rounded comparison only.

Conversely, `no_weak_441` excludes the weak modal inequalities for every
positive rate up to 720000 if the degree-221 support has 222 distinct
positive squared nodes, minimum at most 1/30000 and variation at most
6.001. This exclusion needs just the magnetic polynomial degree bound
and allows the other three entries to vary arbitrarily by mode.
This modal implication takes the support and numerical enclosures as inputs.

### Physical Hall storage

[HallStencil](Navier/Analysis/HallStencil.lean) uses circular site distance
on the original cycle. Let C be the centered first difference and H = −C².
Even entries are polynomials in H. Odd entries use C times a polynomial
in H, with transposition reversing the sign. The degrees above give a
symmetric storage matrix on four fields with radius at most 442.

The [live subspace](Navier/Analysis/HallStencilLive.lean) has zero sums on
both parities of each field. The residual uses the actual ambient output.
[HallStencilLift](Navier/Analysis/HallStencilLift.lean) sums over both real
quadratures via Parseval, with the velocity phase chosen so the speed
is nonnegative. Live inputs have no zero-speed component.
[HallStencil442](Navier/Analysis/HallStencil442.lean) folds every positive
speed on 1,200 sites to sin(πj/600) for 1 ≤ j ≤ 300. On those samples
`strict442` turns `Realized` into strict physical residual and storage
inequalities for all nonzero live inputs, together with live preservation.

For any physical strict law A at rate λ > 0,
[HallRate](Navier/Analysis/HallRate.lean) gives a law at every μ ≥ λ
with the same radius bound. With t = λ/μ take tA + (1−t)(6/5)I.
Skew symmetry leaves the rate term unchanged and the penalty scales by t².
This transfer uses no periodicity of the coefficients of A.

### Exact radius for a range of budgets

The physical [trace tests](Navier/Analysis/HallNecessityTrace.lean)
require only symmetry on live fields and a nonnegative residual there.
An arbitrary weak matrix may couple frequencies or send live inputs out
of the live space. Test the four fields separately in two quadratures,
then reflect the angle. The [extracted polynomial](Navier/Analysis/HallNecessitySymbol.lean)
retains even offsets and has degree at most ⌊R/2⌋ by support.
On the 1,200-site cycle take θ = 2πj/1200 for integer j with sin θ ≠ 0.
For the polynomial value u at h = sin²(θ), the traces give

```text
1 + (15/8)u² ≤ 2λhu ≤ 7/5.
```

At R ≤ 441 the gain 2λhu has degree at most 221. On any 222 distinct
indices j in 1 through 300 take the extrapolation weights w at zero.
[HallNecessity441](Navier/Analysis/HallNecessity441.lean) proves

```text
75 ∑ max(wᵢ,0)/hᵢ² ≤ 32 λ² (W − 6).
```

[HallThreshold](Navier/Analysis/HallThreshold.lean) pairs the strict reverse
test at an upper cap (clamping negative surplus to zero) with strict
construction at a lower rate. For each intermediate budget the weak
problem at some positive rate up to budget and the strict problem at
budget are both feasible exactly for R ≥ 442. The witness even has full
ambient symmetry.

[certified_interval](Navier/HomPolyCapture/Meaning/HallThreshold.lean)
remains available for receipts built from the original interpolant.
Its premises include the support, the coefficient sum and the enclosures.

### Closed Hall replay

[minimum_radius](Navier/Hall/Exact.lean) proves the physical result at
K × 600² for 2 ≤ K ≤ 18. The range of K is its only hypothesis. It
does not assume external numerical evidence or an extraction result.
It concerns 1,200 sites and gives no conclusion above the upper cap.

* [Sample](Navier/Hall/Sample.lean) starts from bounds on π and the sine
  and cosine remainders. Sixteen doublings give the first angle. Addition
  checks cover the grid through sample 299. Sample 300 is exact.
* [Gain](Navier/Hall/Gain.lean) uses 1 − Tₖ(1 − 2h) = 2 sin²(kθ) at
  h = sin² θ. Each term vanishes at zero. This lets us supply two fixed
  [dyadic polynomials](Navier/Hall/Witness.lean) directly. Reproducing
  the interpolation used to discover them is unnecessary.
* [Replay](Navier/Hall/Replay.lean) folds the harmonics onto that grid,
  encloses both polynomial values and checks every residual block. The
  final operands have 30 fractional bits. The kernel checks ten groups
  of 30 rows to bound the size of each reduction.
* [Lower](Navier/Hall/Lower.lean) uses all 222 weights for the variation
  bound W ≤ 6.0001383. The positive terms at nodes 1 and 3 alone give
  an inverse moment of at least 2,480,236,000. These suffice for the
  strict reverse comparison at 6,480,000.

The [Hall audit](Navier/Hall/Audit.lean) checks the import boundary and
regressions for the first live mode, negative lower differences and zero
speed. Run the independent proof from the repository root.

```sh
(cd proofs && lake build Navier.Hall.Audit)
```

[HallProduct](Navier/HomPolyCapture/Meaning/HallProduct.lean) proves
that the existing extracted strict comparator at zero shifts accepts
exactly when the square is smaller than the product, for arbitrary
four-limb operands. [HallReplay](Navier/HomPolyCapture/Meaning/HallReplay.lean)
proves the same physical threshold through that comparator. Both
derivations share the grid, gains, enclosures and lower obstruction.

Run the differential test after building the rows.
The [exporter](../crates/navier-arith/tests/fixtures/hall_rows.lean)
streams all 300 rows to the compiled Rust checker for 600 comparisons.
This tests the current executable separately from the captured semantics.
It cannot certify extraction freshness.

```sh
(cd proofs && lake build Navier.HomPolyCapture.Meaning.HallReplay)
(cd proofs && lake env cargo test -p navier-arith --test hall_modal -- --include-ignored)
```

## Fourier claim inventory

Build the audited claims and print the live report from the repository root.
The checked snapshot is in [Evidence/Fourier.lean](Navier/Evidence/Fourier.lean).
The last section groups consumers by obligation.

```sh
cd proofs
lake build Navier.Evidence.Fourier Navier.Evidence.ObligationsRegression \
  Navier.Arithmetic.FourierInverseAudit Navier.CyclicTail.AnalysisAudit
lake env lean --stdin <<'LEAN'
import Navier.Evidence.Fourier
run_cmd Lean.Elab.Command.liftTermElabM do
  Lean.logInfo (← Navier.Evidence.Fourier.report)
LEAN
```

| Endpoint | What the caller still supplies |
| --- | --- |
| `physicalInverse_of_scan` | A size- and header-checked archive. Its own weighted row and column maxima must pass the strict residual and inclusive inverse comparisons. The result concerns the finite normalized Jacobian only. |
| `OrbitBlock.shear_metric_finite` | A common metric in the radius-four class and the rational full-image moment certificate for a witness field. |
| `shear_metric_strict` | A separate candidate with cutoff at least five, self-adjointness, identity exterior, checker symmetry, scale, Schur margin and crossing bounds. |
| `shear_metric_strict_of_core` | The same candidate, scale and Schur test. Checker reflection supplies the crossing bound at the common cutoff. |
| `cyclic_tail_reduced` | 57 outer, 6 late, 1 terminal and 71 fine operator bounds, plus an independent forward polynomial witness. |
| `peak_optimizers_compact` | Only strict terminal contraction. The stronger cap 0.993 also suffices for the separate strict convexity result. |
| `PeakNodes.stability_window` | Coarse observations, the forward witness and a positive tolerance. The gain tolerance obtained is existential. |

The reduced grid uses the analytic first node, the late bound at 22/40
and the fine observations at multiples of four in the interior. This
removes 19 obligations from the original 76 + 6 + 1 + 71. The coarse and
refined routes are alternatives. Do not add their requirements together.

For each promoted theorem, list **every top-level proof binder** in order,
including implicit proofs. Classify it as a domain restriction, bound,
witness or replay. These roles are reviewed judgments. Lean checks the
binders and compares each reused label's proposition over its used parameters.
A shared label counts occurrences. Two endpoints of a cell can have the
same schema and still require separate numerical bounds.

`uses` lists direct proof references within the selection. Read the composed
theorem's premises to see what remains after applying a supplier. Parameters
can themselves contain proofs. Direct structure arguments show constructor
fields and a fingerprint. The nested count follows the conjunction and let
rules in [Audit.lean](Navier/Evidence/Audit.lean). Inspect the theorem for
other conditions inside its conclusion. Definition fingerprints cover only
selected bodies. Neither a fingerprint nor a successful external experiment
discharges a premise.

For a fresh build, start from the committed sources with an empty Navier
build directory and the pinned sibling Minerva checkout from
`proofs/lake-manifest.json`. Record any reused external package caches.
The two import audits reject extraction dependencies in the analytic
closures. The inventory itself also imports bridges. Verify captured Rust
separately with the trusted toolchain above.

### Finite inverse fixture

From the repository root, replay the archived cutoff-two candidate and
a negative control in Lean. This tree has no Rust steady-inverse checker
or corresponding Aeneas capture. The pure Lean integer scan reads the
archived matrix. The mathematical interpretation has its own audit.

```sh
cd proofs
lake build Navier.Arithmetic.FourierInverseAudit
lake env lean --run SteadyInverseCheck.lean ../crates/navier-arith/tests/fixtures/steady_inverse_i32.bin
```

The executable uses [sparse replay](Navier/Arithmetic/FourierStencilReplay.lean).
The [stencil](Navier/Arithmetic/FourierStencil.lean) emits the diagonal, then
up to three entries for each of six signed shifts. It skips the origin,
out-of-cube waves and zero coefficients. The audit checks the corner and
origin cases, a full 19-entry column and 4,164 nonzeros across the matrix.
[Coefficient bounds](Navier/Arithmetic/FourierStencilBounds.lean) hold for
every column. `FourierStencil.check_eq` proves agreement with the original
archive check for every decoded input, including rejection.

The 553,552-byte file starts with the little-endian cutoff, dimension and
fixed-point denominator. The payload is a row-major 372 by 372 signed
32-bit matrix. The regression checks all four exact maxima, then replaces
the first numerator with the minimum signed word and requires the residual
gate to fail. Neither run adds an axiom or proves acceptance of these bytes
in the kernel.
