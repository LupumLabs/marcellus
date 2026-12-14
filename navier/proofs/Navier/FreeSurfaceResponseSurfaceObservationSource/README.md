# Exact finite-catalogue surface observations

This lane targets the complete native-used
`catalogue_observation::kernel::evaluate` call. A successful call consumes the
six original `RowWords` captures, the original binary64 local-time word, and a
fixed three-mode mask. Each selected mode retains both normalized real phases.
The acquisition is normalized area over the entire horizontal torus.

The independent analytic consumer is
[`CatalogueObservation`](../FreeSurfaceResponse/CatalogueObservation.lean).
It proves the actual catalogue Parseval identity with squared wave numbers
`k0² * (1,4,5)`, the full/retained/omitted energy partition, and the scalar
vertical-normal estimates

```text
1 / sqrt(1 + E) <= mean(n_z(full)) <= 1
1 / sqrt(1 + ER) <= mean(n_z(retained)) <= 1
|mean(n_z(full)) - mean(n_z(retained))| <= min(1, sqrt(S)).
```

The lower bound follows by integrating a proved algebraic supporting line.
The difference estimate combines a pointwise Euclidean slope Lipschitz bound,
positivity of the normalized integral, and its mean-square inequality. These
arguments use the full normalized torus and the actual sqrt(2) cosine/sine
phases. [`OriginalWords.lean`](OriginalWords.lean) identifies the same mean in
the existing physical slope readout in metre coordinates.

Time means the exact dyadic denoted by the original bits, including subnormal
times and either signed zero. BE and Radau use their original source/stage
height words and their exact temporal polynomials. In particular, the binary64
word commonly written `1.0/3.0` is not the rational collocation node `1/3`.
Physical elapsed time is the original duration multiplied by this exact local
time; absolute rounded clocks supply no replacement duration.

The native kernel uses separate coefficient and local-time charts, reconstructs
all six signed height coefficients, accumulates the three nonnegative energies,
and runs the Q64 searches itself. The exact endpoint one is the u128 integer
`2^64`, promoted to a fixed integer register before squaring. The analytic
rounding consumer uses the actual denominator-cleared comparisons

```text
q² * (D + N) <= 2^128 * D
min(Snum, D) * 2^128 <= radius² * D.
```

The second predicate includes the cap at one. It does not assert the uncapped
omitted-energy predicate when `S > 1`.

The source bridge is split into small checked contacts:

| Contact | Meaning |
| --- | --- |
| `Evaluation.successful` | The actual complete return exposes admission, time, reconstruction, energy and all three root calls. |
| `Admission.successful`, `TimeChart.successful` | The original coefficient chart and independent exact dyadic time chart come from actual successful decodes. |
| `Weights.successful`, `Reconstruction.successful` | Each of the six signed heights is the existing `heightValue` polynomial of its original captured row. |
| `Energies.successful`, `Returned.energies_successful` | The actual three-mode loop supplies the exact nonnegative full, retained and omitted energies and their partition. |
| `RootArithmetic`, `RootSearch`, `Roots` | The promoted integer predicates and actual 65-step searches supply outward Q64 bounds, including exact zero branches. |
| `Producer.catalogue_bounds_successful` | The actual complete source return feeds the same whole-torus analytic observation. |

The coefficient chart has scale `Sc`; the time chart is `T/U` with up to
1074 fractional bits. Heights have denominator `D_H = 2 Sc U²`; energies have
denominator `D_E = (Sc D_H)²`. Signed temporal combination precedes every
magnitude square. Capacity refusal supplies no observation.

The retained actual capture is Charon epoch
`navier-catalogue-observation-charon-20261109-05` followed by Aeneas epoch
`navier-catalogue-observation-aeneas-20261109-03`. The emitted
[`Funs.lean`](Funs.lean) is unchanged: SHA-256
`70fbaac34e8d923a65bc8caf8816c3adf0f23a8c5e9aade5412a6ed9ee36bae9`.
[`adapt.mjs`](adapt.mjs) checks seven reversible aliases against the canonical
row, method, integer and register providers. It changes no function equation.
The external template's one trailing newline is reversibly normalized;
[`FunsExternal.lean`](FunsExternal.lean) supplies concrete ordering equality,
`Option::ok_or` and `Result::map_err` value models. The accepted extraction
artifact and pinned compiler are trust inputs; no hermetic tool rebuild is
claimed.

The recursive [`Audit.lean`](Audit.lean) checks owned types and values and the
complete reached dependency closure, including the producer, analytic consumer,
Q64 endpoint, flat/all-retained controls and exact dyadic-time contact. Its
allowed axiom set is only `propext`, `Classical.choice`, and `Quot.sound`.

The final strict dependency-order checks `check32` through `check61` passed:
29 semantic modules and the audit compilation. The actual audit reports 1,295
owned declarations and 44,870 reached declarations, with exactly the three
allowed axioms above. It checks unsafe and partial flags, available bodies,
every owned declaration's axiom closure, and nine producer-to-consumer source
contacts. The complete producer is `check60`; the audit is `check61` in
`navier-catalogue-observation-qualification-20261109-01`.

The retained [`source-receipt.json`](source-receipt.json) records successful
source qualification: 30 actual proof checks, 29,548 provider files and 702
compiler-input files. Each source/object/log is bound to its actual command,
the accepted immutable provider union and the pinned execution policy. The
full receipt is retained in
`navier-catalogue-observation-eof-refresh-20261109-01/observation-source-receipt-v1.json`,
with SHA-256
`812deeef0dc81b75c6aa4b16e5e9dc373720c4893cd60c9c21e8df75c4e9c056`.
Removing one extra blank line from the verification helper required new recipe
receipts for this lane and RefreshV2. The captures, strict proof objects and all
non-recipe evidence fields are unchanged; the preceding receipts remain historical.
Diagnostic and superseded checker attempts `check01` through `check31` remain
historical evidence and are excluded from the final provider set.

From the repository root, materialize the three exact retained raw images and
verify the checked packet with:

```sh
node proofs/Navier/FreeSurfaceResponseSurfaceObservationSource/materialize-raw.mjs
node proofs/Navier/FreeSurfaceResponseSurfaceObservationSource/verify.mjs
```

These commands check retained evidence; they do not replay extraction or proof
compilation. The materializer supplies raw files only and makes no source
qualification claim. The standalone observation verifier and all 27 retained
evidence and materializer controls passed. The actual materializer reused all
three exact raw images.

The Rust authentication, surface-depth check, borrowing, budget, cancellation
and publication lifecycle remain separate boundaries. This lane supplies a
finite-catalogue geometric mean. It supplies no arbitrary horizontal tail,
continuum/PDE error, radiance or camera model, or point-normal observation.

The prior endpoint normal-balance lane remains immutable. Its current source
contact is refreshed separately in `FreeSurfaceResponseSurfaceNormalSource/RefreshV2`
using a fresh capture and a byte-identity gate on all three old raw outputs;
historical pins and old proof files are not relabeled.

```sh
node proofs/Navier/FreeSurfaceResponseSurfaceNormalSource/RefreshV2/verify.mjs
```
