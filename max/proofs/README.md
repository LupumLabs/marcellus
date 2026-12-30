# Electrical verification

The [research synthesis](../docs/research-synthesis.md) tracks the design
decisions behind these proofs, the evidence for them, and the open checks
that could change them.

See [exact replay fixtures](REPLAYS.md) for the discrete models, witness
orders, reference values and corresponding Rust tests. Private replay
modules compile for library tests and for Charon. The extraction registry
and native adapters pass `--cfg 'feature="proof-capture"'` directly to the
compiler. Cargo exposes no feature by that name. Run
`cargo test --locked --lib replay::` from the checkout root to exercise all
of these fixtures.

See [arithmetic certificates](ARITHMETIC.md) for the determinant and
finite-group results and [checking a Lean change](DEVELOPMENT.md) for
dependency-aware builds. With Python 3.11 or later, run
`python3 -B check-docs.py` from this directory to check local file links,
literal Lean paths, static Lake targets and declarative capture names in
the main guides. Check heading fragments, shell loops and adapted extractor
profiles separately.

Run `lake build Max JordanPick` from this directory with Lean 4.31.0 to check all proofs, including steady heat and the extracted Rust kernels. Lake can elaborate independent modules at the same time, and each certificate module of the section "Diamond order sign certificates on [-3/4, 3/4]" takes up to about 3 GB of resident memory, and each kernel-check module of the section "Square fan tables from the Whitney fields" up to about 7 GB. Run the serial builds of those two sections first; the full build reuses their artifacts. The two standalone rational models also build with Lean's standard library.

```sh
lean -DwarningAsError=true Max/Heat/CurrentCertificate.lean
lean -DwarningAsError=true Max/BackwardEuler/ReducedDrag.lean
```

## Rust capture tools

Lake builds the checked-in Lean files. To check them against Rust, use a
trusted `merci` checkout next to `max`. The native extractor depends on
`../merci` relative to the Max root. With Rust 1.98.0 and an absolute
`CARGO_TARGET_DIR` set, run these commands from the Max root.

```sh
rustup run 1.98.0 cargo build --release --locked --manifest-path ../merci/Cargo.toml --bin merci
rustup run 1.98.0 cargo build --release --locked --manifest-path proofs/native/Cargo.toml
export PATH="$CARGO_TARGET_DIR/release:$PATH"
merci capture list
max-proof-extract list
```

`merci capture` handles the declarative profiles in
[`capture.toml`](capture.toml). `max-proof-extract` also supports the adapted
profiles in [`native/src`](native/src), including `box-transfer`,
`whitney-verdict` and `ledger-step`. The lists work without the extraction
toolchain.

For capture checks, use the `aarch64-apple-darwin` bundle pinned in
`capture.toml`. Set `MERCI_AENEAS_ROOT` to the directory containing
`bin/aeneas` and the Charon binaries (`charon` and `charon-driver` in
`charon/bin` or `bin`). Install the pinned nightly with `rustc-dev` and
`rust-src` for the compiler driver and standard library checks. From the
Max root, replace the example path with the bundle location and run

```sh
rustup toolchain install nightly-2026-06-01 --component rustc-dev --component rust-src
export MERCI_AENEAS_ROOT=/path/to/pinned/aeneas
merci capture verify-pins
merci capture check compact
max-proof-extract check box-transfer
```

Pin verification checks the translator binaries, their pinned libraries,
the compiler, its driver and the sysroot libraries. Each `check` repeats
pin verification and runs only the named profiles. To replay all profiles,
run `max-proof-extract check --all`. For declarative profiles alone, run
`merci capture check --all`. Checks compare generated Lean with the tracked
files byte for byte, except for `max-arith-direct`, which only checks that
extraction succeeds. From `proofs/`, add `--repo-root ..` to capture
commands. Run Lake commands from `proofs/`.

Lake targets follow file paths. For example, `Max/Heat/CurrentCertificate.lean`
builds as `Max.Heat.CurrentCertificate`. Its declarations still use the
namespace `Max.CurrentCertificate`.

## Experiment sampling

Run `merci verify run experiment --repo-root "$PWD" --skip-cache-get`.
The suite also checks `compact` for the clock and `field-energy`,
`field-boundary` and `field-frame` for the cavity proof.

[`Clock.lean`](Max/Experiment/Clock.lean) checks the captured selector in
both profiles. For positive finite durations `dt ≤ period` and absolute
step `n ≤ 2^53`, observation `k` belongs to the unique window

```text
(2n - 1) dt < 2k period ≤ (2n + 1) dt.
```

The proof uses minimum subnormal units, including for the subnormal to
normal transition. It checks the wide intermediates and narrowing, then
proves that every target through the last midpoint occurs exactly once.
Rust validates the durations, step limit and finite display times. The
printed timestamps do not determine which states are selected.

[`Cavity.lean`](Max/Experiment/Cavity.lean) interprets the captured
frequency fit over the reals. It gives the exact effect of departures
from the second-difference recurrence on the fitted coefficient. For a
single lossless mode, the projected electric updates and two oriented
magnetic components give that recurrence. A nonzero central sample then
suffices for the fit to recover the sum of squared modal multipliers.
The proof assumes the projection. Evaluating the mode shape, recovering
Hz by the inverse sine and binary64 rounding are outside it.

[`Series.lean`](Max/Experiment/Series.lean) gives the captured RLC step
and meters their rational interpretation. For positive time step,
inductance and capacitance and nonnegative resistance, the step satisfies
the midpoint loop and charge equations. The gain in stored energy plus
nonnegative heat equals signed source work. With the source off, stored
energy cannot increase. Exact cancellation of the applied voltage,
capacitor voltage and inductive history reverses the current without
work or heat. The binary64 implementation checks the scaled terms and
cancellation before committing a step. These checks, rounding, the
sinusoidal drive and the fit are outside the theorems.

[`Coupled.lean`](Max/Experiment/Coupled.lean) interprets the captured
two-winding factorization, rate solve, current update, induced voltages
and meters over the rationals. Positive self inductances and determinant
give positive pivots and nonnegative magnetic energy. For positive
resistances and time step the midpoint currents obey both loop laws.
Both expressions for midpoint current agree under the loaded loop law.
Energy gain plus heat equals electrical work less mechanical output.
The statements assume the input inequalities. They exclude the binary64
rounding and the run-time checks on propagated measurement uncertainty.

[`Windings.lean`](Max/Experiment/Windings.lean) gives a four-cell
realization of these loops. Each winding has two oriented links, each
with half the resistance and half of every applied voltage. With the
potentials set to zero the closed-winding publication check accepts
the captured update. Its receipt agrees with both currents, the work
and magnetic energy meters and half of each winding's Joule heat on
each of its two links and cells. This is an exact rational realization.
For equal windings the sum and difference of the captured currents obey
scalar midpoint laws with inductances `L + M` and `L - M`. The Rust
experiment uses the two loop coordinates directly.

## Damped governor

Run `merci verify run governor --repo-root "$PWD" --skip-cache-get`.
The [freestanding root](../src/governor_no_std.rs) selects the actual
`Default` and `Governor` implementations in [governor.rs](../src/governor.rs)
for debug and release capture. The suite also checks the coupled solver.

[Governor.lean](Max/Governor.lean) proves that every step succeeds.
The three divisions truncate toward zero and the conversions back to
signed 16-bit counts are exact. An interval containing zero, both modes
and the input also contains the new modes and action. With no input the
largest mode magnitude contracts by a factor of at most 3/4 per step.
After 37 zero samples even the largest admissible state reaches rest.

The reference pair uses equal self inductances 5, mutual inductance 2,
unit resistances and step 2. The input drives the primary and the
secondary is shorted. The sum and difference modes have energy
`(7 * slow² + 3 * fast²) / 4`. The captured circuit supplies the
unrounded step. The proof accounts for two nonnegative losses, Joule
heat and storage removed by truncating the modes. Source work uses
the primary midpoint current. The rounded output is an observation
and does not enter that work term. No stability property is assumed
for other implementations or for an external feedback loop.

## Bounded governor

The same suite checks the `bounded-governor` capture of the constructor,
step and bias observation. [BoundedGovernor.lean](Max/BoundedGovernor.lean)
proves the admission rule and each signed operation, including the
negative input extreme, the clamp and the narrowing conversion. Every
finite input history from a valid state runs successfully.

The stored bias and the action stay within the chosen limit. Further
demand at the matching rail leaves the state unchanged. Each in-band
sample silences the action and halves the bias toward zero. Fifteen such
samples suffice for rest. Demand beyond either edge, sustained for
`limit + 1` samples, gives an action of that sign even from the opposite
rail. After `2 * limit` samples both action and bias reach the new rail.
These bounds count calls to `step` and require no model of the caller.

## Maxwell field solver

From the Max root, run `merci verify run field --repo-root "$PWD" --skip-cache-get`
with the pinned capture tools and Lake dependencies installed.
The suite also checks the shared `compact` and `wide` captures. The
winding proof uses the latter to pack its initial denominator.

[`Frame.lean`](Max/Field/Frame.lean) checks the version 1 component, boundary
and time step tags, material count and exact byte length, including lengths
above the file size limit. [`Word.lean`](Max/Field/Word.lean) proves that the
captured little-endian codec preserves all 64 bits and advances the same
cumulative CRC on both sides. Its stream model composes three sections
with their seals, given the header, material and field word counts.
[`Canonical.lean`](Max/Field/Canonical.lean) proves the converse. Every
stream accepted by the framing model re-encodes to exactly its original
bytes. Short or trailing streams are refused. This assumes successful I/O
of whole words. It says nothing about CRC collisions or physical validity.
Rust tests cover byte cuts, floating point conversions, damage and restart.

[`Boundary.lean`](Max/Field/Boundary.lean) checks which planes the grid stores,
the neighbors on each side, and the identification of periodic endpoints.
It proves summation by parts along an axis and cancellation of tangential
differences when the axis is closed. The field is taken to be zero on
omitted conducting walls. For a periodic line the proof maps its last
upper neighbor to plane zero. The extra index in the finite sum has zero
weight. The solver stores a copy of plane zero in that ghost slot.

[`Flux.lean`](Max/Field/Flux.lean) checks the predicates used to select
the flux quantum and reject a forbidden total flux at restart. Omitted
components have zero curl and each closed cross section has zero net
change. With the captured axis order, the two differences commute even
at a periodic seam. The outward flux of every cell is unchanged.

[`Yee.lean`](Max/Field/Yee.lean) connects this cancellation to the padded
blocks. The `field-yee` capture supplies the entry calculation, forward row
ranges and periodic edge copy offsets. Each lane reads its two incident
edges, including across a one-cell seam. A zero stride represents one
periodic cell. An absent block reads as zero. With the captured upper
neighbor and axis order, `count_conserved` gives the same outward count
per cell in `max_net_flux` before and after the sweep.

This assumes complete padded slabs, valid row geometry, slice and copy
semantics, one signed impulse per edge and exact arithmetic on whole
quanta. Omitted faces must stay fixed with both tangential differences
zero. The proof covers individual reads and updates. Rust tests check
row enumeration, periodic fills, initialization and induction against
coordinate labels on every box with one to three cells per axis and all
three kinds of ends. The restart test steps all 216 combinations with
one or two cells per axis.

[`Quantum.lean`](Max/Field/Quantum.lean) checks the captured shift and
subtraction in the binary64 round-to-nearest, ties-to-even model. For a
flux quantum `q`, the shift is `3 * 2^51 * q`. Products of magnitude at most
`15 * 2^47 * q` round within half a quantum. Opposite products give opposite
counts, including at ties. The proof assumes the supplied shift and a
power-of-two quantum of at most `2^2044` minimum subnormal units. It starts
after the electric field, spacing and time step have been multiplied.
The Rust test checks ties at all 971 spacings admitted by the square bounds.

[`Restart.lean`](Max/Field/Restart.lean) checks the two edge differences,
their circulation and the face addition in the same model. The starting
flux must be a whole number of quanta with magnitude below `2^49` quanta.
It must be canonical, so zero is positive and negative zero is excluded.
With these premises all four bounded impulses fit and reversing the
products restores the original bits. Absent differences contribute zero.

For a saved face the inverse argument starts with a whole, canonical
flux of magnitude below `2^53` quanta. It uses the observed range at
the reverse check to prove exactness of that sum. At step zero it also
undoes the two half sweeps. Sufficient bounds are a checked magnitude
below `2^51` quanta and a half-sweep change of at most `2^52` quanta.
These hypotheses and the opposite products are inputs to the proof.
Rust tests check the actual admission limits and re-encoded bytes.

[`Energy.lean`](Max/Field/Energy.lean) interprets the captured update, energy,
loss fractions, signed work and ledger operations over the reals. The loaded
update finds the sum of the old and new fields directly, including where
they nearly cancel. [`Stencil.lean`](Max/Field/Stencil.lean) proves discrete
Poynting balance on oriented lines with matching face weights. The same
lines supply both curls. The two Faraday sweeps straddle the electric
update, and the magnetic energy pairs consecutive half steps.

[`Backward.lean`](Max/Field/Backward.lean) runs the captured row ranges
and periodic face copy offsets on the same padded lines. A backward read
sees the last face across a periodic seam and zero outside an opening.
Swapping the edge and face axes reverses the sign in the captured curl.
A collapsed periodic direction contributes zero in both sweeps.

For valid layouts, `transpose` constructs both weighted sums from these
reads. `poynting` uses the resulting differences to close the energy
ledger. This assumes complete slabs, the correspondence of stored slots
to active edges and faces, zero padding, the same geometry and weights
in both directions, and exact real updates. The tests compare individual
neighbors, the electric update and both unscaled dot products. The proof
does not model allocation, loop coverage or binary64 reductions.

[`Port.lean`](Max/Field/Port.lean) folds the captured winding response over
distinct edges covering the nonzero weights. The same signed density per
ampere, including the opening share, enters both the drive and the pickup.
With matching cell areas and lengths the pickup equals the winding line integral.
The shift from the undriven endpoint also recovers the transferred energy.
The loaded and uniform updates give the same response in a uniform
insulator. With positive volume, step and resistance the implicit solve
has a positive denominator and its unique current satisfies Ohm's law
for the mean of the old and new fields. Reversing the winding negates
the current and preserves the field and heat. A disconnected winding
leaves the ordinary field update unchanged.

The resistor receives the negative of the field work. The captured ledger
adds this nonnegative heat once and reports zero external work. The joint
Poynting theorem uses the layout and sweep hypotheses above. These results
use real arithmetic and assume a valid prepared winding and a preview
at zero winding current. Rust tests check closure, binary64 cancellation
and refusal limits.

[`Inductor.lean`](Max/Field/Inductor.lean) uses the same sparse fold
with the captured series solve, storage and combined report. With a
positive additional inductance, the midpoint constraint and the series
voltage law determine one pair of midpoint and endpoint currents. Signed
field work supplies the change in `L I² / 2` and the resistor heat.
Adding this storage at both endpoints and the heat once preserves the
field residual and gives zero external work. The same staggered sweep
hypotheses then give Poynting balance. Reversing both winding and initial
current preserves the fields and energy. A disconnected coil loses energy
from any nonzero current, even on steps that reverse it. Over any finite
sequence of solves with fixed inductance, each endpoint current must
feed the next solve. Net work delivered to the field plus cumulative
resistor heat and final storage then equals initial storage.

[`PortResolution.lean`](Max/Field/PortResolution.lean) bounds the pickup
error by the sum of absolute projected edge residuals. From rest, a
measured zero pickup with zero bound implies zero induced current for
either load. The two-edge counterexample has
different load quotients within half an ulp of the same binary64 word.
Using that word gives zero pickup even though the series current lies
strictly between 1/49 and 1/48 A.

Grouping signed errors before division by a common area and load
can only lower the bound. At zero injection the area cancels.
The load groups can then have different decay rates.
If the signed fractions across all these groups sum to zero and the
measured pickup vanishes, both loads stay at rest. With nonzero
current the signed sum keeps both divisors. In the discharge example,
the same measured voltage can leave either zero or a small live current
depending on the second stored coefficient.

For a resistor alone, the pickup and voltage checks together bound
the current error by `2^-25` of the proposed magnitude, including zero.
A one-edge family approaches this bound arbitrarily closely.

For a series load, the grouped errors and two voltage residuals bound
the discrepancies in integrated voltage, injected current and final
current against the unique solution. One residual uses the injected
current, the other uses the mean of stored currents. The endpoint
estimate also uses their difference. Even with exact pickup, the
larger residual magnitude can be 1 while the scaled endpoint error
is 7/4. The two-axis example shows that a one-ulp difference can
reverse the work while the second residual vanishes. If the exact error
bounds meet the relative checks, both currents and the work have their
correct signs, including zero. These results assume real arithmetic at
supplied coefficients. The bounds do not certify the floating-point
implementation of the checks.

[`PortQuotient.lean`](Max/Field/PortQuotient.lean) checks the extracted
integer reduction for exact cancellation. The remainder
and in-place division visit all 34 limbs from high to low. Every
odd divisor gives exact reduction by the greatest common divisor
found by the Euclidean algorithm. This preserves the sign. Every
even divisor is refused. With exact scaling and accumulation, four
reductions keep the common denominator positive and preserve the sum,
even when area and load share factors. The initial denominator
represents one. Testing every limb for zero is exact for either sign.
An unrepresentable intermediate can still refuse a step.

[`PortState.lean`](Max/Field/PortState.lean) checks the extracted joint
borrow of the field and meter. Every refused plan returns the same error
and restores both inputs for any writeback. The continuation models the
infallible step after admission. It runs only on success. Planning may
reorder private scratch without changing the field or meter. This proof
covers admission given a plan. Planning and the body of the committed
step remain outside its scope.
Restart tests compare checkpoint bytes and readings. The series load
reconnects from its separately saved endpoint current.

[`Winding.lean`](Max/Field/Winding.lean) folds the extracted opening
shares and signed updates over the sampled edges. At most three edges
enter a vertex and three leave it, even across periodic seams. Every
prefix stays within 786432 quarter turns per vertex. Both writes fit
`i32`, including when a self-loop updates one slot twice.

The extracted vertex checks all pass exactly when every discrete
potential gradient gives zero pickup. Adding a potential difference
to each midpoint edge voltage then leaves the terminal reading unchanged.
The proof assumes a zeroed buffer, distinct slots for distinct endpoints,
valid opening counts, one visit per edge and checks covering every
endpoint. It uses real voltages and leaves row traversal to Rust tests.

[`Media.lean`](Max/Field/Media.lean) applies the captured edge, face and
sheet operations to the neighbors returned by the captured boundary
queries. Each cell supplies a quarter of its permittivity and conductivity
to an edge and half its reluctivity to a face. For each missing opposite
cell the sheet adds half the local admittance divided by the normal
spacing. On active stencils with positive permittivity, permeability,
spacing and step, and nonnegative conductivity, the face weight and edge
load are positive. The loaded update realizes the electric energy step.
This uses exact real arithmetic, including the square root. The ordered
fold models the Rust loops given a material lookup. Allocation, flat
array addressing and floating point rounding remain outside this proof.

[`Impulse.lean`](Max/Field/Impulse.lean) bounds the contribution of rounding
the edge products. Each observed change in face flux must equal its
sweep's rounded circulation. Holding the observed states fixed, replacing
the two rounded circulations by the evaluated products changes the energy
residual by at most `4 * q * sum(abs(intensity))`. Each intensity is the
face weight times the middle flux. If the electric equation, drive and
products are exact, this also bounds the absolute residual.

The balance assumes the supplied geometry, constitutive coefficients and
assembly of these lines. Errors in the input products, the electric update
and the final binary64 reductions remain separate. The Rust tests exercise
the actual grid and both signs of antenna work at an open, conducting corner.

[`Courant.lean`](Max/Field/Courant.lean) bounds the exact staggered energy
using the captured product of the old and new flux. In each rectangular
cell the mean squared curl is at most `4 K` times the mean squared electric
field, where `K` is the sum of the squared inverse spacings. The mixed
differences of the twelve edges form a cross product. A transverse
alternating field attains the bound.

Each cell contributes a quarter of each edge and half of each face.
Repeated periodic indices count with multiplicity. At openings there
is no cell outside. With minimum permittivity `e` and maximum reluctivity
`r`, the energy bounds the full centered magnetic energy plus the electric
energy computed with permittivity `e - r dt² K`. That coefficient is positive
below the Courant limit. The proof assumes the material bounds, the
incidence maps and the exact Faraday update on each shared face.

[`Selection.lean`](Max/Field/Selection.lean) discharges the strict Courant
inequality in `Mesh.nonnegative`. The `field-courant` capture supplies the
inverse-square accumulation, speed and lowered limit, fraction cap and
strict acceptance test used by `Scheme::new` and `TimeStep::seconds`.
The proof uses two stored spacings in a plane and three in a volume.
With exact operations, a fixed step is accepted precisely between zero
and the limit lowered by a fraction `2^-48`, both endpoints excluded.

For the rounded limit, each operation on the successful normal trace,
including the square root, may have relative error up to `2^-52`. The
worst-case bound still leaves the electric coefficient strictly positive.
The final comparison checks the actual candidate, even when the product
of a fraction and the limit loses precision. The proof takes the material
extrema, grid spacings and normal-operation error bounds as inputs. It
does not verify the hardware, field updates or floating point reductions.

## Circuit solver

Run both checks from the Max root.

```sh
max-proof-extract check steady compact-update accumulator
merci verify run circuit --repo-root "$PWD" --skip-cache-get
```

The native extractor checks the `accumulator` profile for `ExactSum` and
`compact-update` for `sum::add_compact`. The compact update's
[binary64 model](Max/Generated/CompactUpdateSource/FunsExternal.lean)
uses `Max.SteadyRow.absoluteWord` from [`SteadyRow.lean`](Max/Heat/SteadyRow.lean).
That module also proves the all-cell scan against `state::first_unsteady_row`,
the target of the separate `steady` profile.

The declarative suite checks the loop update, residual and direct
accumulator kernels in both debug and release builds. Signed subtraction
keeps its final borrow assertion in both.
[`subtract_words_execution`](Max/Arithmetic/SignedUpdate.lean) proves it
succeeds on equal-length, ordered magnitudes.

[`Residual.lean`](Max/Circuit/Residual.lean) checks the cell endpoints,
inflow signs, conditions for probing one row, and choice between no excess,
excess confined to gauges and excess on a free row. The comparison uses
the exact sum of signed binary64 words, including the ideal port. Passing
all rows permits an accounting attempt. A single row can only refuse.

Given finite input words and storage, a fresh probe and a cleared full
row both finish with the same exact net current. Each face contributes
at most one signed word per row. Even with the ideal port, an addressable
list has at most 2^64 terms. Their absolute sum fits 34 limbs, including
when cancellation follows an intermediate binary64 overflow. A probe
whose final total cannot be rounded requests a full measurement.

The proof assumes the same computed face words, the correct incident
indices and distinct endpoints for each face. It covers compact and wide
storage. It does not establish convergence of the iteration or rounding
accuracy of the face law.

### Eddy currents at the midpoint

[`Eddy.lean`](Max/Circuit/Eddy.lean) models one closed resistive interval
in exact SI units. Each conducting link has a positive conductance in S.
Insulators carry no current or heat and are omitted. Positive current in A
runs from tail to head, including across a periodic seam. Its value is
`G * (phi_tail - phi_head + source + induced + motion)`, where each voltage
is in V and motion integrates `u × B` along the link with length in m
and magnetic induction in T. The model omits Hall and displacement currents.

For fixed voltages the physical current exists and is unique. An equivalent
port solve can use the existing motional law. Restore `G * (source + induced)`
on each link before measuring power. The artificial ports contribute no
separate work. A reciprocal, positive semidefinite inductance maps loop
currents to flux linkages in Wb. The interval lasts `dt` seconds and the flux
change is minus `dt` times the oriented circulation of induced voltage.

Publication checks that every unit winding closes at every cell, even
when its current is zero. Matching the midpoint currents then implies
continuity by linearity. The flux law must also hold before publication.
Source work in J equals the increase in magnetic energy,
mechanical work (minus motional electric work), and Joule heat. The conductor
owns `dt * I² / G` once per link. A consumer such as mhd may use the half
assigned to each endpoint without adding another loss. These are integrated
currents and energies, separate from current and power densities.

[`EddyFixture.lean`](Max/Circuit/EddyFixture.lean) and the Rust potential
test exercise the same two-link periodic loop in both directions. Lean
also rejects a missing seam, a stale flux, an inconsistent midpoint and
an open winding at rest.

[`EddyLoop.lean`](Max/Circuit/EddyLoop.lean) interprets the captured
[`eddy_loop`](../examples/eddy_loop/transition.rs) update over the rationals.
For positive inductance, series resistance and time step it proves the
midpoint and flux laws. With constant drive the distance to equilibrium
strictly decreases unless the current is already steady. The current can
cross equilibrium on a long step.

For the two-link winding the resulting endpoints, potentials and induced
voltage pass `publish` for arbitrary signed source and motional voltages.
The example checks the floating-point circuit solve and its energy
residual separately. Its tolerances apply only to this benchmark.

## Current and heat

`Max/Heat/CurrentCertificate.lean` models a finite oriented circuit over exact rationals. Cells and electrodes have separate index spaces. A replay uses the same positive conductances, electrode voltages and motional offsets as the target. Positive port current enters the cell.

`Circuit.certifyGap` takes a potential and a proposed face current. It checks the prescribed outflow on every cell, including floating gauge cells. On success the returned value bounds the resistance-weighted squared current error in watts, conditional on a steady potential for that circuit. The proof derives the cancellation from the endpoint incidence. The Lean reference checker scans all faces per cell. The Rust checker gathers the same rows in a single face pass.

With zero ideal ports, the replay's excess total heat equals that squared error. Subtracting the gap from replay heat therefore gives a lower bound on steady heat. A nonzero port adds signed work and can reverse the bias. Heat on a subset of faces also lacks the total's cancellation.

`Max/Heat/SteadyHeat.lean` proves existence of a rational steady potential whenever a feasible current exists. Any two steady potentials produce the same current and heat. Each floating component may have its own arbitrary potential offset. For zero ports, the zero current is feasible. The enclosure and signed-error theorems then apply to a uniquely defined steady heat without supplying a reference solution.

`Max/Heat/PortResponse.lean` checks port patterns, trial potentials and residual flows over exact rationals. Each residual flow must balance its pattern minus the trial Laplacian on every cell. The checked columns bound the response to any signed linear combination, including dependent patterns. Combining the flows before taking their energy retains the cross terms.

To enclose the heat of a particular circuit, the combined load must equal its prescribed inflow on every cell. The response adds to a verified zero-port base for the same affine drive. Changing the drive preserves the response on the same operator and requires a new base. Changing a conductance requires rechecking the columns. With a feasible primal flow, the same residual columns bound the signed correction to the exact replay heat at the candidate potential.

`Max/Heat/PortHeat.lean` proves two enclosures for the unique steady heat at the prescribed inflow. The first uses the triangle and reverse triangle inequalities in the resistance norm and needs one feasible flow. The signed bound also needs a port-only flow. If their energy bounds are U for the squared replay error and Q for the port flow, the upper correction to exact replay heat is Q for U ≥ Q and 2√(UQ) − U for U < Q. The lower correction is −U − 2√(UQ). Both remain valid with outward replay endpoints. Taking their intersection matches the two sources of evidence used by Rust.

`Max/Frontiers/CoupledPortGram.lean` bounds the signed correction about exact replay heat plus twice the trial adjoint paired with the residual. It proves that the full resistance-weighted Gram of two witness flows dominates the Gram of their gradient currents. This gives closed upper and lower bounds even for dependent flows. The circuit theorem accepts a proposed matrix that dominates the full witness Gram. The scalar enclosure also applies to a tighter matrix when a separate proof establishes that it dominates the projected Gram directly. On two parallel ½ S faces, inserting the exact projected error in one diagonal while keeping the full cross term produces a positive semidefinite matrix with a claimed interval of [0, 1] W for a true correction of −1 W. The Rust checker uses the scalar and norm bounds described above.

### Exact dyadic steady replay

`Max.Heat.SteadyDyadicReplay` checks that positive factors clear the denominators
of every original cell equation, including floating rows. An integer
numerator at a supplied dyadic precision can then pass the original steady
equations exactly. An odd-modulus row that annihilates the cleared matrix
and reads its right-hand side nonzero excludes every dyadic precision.
This also excludes every finite binary64 potential, since those values
lie on the grid of spacing $2^{-1074}$.

`Max.Heat.SteadyDyadicReplayControls` gives a 9 S face with 3 A prescribed
inflow. The unique potential is $1/3$ V, with current 3 A and heat 1 W.
Modulus 3 misses the obstruction and modulus 9 detects it. The positive
control accepts $1/2$ V for the corresponding 9/2 A inflow. A family of
$m$ parallel paths of $m$ unit resistors has unit terminal conductance
for every $m$. At unit voltage and precision $b$, the minimum replay
heat exceeds the physical heat by $r(m-r)/4^b$, where $r=2^b\bmod m$.
The bound is attained by using integer edge drops that differ by at
most one tick.

From `proofs/`, run `lake build Max.Heat.SteadyDyadicReplayControls`.

### Electrothermal symmetry breaking

`Max.Heat.Electrothermal` models two parallel channels with conductance $T^2$,
unit heat capacity and ambient cooling, ambient $a>0$, nonnegative
cross-cooling $k$, and a signed prescribed source current $I$. It checks
unequal positive equilibria by comparing $1-2k$ to zero and
$I^2(1-2k)^3$ to $16a^3(1+2k)$. Both comparisons must be strict.
Above onset there are exactly two unequal equilibria, related by
exchanging the channels. Rational inputs can replay the two comparisons
without representing the actual equilibria.

`Max.Heat.ElectrothermalControls` checks that symmetric thermal rates and
electrical readings agree across the coupling choices. At $a=1$ and
$I=20$, both temperatures equal 5 at equilibrium. The common derivative
is $-13/5$ and the derivative in the temperature-difference direction is
$3/5-2k$. At temperatures $(6,4)$ the exact difference of the rates is
$162/169-4k$. This checks opposite drift at $k=0$ and $k=1/2$ with the same
symmetric calibration, and excludes unequal equilibria at $k=3/10$,
where the threshold is attained.

From `proofs/`, run `lake build Max.Heat.ElectrothermalControls`.

### Heat in a collapsing resistive layer

`Max.Heat.CollapsingLayerHeat` registers an oriented path in the original
circuit, including its two exterior faces. Steady balance and nonnegative
port inflow order the path currents between the exterior traces $a$ and
$b$. With zero motional voltage on the layer faces, their total resistive
drop is the difference of the layer endpoint potentials. The heat is the
sum of the original replay's `faceHeat` on the registered layer faces.

For total resistance $R>0$ and voltage drop $D$, the exact feasible range is
$a\le D/R\le b$ and $D^2/R\le H\le (a+b)D-Rab$. The certificate clears
these denominators using $R>0$. `Max.Heat.CollapsingLayerHeatReplay` proves that
one positive resistor realizes the lower endpoint and two suffice for every
larger feasible heat. The realization uses rational conductances and
nonnegative port inflows in a steady series circuit. The range certifies
feasibility from the given traces and totals. The replay sum certifies the
heat of a particular path.

`Max.Heat.CollapsingLayerHeatControls` checks two circuits with unit exterior
resistances, two half-ohm layer resistors, and inflows $(1,0,1)$ and $(0,2,0)$.
At every rational electrode voltage pair $(V_L,V_R)$ the entrance current
is $k=(V_L-V_R-3)/3$ and the exit current is $k+2$ in both circuits. Their
layer heats are $(k+1)^2$ and $(k+1)^2+1$ W, giving 1 W and 2 W at
$(V_L,V_R)=(1,-2)$. The controls also realize an interior heat of $3/2$ W
and preserve the five layer readings when one stored face is reversed.

```sh
lake build Max.Heat.CollapsingLayerHeatControls
```

## Exact rational outage receipts

`Max.Heat.OutageReceipt` retains distinct edge IDs through mask selection and
restricts graph connectivity to the registered terminal labels. Gluing
embeddings whose images meet exactly at those labels induces the ordinary
equivalence-relation join for a realized pair of masks. Mask weights sum
to one, and the positive support under strict retentions is exactly the
set of reachable terminal partitions. The individual laws determine the
glued law under independence by summing product masses over the joins.
Use the common prior and conditional products below when failures share
an environment.

For repeated wiring, the least closed query family contains every original
query joined with an admitted history. With correct reads on that family,
the original receipt answers each covered history, and lookup outside
coverage returns `none`. `Max.Heat.OutageReceiptWords` clears the rational
mask weights over the product of the registered denominators. This
product bounds each multiplication prefix and each sum over distinct masks.
A checked mask classifier then connects the integer numerator to the
declared partition mass or wiring response.

`Max.Heat.OutageReceiptControls` checks the star and triangle with equal
pair probabilities and nominal current maps but service probabilities
$53/96$ and $5/9$ after wiring terminals 1 and 2. The passing pair has
equal full laws. On the same four-terminal path the elementary reads
agree at $3/8$ and the joined reads are $7/8$ and $17/20$. There is a
rational collision for every scalar linear row on the fixed two-edge
path, with an actual wire that distinguishes its two inputs.

### Physical reads on a reduced tree

`Max.Heat.OutageTreeReceipt` registers edge cuts and terminal walks on an
effective graph. A pair wire repairs connectivity exactly when every
off-path edge survives and at most one edge on the path fails. With
positive effective retentions $q_e$, the unwired probability is
$T=\prod_e q_e$. Each pair read $R$ gives the path sum of reciprocals
$R/T-1+|P|$. A checked left inverse of the path matrix recovers the
effective retentions. The decoder validates a positive base, strict
probability bounds and agreement with every supplied read.

`Max.Heat.OutageTreeReceiptControls` binds this decoder to the five-edge
quartet and checks all six physical reads. It refuses zero normalization
and an inconsistent read table and exhibits a failed contraction through
a labeled midpoint.
Authenticating reduction from an original graph and bounding query work on
the effective graph belong to the registration.

### Shared failure environments

`Max.Heat.ConditionalOutageReceipt` mixes conditionally independent outcomes
within a registered common environment. The exterior's conditional wiring
law, including its private failures, must be constant across the states
with each visible label. Under that condition, prior-weighted response rows
on each visible fiber suffice for every admissible exterior.
The physical bridge requires a proof that the induced exterior terminal
law is constant on each fiber and uses each state's original edge weights.
A series exterior swaps $1/2$ and $1/3$ on its edges, keeps the same
terminal law, and gives a glued service probability of $7/12$ in the control.
With full visibility, positive prior weights and separating queries,
this criterion recovers each conditional law. Even a single edge with
strictly interior rational retentions needs one linear field per positive
state when the exterior can distinguish every state.

The controls share the complete marginal law of each of two parallel
patches and yield service probabilities $11/16$, $3/4$ and $13/16$
under three couplings. Three parallel patches can have pairwise
independent outages and still differ from the independent service value
$7/8$, giving $55/64$ and $57/64$ in the parity controls.

From `proofs/`, run
`lake build Max.Heat.OutageReceiptControls Max.Heat.OutageTreeReceiptControls Max.Heat.ConditionalOutageReceiptControls`.

## Finite-horizon lumping from return defects

`Max.Arithmetic.FiniteReturnLumping` checks an exact stochastic matrix, positive
stationary law and surjective block map. It recomputes the calibrated
block kernel and proves that each exact zero forces zero probability
on the corresponding original hidden rows. Under detailed balance,
the stationary two-step return gap equals the weighted squared row
defect, and a verified zero gives strong lumpability. Under the same
hypothesis, the signed difference of two-transition histories is a
middle-block Gram table. With two blocks the total variation of those
histories is exactly the return gap.

`Max.Arithmetic.FiniteReturnCalibration` groups each hidden row by destination
block, then accumulates the stationary block masses and weighted rows.
Lean proves that the indexed tables agree with the original calibration.
The zero-return checker uses the grouped row defect after validating
detailed balance, which equates it to the measured return gap.

`Max.Arithmetic.FiniteReturnHistory` identifies the distribution on complete
visible histories, including all intermediate observations.
From the registered stationary law, detailed balance and exact calibration
give an upper bound on whole-history TV of
$\min(1,T(T-1)A_2)$, where $A_2$ is the stationary mean of the squared
individual row TV errors. The measured return gap $\delta$ also
gives $k\delta T(T-1)/4$ for $k$ blocks. The stronger lagged bound
uses the stationary persistence of the row error. Both zero and one
transitions have exact stationary agreement.

`Max.Arithmetic.FiniteReturnHistoryReceipt` compares the stationary bound with
the requested tolerance using exact rationals. The checker computes the
coarse matrix once when it evaluates the row errors. Bounds above
tolerance leave the request unresolved.
`Max.Arithmetic.FiniteReturnEvidenceControls` gives two reversible refinements
with the same calibration and identical two-transition histories. Their
three-transition errors are $3/64$ and $33/1024$, on opposite sides of $1/25$.

`Max.Arithmetic.FiniteReturnHitting` checks avoidance through a specified
horizon by backward killed propagation, counting time-zero hits.
The declared-start receipt checks nonnegative initial masses with sum one
and compares both kernels from the same initial block distribution.
A point start attains the worst discrepancy over hidden starts.
The table-backed evaluators use one completed survival vector per
kernel for either the declared start or the uniform bound. For a positive
horizon, each evaluator materializes the coarse matrix once before
propagation. At eight transitions with block 1 as the target, the
fast-mixing control passes the $1/100$ tolerance from stationarity
conditioned on block 0. From hidden state 0 the same query exceeds
that tolerance. For the conditional start, the adjacent-flip event
has a larger gap than the hitting event.
The tiny-support control keeps $2^{-30}$ distinct from zero. The runtime
tables carry one vector per chain in the loop. An executable absorbing
chain control runs the hitting and adjacent-flip calculations for 20,000
transitions.

From `proofs/`, run
`lake build Max.Arithmetic.FiniteReturnLumpingControls Max.Arithmetic.FiniteReturnHistoryControls Max.Arithmetic.FiniteReturnHittingControls Max.Arithmetic.FiniteReturnEvidenceControls`.

## Smooth convex interpolation with uncertain gradients

`Max.Whitney.ConvexGradientInterpolation` checks one corrected gradient and one
height per registered drive. The gradients lie in the supplied coordinate
boxes and every ordered pair passes the same smooth convex inequality.
At equal drives, the opposite inequalities force the same gradient and
height. The exact duplicate conflict check binds two original labels and
a strict coordinate gap.

A rejection carries nonnegative balanced edge weights and a trial
correction. The check evaluates its box membership and the signs of its
partial slopes. Each feasible displacement has nonnegative linear
contribution, and the remaining quadratic is a sum of nonnegative
weighted squares. A strictly positive lower bound then excludes every
real correction. The rational accept and reject checks transfer their
conclusions to the same finite real model. The equivalence between its
ordered-pair conditions and interpolation by one smooth convex potential
comes from Taylor, Hendrickx and Glineur.
[Corollary 1](https://arxiv.org/pdf/1502.05666v6#page=10)

`Max.Whitney.ConvexGradientInterpolationControls` checks the three-site case
where the two adjacent cycles together have minimum $3/200$, although
each simple cycle of length two or three has an allowed correction
with negative weight. The equality case accepts with zero margin.

`Max.Whitney.ConvexGradientInterpolationCubic` checks the rational 29-site
input in dimension 30 that requires an irrational correction. Exact
cubic coefficients bind 43 tight edges to the original ordered-pair
rows. Positive edges to pinned sites and a balanced objective with
minimum zero fix all 14 free coordinates, each equal to the positive
cube root of two or its square. The module certifies the supplied
instance. A general shared-root verifier needs a separate degree and
arithmetic budget.

From `proofs/`, run
`lake build Max.Whitney.ConvexGradientInterpolationControls Max.Whitney.ConvexGradientInterpolationCubic`.

## Point-charge equilibria

For sites `pᵢ` and charges `qᵢ`, put `wᵢ(x) = qᵢ / dist(x,pᵢ)³`.
An equilibrium avoids every site and satisfies `∑ wᵢ(x)(x − pᵢ) = 0`.
Call it exceptional if `∑ wᵢ(x) = 0` as well. This is the locus excluded
from the mixed-sign bound of [Enciso and Peralta-Salas](https://arxiv.org/abs/2609.03965).
The Lean proofs below use the field formula directly.

Assume distinct sites and nonzero charges. Given one exceptional point
`x`, invert the sites in the unit sphere about `x`. Every point equidistant
from their images inverts back to an exceptional point. If deleting one
site leaves an affinely independent family, this finds every other
exceptional point. Two distinct centers give a line of centers, so three
exceptional points force infinitely many (`Exceptional.infinite_of_three`).

For sites spanning dimension `d` in the full ambient space, at most
`d + 2` sites imply at most two exceptional points
(`exceptional_encard_le_two`). A distinct second point requires a sphere
through all the sites and is the inverse of the first in that sphere.
On five vertices of the unit half-width cube, `Cube.five_exact` gives
precisely the two axial heights 1 and 3. On all eight vertices,
`Cube.axis_exceptional` gives an entire axis and `Cube.spanning_infinite`
checks full span, unit charge magnitudes and infinitude.
The bound concerns only the exceptional subset of equilibria.

Build with `lake build Max.Hypotheses.Electrostatics.Cube`.

### Polynomial Maxwell

The [challenge guide](POLYMAX_CHALLENGE.md) tracks the exact statement,
the reductions and the exponential gap.
The [PolyMax proof guide](POLYMAX.md) maps the problem statements,
reductions, lower bounds, paper arguments and open estimates.
Import [Basic](Max/Hypotheses/PolyMax/Basic.lean) for the original
signed question or [Energy.Bounds](Max/Hypotheses/PolyMax/Energy/Bounds.lean)
for the signed fiber and volume questions. Build
[Max.Hypotheses.PolyMax](Max/Hypotheses/PolyMax.lean) for all results.

The isolated count has exponential upper bounds from
[complex degree](Max/Hypotheses/PolyMax/Challenge/Degree.lean)
and [sign concentration](Max/Hypotheses/PolyMax/Challenge/Concentration.lean)
with a [cubic lower bound](Max/Hypotheses/PolyMax/Realization/Bounds.lean).
The latter order persists for [neutral unit charges in any cap](Max/Hypotheses/PolyMax/Realization/Unit/Certificate.lean).
A polynomial upper bound remains open.

### Finiteness outside the exceptional set

[Ordinary](Max/Hypotheses/Electrostatics/Ordinary.lean) proves
`finite_nonexceptional` for distinct sites with nonzero real charges in
any real inner product space. This establishes the qualitative finiteness
conclusion of Enciso and Peralta-Salas without a numerical count.

Write S for the weight sum. At a field zero with S ≠ 0, the coefficients
bᵢ = wᵢ/S reconstruct the position as a barycenter in the finite-dimensional
site span. Fix one of the finitely many critical values.
[OrdinaryProjection](Max/Hypotheses/Electrostatics/OrdinaryProjection.lean)
shows that infinitely many values of any bᵢ would give complex solutions
with that coordinate tending to zero.

[OrdinaryBoundary](Max/Hypotheses/Electrostatics/OrdinaryBoundary.lean)
normalizes the constant, position and complex quadratic form ∑ zⱼ²
together. Sites with
nonvanishing limiting squared-distance form lose their barycentric weight.
An affine test from the imaginary parts of the remaining distance forms
forces a real projective position. Only one site can then have vanishing
distance, contradicting the fixed potential.

[OrdinaryConsequences](Max/Hypotheses/Electrostatics/OrdinaryConsequences.lean)
transfers infinitude on any prescribed set. Every nontrivial connected
set of field zeros is exceptional throughout and has constant potential.
For seven distinct spanning sites in dimension three, only finitely many
field zeros have zero potential. On a common sphere all field zeros
are finite in number. With full affine span, infinite intersections with lines or circles
require eight sites, or eleven on a circle with nonzero potential.

Build with `lake build Max.Hypotheses.Electrostatics.OrdinaryConsequences`.

### Minimum support for an infinite exceptional set under full affine span

For distinct sites whose affine span is all of ℝ³ and nonzero real charges,
[`MirrorCapture.minimum`](Max/Hypotheses/Electrostatics/SixSites.lean)
proves that the minimum is six. Unit magnitudes attain it.
The span hypothesis matters. With charges +1 at ±e₁ and −1 at ±e₂,
[four coplanar sites](Max/Hypotheses/Electrostatics/PlanarSquare.lean)
already give an entire exceptional axis.
The minimum for all pole-free field zeros is also six by
[`Ordinary.minimum`](Max/Hypotheses/Electrostatics/OrdinaryConsequences.lean).

[verify_mirror_arc](../crates/max-arith/src/mirror.rs) takes three upper
sites with charges +1, +1, −1. Reflect them across the horizontal plane
and negate their charges. The checker requires positive heights, the first
two summing to the third, equal squared radii about the origin and nonzero
projected area. It widens each coordinate before arithmetic. For all signed
32-bit inputs the [extracted code](Max/Generated/MirrorSource.lean)
[terminates and decides these conditions](Max/Hypotheses/Electrostatics/MirrorCapture.lean).
`MirrorCapture.exact_verdict` proves the first error in the order height,
balance, radius, span.
Rejection does not exclude other constructions.

`MirrorCapture.certified` takes only the successful return. It gives
[distinct spanning sites](Max/Hypotheses/Electrostatics/MirrorSupport.lean)
and a [regular analytic arc](Max/Hypotheses/Electrostatics/MirrorArc.lean)
of exceptional points through the origin. Two distance ratios reduce the
normal field equation to a cubic. A quadratic recovers the common scale,
including at the origin where its leading coefficient vanishes. The first
ratio recovers the parameter, so the arc has nonzero velocity. Regularity
here concerns the arc. The spatial field derivative has a tangent kernel.

[MirrorConsequences](Max/Hypotheses/Electrostatics/MirrorConsequences.lean)
uses the same success result. Every line or circle contains only finitely
many pole-free field zeros. Place one more distinct site anywhere.
For any choice of seven nonzero charges `certified_seventh_anywhere`
then gives only finitely many field zeros in all of space.
The theorem `spherical_gap` combines the checked mirror witness,
the seven-site exclusion and the eight-site circle. Among distinct
spanning sites on a common sphere, infinitude is possible at six and
eight but impossible at seven.

The accepted upper sites (2,2,1), (−2,2,1), (1,−2,2) give two controls.

* [MirrorShape](Max/Hypotheses/Electrostatics/MirrorShape.lean) confines
  every exceptional point to the mirror plane. Every line in that plane
  and every circle there through the origin meet this set only finitely
  often. In particular the analytic arc escapes both shapes locally.
* [MirrorLift](Max/Hypotheses/Electrostatics/MirrorLift.lean) gives positive
  distance ratios 1, 4, ∛(128/65) for these pairs. Both affine cancellations
  and the linearized squared-distance equations hold. No point realizes the
  distances at any positive scale.

Run `merci capture check mirror` and `cargo test --locked -p max-arith mirror`
from the root. From `proofs/`, run
`lake build Max.Hypotheses.Electrostatics.SixSites Max.Hypotheses.Electrostatics.MirrorShape Max.Hypotheses.Electrostatics.MirrorLift Max.Hypotheses.Electrostatics.MirrorConsequences`.

### Removing a charged site by inversion

[Kelvin](Max/Hypotheses/Electrostatics/Kelvin.lean) indexes the center by
`none`. Under unit inversion each surviving charge is divided by its
distance to the center. At an exceptional point with potential `C` and
distance `r` to the center, the new weight sum is `r³ C`. Removal preserves
equilibrium exactly at zero potential. The new potential there is the
negative of the removed charge, which prevents a second uncorrected
removal at any surviving site. At nonzero potential the necessary center
charge is `−C`.

[Keeping the center](Max/Hypotheses/Electrostatics/KelvinSpan.lean)
preserves the affine span. For finite, distinct, spanning sites, deleting
it loses full span exactly when the original sites lie on a common sphere.

[SevenSites](Max/Hypotheses/Electrostatics/SevenSites.lean) applies this
construction to four reflected pairs. Opposite field signs at the ends of
each nearby slice give infinitely many exceptional points by continuity.
The seven explicit image sites span space, with nonzero charges and
potential `−2√2` on the exhibited infinite set. The second moment identity
excludes a common sphere. This proof needs no analytic parametrization.

Build with `lake build Max.Hypotheses.Electrostatics.KelvinSpan Max.Hypotheses.Electrostatics.SevenSites`.

### Spherical reconstruction and the sign obstruction

Take sites on a sphere of radius R > 0 centered at the origin.
[SphericalLift](Max/Hypotheses/Electrostatics/SphericalLift.lean) folds
space onto the closed ball by sending x to 2R²x/(R²+‖x‖²). Each fiber
consists of an inversion pair, with a single point at the center or rim.
Positive affine gaps R²−⟨u,pᵢ⟩ exclude poles. Their inverse cubes of square
roots give the same relation test and preserve infinitude. For spanning
sites the [affine probe](Max/Hypotheses/Electrostatics/AffineProbe.lean)
also yields an exact feasibility test. Proposed squared distances
h−2⟨z,pᵢ⟩ are realizable up to positive scale iff h > 0 and 2R‖z‖ ≤ h.

[SevenFrontier](Max/Hypotheses/Electrostatics/SevenFrontier.lean)
compares any two zero-potential exceptional points. If all but two
charges have the same sign, a nonnegative test with two prescribed
zeros forces proportional distances. For distinct spanning sites with
nonzero charges this leaves at most two such points. On a sphere every
exceptional point has zero potential, so an infinite set requires at
least three sites of each sign. Seven sites must split three against four.

Build with `lake build Max.Hypotheses.Electrostatics.SphericalLift Max.Hypotheses.Electrostatics.SevenFrontier`.

### Six sites force a sphere and a unique pairing

[SixClassification](Max/Hypotheses/Electrostatics/SixClassification.lean)
proves `six_classification`. For six distinct spanning sites in dimension
three with nonzero charges, infinitely many exceptional points force a
common sphere and a unique fixed-point-free pairing satisfying the
relation law below. The partners have opposite signs. No smoothness or
prescribed potential is required.

[WeightRank](Max/Hypotheses/Electrostatics/WeightRank.lean) leaves
infinitely many points at zero potential. At a boundary contact exactly
two roots vanish. [SixContact](Max/Hypotheses/Electrostatics/SixContact.lean)
cubes the two-term gradient limit to get qᵢ²wᵢ + qⱼ²wⱼ = 0 for every
zero-potential relation w. The limiting relation vanishes exactly at
that pair, separating it from all other sites.
[SixPairing](Max/Hypotheses/Electrostatics/SixPairing.lean) recovers the
involution and proves that the affine relations all kill squared norms.
Completing the square gives a common sphere.

Build with `lake build Max.Hypotheses.Electrostatics.SixClassification`.

[SixChord](Max/Hypotheses/Electrostatics/SixChord.lean) shows that the
three homogeneous chord vectors qⱼ²(1,pᵢ) − qᵢ²(1,pⱼ) are proportional.
[SixGeometry](Max/Hypotheses/Electrostatics/SixGeometry.lean) gives the
two alternatives in `six_geometry`. Parallel chords give reflection in a
plane through the support center with sign reversal. Otherwise inversion
in a sphere orthogonal to the support sphere exchanges partners, with
qⱼ dist(pᵢ,o) = −qᵢR for inversion center o and radius R. Equal charge
magnitudes force reflection.

[SixScalar](Max/Hypotheses/Electrostatics/SixScalar.lean) describes the
entire exceptional locus under these hypotheses. The distance equation
qⱼ dᵢ = −qᵢ dⱼ for one pair puts the point on the common plane or sphere.
There `SixPairing.reduction` leaves one three-term scalar equation.
The support symmetry alone does not assert infinitely many roots.

Build with `lake build Max.Hypotheses.Electrostatics.SixGeometry`.

### Projective tests for seven sites

[SevenPhysical](Max/Hypotheses/Electrostatics/SevenPhysical.lean) takes the
complex space W of affine relations annihilating squared distances to every
point. On a common sphere the extra condition is automatic. For seven
distinct spanning sites in dimension three, W has dimension at most three
and each nonzero vector has at most three zero entries.

For nonzero charges choose one cube root rᵢ of each charge. At an exceptional
point of zero potential, tᵢ = rᵢ/dᵢ satisfies the
[complex system](Max/Hypotheses/Electrostatics/SevenSystem.lean).
Its cubes lie in W and the vector with entries rᵢ²/tᵢ² annihilates W.
An infinite physical set forces a weight ratio to take infinitely many
values. This implication needs no choice of a smooth arc.

[ComplexProjection](Max/Hypotheses/Electrostatics/ComplexProjection.lean)
uses Chevalley's theorem and the Nullstellensatz to show that infinite
ratio images of the complex system are cofinite.
[SevenProjection](Max/Hypotheses/Electrostatics/SevenProjection.lean)
normalizes the roots and takes a convergent subsequence approaching any
chosen coordinate zero. The [gradient test](Max/Hypotheses/Electrostatics/SevenIncidence.lean)
rules out an isolated vanishing coordinate. For nonzero coefficients:

* If W has dimension three, [SevenLine](Max/Hypotheses/Electrostatics/SevenLine.lean)
  excludes infinite projective variation inside any proper subspace.
  The gradient must still annihilate all of W.
* In dimension at most two, [SevenPencil](Max/Hypotheses/Electrostatics/SevenPencil.lean)
  forces three proportional coordinates under infinite variation. The
  classes have size two or three and seven is odd.

Build with `lake build Max.Hypotheses.Electrostatics.SevenPhysical Max.Hypotheses.Electrostatics.SevenLine Max.Hypotheses.Electrostatics.SevenPencil`.

### A boundary test on the original family

[KelvinProjection](Max/Hypotheses/Electrostatics/KelvinProjection.lean)
preserves information about a specified infinite family when taking a
complex limit. At a coordinate i without a proportional partner, assume
every ratio i/j with j ≠ i has finite fibers in the family. Excluding
finitely many previously seen ratios still leaves an infinite projection.
Chevalley then gives a normalized sequence approaching the coordinate
boundary with every such ratio injective. In a three-dimensional weight
space with nonzero coefficients, triple rigidity forces at least four
vanishing coordinates there.

[KelvinLift](Max/Hypotheses/Electrostatics/KelvinLift.lean) appends a
site at infinity to a nonzero potential level C. Its formal distance is
one, its charge and weight both −C. The relation space is the graph of
the negative second moment on the original affine relations. Every
nonzero graph relation needs four coordinates for distinct sites.

Build with `lake build Max.Hypotheses.Electrostatics.KelvinLift`.

[KelvinIncidence](Max/Hypotheses/Electrostatics/KelvinIncidence.lean)
proves `seven_incidence_avoiding` for seven distinct spanning sites in
dimension three with nonzero charges and infinitely many exceptional
points. Mark any three sites. Some collinear triple or concyclic quartet
omits at least one marked site. In particular there must be at least two
such subsets.

At a nonzero level, imposing an independent ratio confines the augmented
weights to a complex plane whose real physical part lifts only finitely
often. The boundary argument therefore forces a relation supported on
at most four extended sites for each unpaired coordinate, vanishing at
that coordinate. [KelvinGeometry](Max/Hypotheses/Electrostatics/KelvinGeometry.lean)
translates small supports back to collinearity or concyclicity.

Build with `lake build Max.Hypotheses.Electrostatics.KelvinIncidence`.

### Forcing a partner at every coordinate

[KelvinPartners](Max/Hypotheses/Electrostatics/KelvinPartners.lean)
proves `Kelvin.seven_paired` for seven distinct spanning sites in dimension
three with nonzero charges at an infinite nonzero exceptional level.
Each coordinate, including infinity, is proportional to another on the
entire three-dimensional graph of the second moment.

Suppose a coordinate has no partner. A boundary contact there has
exactly four zeros. If two zeros are proportional, fix their root ratio
along a subsequence and [merge their terms](Max/Hypotheses/Electrostatics/KelvinMerge.lean)
in the gradient equation. This leaves at most three zeros, contradicting
triple rigidity. All four coordinates must therefore lack partners.
[KelvinCover](Max/Hypotheses/Electrostatics/KelvinCover.lean) shows that
two distinct such blocks share at most one index. Three blocks would
need nine indices. With one or two blocks there is a test relation on the
complement of a contact's support. Restricting to that complement drops
the dimension, and [KelvinComplement](Max/Hypotheses/Electrostatics/KelvinComplement.lean)
uses a varying ratio to isolate a single nonzero gradient term.

Build with `lake build Max.Hypotheses.Electrostatics.KelvinPartners`.

### The charge law and inversion

[KelvinPairing](Max/Hypotheses/Electrostatics/KelvinPairing.lean)
turns the partners into a fixed-point-free involution. Each class has
size two. Testing relations on two pairs against physical samples gives
qᵢ²wᵢ + qⱼ²wⱼ = 0 on the whole graph, with charge −C at infinity.
[KelvinPairLaw](Max/Hypotheses/Electrostatics/KelvinPairLaw.lean)
recovers opposite signs and the physical distance ratio.

[KelvinSymmetry](Max/Hypotheses/Electrostatics/KelvinSymmetry.lean)
takes the partner k of infinity as center. The other sites are exchanged
in pairs by inversion of radius R = qₖ/C > 0. On the sphere the pair
laws hold automatically. [KelvinSymmetryScalar](Max/Hypotheses/Electrostatics/KelvinSymmetryScalar.lean)
reduces the exceptional set exactly to one equation there. Add qₖ/R³
to the sum of wᵢ(1 − qᵢ²/qⱼ²) over the positive member i of each finite
pair with partner j. The result must vanish.

Build with `lake build Max.Hypotheses.Electrostatics.KelvinPairing Max.Hypotheses.Electrostatics.KelvinSymmetryScalar`.

### Seven-site rigidity and adding a site

[KelvinSymmetrySeven](Max/Hypotheses/Electrostatics/KelvinSymmetrySeven.lean)
proves `Kelvin.seven_symmetry` for seven distinct spanning sites in
dimension three with nonzero charges and infinitely many exceptional
points. Finiteness of critical values supplies an infinite level C,
necessarily nonzero. Every exceptional point has that same potential,
including any isolated ones. Each finite pair has opposite signs and
unequal magnitudes. The sphere and scalar equation above describe the
entire exceptional set. One still has to test the scalar equation for
infinitely many roots.

[KelvinSymmetryUnique](Max/Hypotheses/Electrostatics/KelvinSymmetryUnique.lean)
proves uniqueness of the potential, center and involution. Any infinite
exceptional subset determines the sphere. A constant distance ratio
between distinct sites on such a subset identifies a pair.

[SeventhSite](Max/Hypotheses/Electrostatics/SeventhSite.lean) starts
with six distinct spanning sites in dimension three supporting infinitely
many exceptional points at fixed nonzero strengths. At most one fresh
location admits infinitely many field zeros after arbitrary retuning of
all seven nonzero strengths. Extend a six-site relation with all coordinates nonzero by zero. Its
second moment vanishes, so the inversion center must be the new site z.
For each old pair i,j the relation law forces
pⱼ − z = (qⱼ²/qᵢ²)(pᵢ − z) in the original strengths. This determines
z or rules out any extension. Equal magnitudes rule out every location.

Build with `lake build Max.Hypotheses.Electrostatics.KelvinSymmetryUnique Max.Hypotheses.Electrostatics.SeventhSite`.

### Center charges for three inverse pairs

[FourCapsProfile](Max/Hypotheses/Electrostatics/FourCapsProfile.lean)
defines F on the unit sphere as a sum of three inverse powers of
1 − ⟨bᵢ,x⟩. Assume independent bᵢ of norm less than one and nonzero real
coefficients. [ProfilePairsGeometry](Max/Hypotheses/Electrostatics/ProfilePairsGeometry.lean)
realizes these parameters by three inverse pairs and a center of strength h.
[ProfilePairs](Max/Hypotheses/Electrostatics/ProfilePairs.lean) proves
that the exceptional set is precisely the spherical level F = −h,
even if it consists of a single point.

[ProfileBoundary](Max/Hypotheses/Electrostatics/ProfileBoundary.lean)
homogenizes the squared critical equations. A zero gap would force a real
solution by the Gram identity, then violate independence at infinity or
strict interiority at finite distance.
[ProfileProjection](Max/Hypotheses/Electrostatics/ProfileProjection.lean)
uses compactness and complex projection to deduce finite gap images.
[ProfileExtrema](Max/Hypotheses/Electrostatics/ProfileExtrema.lean)
proves that all constrained critical points form a finite set.
[ProfileLevels](Max/Hypotheses/Electrostatics/ProfileLevels.lean)
shows every strictly intermediate fiber is uncountable by removing its
stereographic image from the plane under a countability assumption.

[ProfileInterval](Max/Hypotheses/Electrostatics/ProfileInterval.lean)
proves that infinitely many exceptional points occur exactly for h in
(−max F, −min F), including the auxiliary case h = 0. For a genuine
seventh charge h ≠ 0 this is also the criterion for infinitely many
equilibria of any kind. If the original six sites already
have infinitely many exceptional points, small center charges of either
sign work without retuning. The set of possible new locations even with
retuning is then exactly the singleton containing the center.

Build with `lake build Max.Hypotheses.Electrostatics.ProfileInterval`.

### Four equilibrium components from three scalar sources

[FourCapsBounds](Max/Hypotheses/Electrostatics/FourCapsBounds.lean)
and [FourCapsGeometry](Max/Hypotheses/Electrostatics/FourCapsGeometry.lean)
bound the profile strictly below 23999/1000 on a separating latitude
and on the three arcs below it where the top two projections tie.
[FourCaps](Max/Hypotheses/Electrostatics/FourCaps.lean) separates four
components of the level and strict superlevel, and four local maxima.
[FourCapsMixedMap](Max/Hypotheses/Electrostatics/FourCapsMixedMap.lean)
exchanges a source and the constant term by a change of sphere coordinates.
[FourCapsMixed](Max/Hypotheses/Electrostatics/FourCapsMixed.lean)
transfers both component bounds to mixed scalar signs.
[FourCapsMixedRegular](Max/Hypotheses/Electrostatics/FourCapsMixedRegular.lean)
keeps the mixed coefficients fixed and moves the level up by at most
1/4000 while retaining at least four components.

[ProfileCharts](Max/Hypotheses/Electrostatics/ProfileCharts.lean)
slices the joint norm-squared and profile map at a regular level.
[FourCapsPhysical](Max/Hypotheses/Electrostatics/FourCapsPhysical.lean)
gives seven distinct spanning sites for each sign pattern. For regular
levels arbitrarily close above both thresholds, the exceptional set is
a compact topological one-manifold with finitely many components, at
least four. Every component is uncountable and remains a component of
the full field-zero set. The sign patterns refer to scalar coefficients.
The physical charges in each pair always have opposite signs.
Regularity at the two exact thresholds and equality of the count to
four are separate questions.

Build with `lake build Max.Hypotheses.Electrostatics.FourCapsPhysical`.

### Balanced four-term sections

The examples above split three terms against one when the constant is
counted. For the two-against-two split,
[BalancedSaddle](Max/Hypotheses/Electrostatics/BalancedSaddle.lean)
uses four positive simplex coordinates z and balances the sums of
zᵢ^(−3/2) over the two pairs. Subtracting the radial component of a
tangent vector preserves its second variation.
[BalancedHeight](Max/Hypotheses/Electrostatics/BalancedHeight.lean)
sets a and b to the differences within each pair and c to the first
pair's sum. On |a|+|b| < 1 there is a unique height c = h(a,b). It is
1-Lipschitz for the maximum norm. Its line restrictions have second
derivatives of both signs at every point.

[BalancedTaxicab](Max/Hypotheses/Electrostatics/BalancedTaxicab.lean)
uses normalized reciprocal squares of (1,12,9,10). Reflection cancels
the mixed curvature term between two evaluations. Every fixed nonzero
direction has negative curvature somewhere and positive curvature
elsewhere. In particular, convexity along the first axis fails.

[BalancedMaximum](Max/Hypotheses/Electrostatics/BalancedMaximum.lean)
rules out local maxima of q(a,b) = Q(a,b,h(a,b)) for strictly convex Q.
Two chord midpoints bracket the graph point on one vertical line.
[BalancedSection](Max/Hypotheses/Electrostatics/BalancedSection.lean)
proves that if the ambient sublevel is compact and projects into the
open diamond, every component of the planar section's complement is
unbounded. This also holds at singular levels.

[LevelBarrier](Max/Hypotheses/Electrostatics/LevelBarrier.lean) separates
components for both the spherical caps and the rectangles in
[BalancedBoxes](Max/Hypotheses/Electrostatics/BalancedBoxes.lean).
Each closed rectangle must lie inside the open diamond |a|+|b| < 1.
For continuous Q, the restricted value q must be below the window at
an interior witness and strictly above it on all four edges. With
pairwise disjoint interiors, the number of boxes bounds the component
count from below for every level and sublevel in the window.
[BalancedBoxExample](Max/Hypotheses/Electrostatics/BalancedBoxExample.lean)
checks one box at heights 99/100 through 101/100. Counting regular
loops on the original sphere also requires the projective transfer and
transversality. The balanced four-loop ceiling remains open.

[BalancedCertificate](Max/Hypotheses/Electrostatics/BalancedCertificate.lean)
combines a triangular rational quadratic form, strict four-facet
containment, height bisection and complete edge subdivision. Acceptance
gives a lower bound on the level component count and excludes bounded
holes in the sublevel. In the tilted example, one split and four height
steps suffice. Both smaller budgets are inconclusive.
[FacetCapture](Max/Hypotheses/Electrostatics/FacetCapture.lean) proves
the Rust clearance comparison for every word input. Its geometric use
requires a proof that the signed offset and squared radius encode the
specified plane. Subdivision remains an offline Lean computation with
exponential worst-case work in the requested depth.

[BalancedFiber](Max/Hypotheses/Electrostatics/BalancedFiber.lean)
bounds every level of a positive definite pair block on
`(s^(-2/3), (1-s)^(-2/3))`, 0 < s < 1, with arbitrary affine terms.
There are at most four distinct roots. Three sublevel samples cannot
have two intervening strict gaps, even at tangencies.
[PairBlockCapture](Max/Hypotheses/Electrostatics/PairBlockCapture.lean)
identifies the extracted `is_pd_2x2_i64` test with this hypothesis when
the entries share a positive unit. The caller must supply the chart
coefficients. Fiber counts alone give no global component ceiling.

Run `merci capture check pair-block --repo-root ..` and `cargo test --locked -p max-arith quadratic`.
Build with `lake build Max.Hypotheses.Electrostatics.PairBlockCapture`.

Run `merci capture check facet --repo-root ..` and `cargo test --locked -p max-arith facet`.
Build with `lake build Max.Hypotheses.Electrostatics.BalancedCertificate Max.Hypotheses.Electrostatics.BalancedSection Max.Hypotheses.Electrostatics.BalancedTaxicab Max.Hypotheses.Electrostatics.BalancedBoxExample Max.Hypotheses.Electrostatics.FourCapsPhysical`.

### An incidence test for any number of sites

[SphericalIncidence](Max/Hypotheses/Electrostatics/SphericalIncidence.lean)
applies to distinct cospherical sites with nonzero real charges. If wᵢ/wⱼ
takes infinitely many values at exceptional points, four sites including
j have affine span missing i. In three dimensions these four lie in a
plane. With full affine span, **one site on no coplanar quartet suffices
for finiteness**. The remaining sites may have arbitrary coplanarities.

[PlaneGradient](Max/Hypotheses/Electrostatics/PlaneGradient.lean)
multiplies the gradient equation by the square of the numerator root.
The normalized test vanishes in the limit on the surviving sites and
at j, even if the denominator root tends to zero. It stays nonzero at
i, excluding i from their affine span. The limiting nonzero relation
has at least four surviving sites.

Build with `lake build Max.Hypotheses.Electrostatics.SphericalIncidence`.

### Eight spherical sites with a restricted plane arrangement

Assume distinct spanning sites in dimension three, a common sphere and
nonzero charges. [ChargedSection](Max/Hypotheses/Electrostatics/ChargedSection.lean)
sharpens the quartet test. If wᵢ/wⱼ takes infinitely many values at
exceptional points, a full plane section through j must miss i. At least four sites lie on the plane and at
least two lie outside. There must be a complex affine relation w supported
exactly on the section and choices of cube roots of qₖ²wₖ summing to zero.
This is a necessary charge test. It does not supply physical points.

Suppose one site belongs to at most one section passing this test.
[SectionCover](Max/Hypotheses/Electrostatics/SectionCover.lean) then
covers all field zeros by finitely many whole exceptional lines and
circles plus finitely many points. For infinitely many exceptional
points the site must lie in a section. Ratios to it from two other
sites in that section have finite images. Each infinite joint fiber
lies on a line or circle, and the profile tests fill that shape.
Two distinct full sections share at most two sites, so m possible
sections suffice for this result whenever m(m−1) is below the site count.

At eight sites under the same restriction,
[EightSections](Max/Hypotheses/Electrostatics/EightSections.lean)
proves `eight_section_iff`. Infinitude is equivalent to complementary
sections of four admitting two exceptional samples x,y with dᵢ(y)/dᵢ(x)
constant within each quartet and different across them. Freeze the
first quartet's ratios on an infinite subset. The separating section
constructed through an outsider **while preserving these linear
constraints** must be the complement. Other sections can overlap it.
[TwoSample](Max/Hypotheses/Electrostatics/TwoSample.lean) proves
sufficiency of two distinct scales on any spherical support by lifting
the segment between folded samples. The necessity argument leaves open
arrangements with at least two admissible sections through every site.

Build with `lake build Max.Hypotheses.Electrostatics.SectionCover`.

### A two-dimensional weight span forces a line or circle

[PencilSections](Max/Hypotheses/Electrostatics/PencilSections.lean)
proves `pencil_sections` for at least seven distinct spanning sites on a
sphere in dimension three with nonzero charges. Take any infinite subset
of exceptional points whose physical weights span at most two real
dimensions. The subset lies on a single line or circle consisting entirely
of exceptional points. Two complementary charge-compatible sections
admit two samples with different distance scales. At eight sites each
section must have size four, even with dense plane incidences.

In the complexified span each coordinate kernel is a line. For each site,
a boundary support misses it. Two distinct such supports cover all sites.
A third would put every site in a pairwise intersection, but three
intersections account for at most six sites on a sphere. The two supports
are therefore complementary. Ratios within each block are fixed on the
original subset. Two such ratios with a common denominator determine the
line or circle.

Build with `lake build Max.Hypotheses.Electrostatics.PencilSections`.

### Four-site contact profiles

[QuartetMoments](Max/Hypotheses/Electrostatics/QuartetMoments.lean)
proves that degrees zero through three detect cancellation at each
distinct profile value over any integral domain. Three moments would
accept weights (−1,3,−3,1) at (0,1,2,3). The cubic gives six.

The Rust `verify_quartet` groups four signed 64-bit terms by exact value
and sums in 128 bits. [QuartetCapture](Max/Hypotheses/Electrostatics/QuartetCapture.lean)
proves the captured verdict for every input, including priority for zero
weights. After centering at any label, success gives the zero profile or
two pairs with opposite weights. Centering is only needed in the proof.

[QuartetPropagation](Max/Hypotheses/Electrostatics/QuartetPropagation.lean)
takes the coefficient equations and restricted duality of a two-quartet
contact as hypotheses. The fourth moment on the left kills the extra
term at order nine on the right. For two nonzero anchored profiles,
the order-seven equation forces both maps to preserve the grouping.
A rational family satisfies all the other ledger conditions but preserves
the grouping only when its order-seven coefficient −4t vanishes.

[QuartetContact](Max/Hypotheses/Electrostatics/QuartetContact.lean)
proves exact grouping for all sufficiently late samples of the coupled
branches with exponents −3/2 and −2/3. All weights are nonzero and the
common parameter tends to zero through eventually nonzero samples.
It assumes the ledger, anchors, order-seven equation, mass constraints
and convergence to the unit profiles.
[QuartetContraction](Max/Hypotheses/Electrostatics/QuartetContraction.lean)
controls both varying profiles and forces constancy when both vanish.
With a single zero profile, [QuartetTransverse](Max/Hypotheses/Electrostatics/QuartetTransverse.lean)
factors the discrepancy by secant slopes. The transverse factor stays
nonzero only under a nonvanishing condition, as `zero_base` illustrates.
[QuartetSingular](Max/Hypotheses/Electrostatics/QuartetSingular.lean)
recovers the other grouping from four moments of the rescaled branch.

[QuartetTransfer](Max/Hypotheses/Electrostatics/QuartetTransfer.lean)
assumes that for each varying ordered ratio there are solutions making
that ratio nonzero and arbitrarily small while simultaneously avoiding
any finite list of forbidden values for each varying ratio. It selects a
sequence for that ordered pair on which every varying ratio is injective.

For `FiniteDeletion.quartet` there are exactly eight labels. For any
three distinct labels i, j, k at least one of i/k and j/k varies.
For every varying ordered pair and every such selected sequence, assume
one can extract a full section containing the denominator and excluding
the numerator. Every full section has at least four labels, and distinct
full sections intersect in at most two. Then some extracted section has
exactly four labels and retains its witnessing sequence.

[QuartetTransferPhysical](Max/Hypotheses/Electrostatics/QuartetTransferPhysical.lean)
uses the two grouped tails, simultaneous avoidance and exact weight
charts with nonzero coordinates. For distinct sites, nonzero charges and
an infinite pole-free set in three dimensions contained in no line or
circle, `physical_transfer` gives two coplanar quartets and a unique
matching with constant physical weight ratios. The missing block uses U.
The surviving weights use Y(U). Copying frozen equations into the lift
also identifies the values of the complex ratios with the real ones.
The complex lift, finite deletion, extraction, coefficient equations
and the charge cancellation law still need derivations.

[QuartetGeometry](Max/Hypotheses/Electrostatics/QuartetGeometry.lean)
starts with physical pairs whose distance ratios are constant on an
infinite set in three dimensions contained in no line or circle.
One pair determines a common reflection or inversion for all of them.
The proof needs neither equilibrium nor a rank or support-sphere condition.
Any two such pairs are coplanar, and `FixedRatio.six_sites` tests three
pairs using only squared distances between sites.
[QuartetGeometryExamples](Max/Hypotheses/Electrostatics/QuartetGeometryExamples.lean)
verifies a reflected example. On an infinite line, `line_failure` violates
a two-pair cross identity and `six_sites_failure` violates the three-pair
identity, both with unit sites.
[QuartetInversion](Max/Hypotheses/Electrostatics/QuartetInversion.lean)
checks the inversion branch on the entire unit sphere. Sites at radii
1/2 and 2 on the same ray give squared distance ratio four.

Build with `lake build Max.Hypotheses.Electrostatics.QuartetGeometryExamples Max.Hypotheses.Electrostatics.QuartetInversion Max.Hypotheses.Electrostatics.QuartetTransferPhysical`.

Run `merci capture check quartet --repo-root ..` and
`lake build Max.Hypotheses.Electrostatics.QuartetCapture Max.Hypotheses.Electrostatics.QuartetContact`.

### Seven sites on a sphere

[SevenSphere](Max/Hypotheses/Electrostatics/SevenSphere.lean) proves
`seven_cospherical_finite`. Seven distinct sites of full affine span on
a sphere in dimension three, with any fixed nonzero real charges, have
only finitely many exceptional points. This resolves the cospherical
case left open. It requires no smoothness of the physical set.

The key is to force a projective line without assuming the weight curve
fills a plane. In the three-dimensional relation space, two disjoint
proportional pairs would permit four coordinates to vanish together.
Choose a coordinate without a partner and approach its zero. The gradient
test forces exactly three vanishing coordinates.
[SevenTriple](Max/Hypotheses/Electrostatics/SevenTriple.lean) normalizes
a local affine chart using the limiting weight vector. In that chart
[SevenBoundary](Max/Hypotheses/Electrostatics/SevenBoundary.lean)
compares analytic orders in a cube root h of a vanishing weight. A
nonconstant slope would require 3m = 5 + 6n for nonnegative integers m,n.
Thus a ratio is eventually fixed along the sequence.
[SevenPlane](Max/Hypotheses/Electrostatics/SevenPlane.lean) keeps a
different ratio varying inside the resulting proper subspace, which
`SevenSystem.no_line` excludes.

Build with `lake build Max.Hypotheses.Electrostatics.SevenSphere`.

### Seven sites at zero potential

[SevenZero](Max/Hypotheses/Electrostatics/SevenZero.lean) proves
`seven_zero_finite` for arbitrary distinct spanning sites in dimension
three with nonzero charges. Only finitely many exceptional points can
have zero potential. The proof above covers dimension three of W. In
lower dimension, the proportional triple fixes two distance ratios.
[TripleLocus](Max/Hypotheses/Electrostatics/TripleLocus.lean) confines
any infinite such set to a line or circle. Either requires eight sites.

[SevenArc](Max/Hypotheses/Electrostatics/SevenArc.lean) differentiates
the potential along a differentiable arc of equilibria on an open
interval. The field equation makes it constant. Under the seven-site
hypotheses, a nonconstant exceptional arc must therefore have nonzero
potential. Stationary points of the parametrization are allowed.
The seven-site Kelvin example shows why the potential restriction in
the finiteness theorem is essential.

Build with `lake build Max.Hypotheses.Electrostatics.SevenArc`.

[SevenRank](Max/Hypotheses/Electrostatics/SevenRank.lean) proves
`seven_weight_span`. Under the same seven-site hypotheses every infinite
subset of exceptional points spans the full three-dimensional kernel
of the affine moment map in weight space. A proper subspace would have
only finitely many points at nonzero potential by `WeightRank`, and
only finitely many at zero by `SevenZero`.

Build with `lake build Max.Hypotheses.Electrostatics.SevenRank`.

### Curve controls

[CurveDerivative](Max/Hypotheses/Electrostatics/CurveDerivative.lean)
differentiates the field along any differentiable arc of equilibria at
fixed charges. The Jacobian kills the tangent. For every accepted mirror
certificate this rules out a nondegenerate spatial zero along the regular
arc. For the six-site example its kernel at the origin is exactly the
line spanned by (4,1,0).

[CircleSites](Max/Hypotheses/Electrostatics/CircleSites.lean) gives the
whole horizontal unit circle at two different potentials. Take the four
sites (1,±1,±1) and their unit inverses. For each outer site (1,u,t) put
charge √3 t there and −t at its inverse. The potential on the circle is
zero. Add charges 2√2, −2, 2√2 at axial heights −1, 0, 1. Every point on
the same circle remains exceptional and the potential becomes two.
Both configurations have distinct spanning sites and nonzero charges.
The [circle chart example](Max/Hypotheses/Electrostatics/CircleChartExample.lean)
identifies this locus with a circle in the classification below.

Build from `proofs/` with

```sh
lake build Max.Hypotheses.Electrostatics.CurveDerivative Max.Hypotheses.Electrostatics.CircleSites Max.Hypotheses.Electrostatics.PlanarSquare
```

### Fourth moments on exceptional arcs

[CurveJet](Max/Hypotheses/Electrostatics/CurveJet.lean) uses only two
derivatives along the arc. Weight the logarithmic distance rates d′/d
by the signed potential contributions q/d. The first three moments vanish.
At nonpositive potential with nonzero charges and at most three negative
sites, [the fourth is nonnegative](Max/Hypotheses/Electrostatics/CurveJetSign.lean).

In finite dimension at least three, assume full affine span and exclude
a sphere containing the observation point and all sites. Under the same
charge and potential conditions the [field Jacobian](Max/Hypotheses/Electrostatics/CurveJetForm.lean)
takes both signs as a quadratic form, even at an isolated exceptional
point. Along a regular arc the [fourth moment vanishes](Max/Hypotheses/Electrostatics/CurveJetRigidity.lean)
exactly when the second derivative of the weight vector is a linear
combination of the weight vector and its first derivative.

[CurveJetControl](Max/Hypotheses/Electrostatics/CurveJetControl.lean)
tests the span assumption with coincident pairs of opposite charges at
three collinear positions. The fourth moment and Jacobian vanish, yet
the three weight derivatives of orders zero through two are independent.
This example uses the indexed-family setting where sites can coincide.

Build with `lake build Max.Hypotheses.Electrostatics.CurveJetControl`.

### Critical values and nonzero levels

[CriticalValues](Max/Hypotheses/Electrostatics/CriticalValues.lean)
proves `finite_critical_values` for any finite family of signed charges
in a real inner product space. The potential takes only finitely many
values at pole-free field zeros, including ordinary equilibria outside
the exceptional set. This counts values, not points.

A sequence of distinct values gives a hyperreal transcendental over
the reals. [CriticalDerivation](Max/Hypotheses/Electrostatics/CriticalDerivation.lean)
lifts an infinitesimal translation of a transcendence basis to a
derivation sending this element to one. Differentiating the distance
equations and applying field balance makes the derivative of the
summed potential vanish. To cover infinite dimensions,
one extra coordinate records the norm perpendicular to the site span.

[WeightRank](Max/Hypotheses/Electrostatics/WeightRank.lean) assumes
the exceptional weights under consideration lie in a linear space
of dimension at most two.
The potential is the second moment, so each nonzero level cuts out
at most an affine line. For a spanning support with nonzero charges
there are only finitely many such points in total. At most d + 3 sites
in dimension d guarantee the rank hypothesis for the full set.

Build with `lake build Max.Hypotheses.Electrostatics.WeightRank`.

### Affine lines of physical weights

[WeightLine](Max/Hypotheses/Electrostatics/WeightLine.lean) proves
`finite_weight_line`. For nonzero charges on a spanning support, any
affine line in the space of actual inverse-cube weights has finitely
many pole-free realizations. This requires neither the field equation
nor an arc. Projective lines of weights are a different question.

Suppose there are infinitely many realizations. Full span recovers
both the point and its squared norm by an affine map of squared
distances. Group the coordinates by relative slope k
at a realized parameter. Each group contributes a multiple of the
reciprocal cube root of (1 + kt)². In the norm identity the diagonal
coefficient for k ≠ 0 is a real squared norm. The quadratic radical
test in `DistanceProfiles` forces every such coefficient to vanish,
leaving a constant point.

Build with `lake build Max.Hypotheses.Electrostatics.WeightLine`.

### Arbitrary lines and distance profiles

[DistanceProfiles](Max/Hypotheses/Electrostatics/DistanceProfiles.lean)
proves independence of inverse radical powers on infinite samples by
integrality over the polynomial ring. Sampled radicals must be nonzero.
The pairwise coprime polynomials may have repeated roots and at most one
may be constant. [ProfileCancellation](Max/Hypotheses/Electrostatics/ProfileCancellation.lean)
applies this to charts whose squared distances have a common denominator
and monic quadratic numerators after positive site rescaling. Infinitely
many exceptional samples force affine cancellation separately in each
group of matching quadratics. For distinct sites with nonzero charges
the converse holds everywhere, including pole exclusion.

[LineProfiles](Max/Hypotheses/Electrostatics/LineProfiles.lean) groups
sites by height and squared distance from a chosen origin on any line.
An infinite intersection forces the whole line to be exceptional at zero
potential. The [second moment bound](Max/Hypotheses/Electrostatics/AffineLayer.lean)
requires four sites per group. Full affine span requires at least two
groups. With eight sites the two groups share a sphere centered on the line.

Build with `lake build Max.Hypotheses.Electrostatics.LineProfiles Max.Hypotheses.Electrostatics.LayerSize`.

[CircleProfiles](Max/Hypotheses/Electrostatics/CircleProfiles.lean)
chooses any exceptional sample as the omitted point of a
[rational chart](Max/Hypotheses/Electrostatics/CircleChart.lean).
The site scales are the distances to that point. For distinct sites with
nonzero charges, infinitely many exceptional points on the circle force
the whole circle to be exceptional.
For distinct spanning sites with nonzero charges there must be two
independent projected directions, each costing four sites. With fewer
than eleven sites all sites share a sphere. Thus even one exceptional
point of nonzero potential anywhere requires eleven sites. The two
unit-circle examples above attain both bounds.

Build with `lake build Max.Hypotheses.Electrostatics.CircleProfiles Max.Hypotheses.Electrostatics.CircleChartExample`.

### Finite tests along a diameter

Place at least two distinct sites with nonzero charges on a sphere of
radius `R > 0` centered at the origin. Fix a unit vector `e` and group sites
by height `h = ⟨e,pᵢ⟩`. Let `k` count distinct heights. Along the line
`t e` exactly one of the following holds.

* At each height, both the net charge and the vector sum `∑ qᵢ pᵢ` vanish.
  Every point on the line is exceptional. Each height has at least two
  positive and two negative charges, so the configuration needs at least
  `4k` sites. Full affine span forces at least eight. The cube attains eight.
* Some height fails one of those tests. The closed diameter has at most
  `k − 1` exceptional points. Inversion takes every exterior point of this
  kind back inside, giving at most `2(k − 1)` on the whole line.
  The five-vertex example attains this bound at `k = 2`.

Thus `k` distinct exceptional samples on the closed diameter certify the
entire line (`Diameter.Shell.balanced_of_samples`). After grouping,
the scalar and vector equations use the same columns
`(R² + t² − 2ht)^b`, with `b = −3/2`. For any negative real exponent,
`Diameter.interpolate` divides by one column and uses Rolle's theorem
to remove that column while lowering the exponent by one. This works
at the endpoints whenever no sampled point is a pole. The line count
concerns exceptional points only and assumes a line through the center.

Build with `lake build Max.Hypotheses.Electrostatics.DiameterCount`.
The cube target also checks `Cube.two_levels_sharp` and `Cube.eight_sharp`.

### Prescribed exceptional points

The finite bound `2(k − 1)` is sharp for every `k ≥ 1`, with just two
sites per height. On the unit sphere choose any k distinct site heights
strictly between the poles. At each height put opposite charges at the
ends of a horizontal chord through the axis. Their net charge cancels,
leaving one horizontal field component to control.

Prescribe any `k − 1` distinct sample heights in `(0,1)`. The homogeneous
system for that component has more unknowns than rows. Deleting any
column gives a nonsingular interpolation matrix, so every nonzero
solution uses every pair. `Chords.Layout.exact_set` gives precisely
the prescribed heights and their reciprocals on the axis.
`Chords.sharp` supplies an explicit grid for every k. The charge
strengths are existential. The construction is planar and counts
exceptional points on the axis only.

Build with `lake build Max.Hypotheses.Electrostatics.DiameterSharp`.

### Mirrored positive charges

Take a nonempty finite collection of positive equatorial charges, all
away from the origin. Their charge-weighted positions must sum to zero
separately at each radius. Add a nonempty finite family of axial pairs
at heights `±aᵢ` with `aᵢ > 0` and the same positive charge `mᵢ` at both
poles of each pair. The origin is an equilibrium.
After division by height, the field along the positive axis strictly
decreases between poles. There is exactly one axial equilibrium in each
gap between consecutive distinct positive heights and none beyond the
last. Between zero and the first positive height there is one exactly when

```text
∑ 4 mᵢ / aᵢ³ < ∑ qⱼ / ‖pⱼ‖³
```

where the right sum runs over the equator. At equality the extra pair
is absent. `Cloud.equilibrium_iff` relates the scalar calculation to
the whole field, including pole exclusion. These counts cover the axis
only. They give no upper bound on the off-axis equilibria that matter
in the [five-charge counterexample](https://arxiv.org/abs/2607.27197).

For every `0 < δ ≤ 1/1000`, place half charges at opposite unit equatorial
points, charges `δ⁴` at `±δ` and charges `9/5` at `±2`. Reducing just the
charge at `−2` by `δ` changes the count in `(δ, 2)` from one to at least
three (`Asymmetry.matched` and `Asymmetry.three_in_one_gap`). All six
sites are distinct and the charges stay positive. The geometry changes
with δ, so this rules out a uniform tolerance over the family.

Build with `lake build Max.Hypotheses.Electrostatics.SymmetryAsymmetry`.

### Arbitrarily many roots in one gap

Fix any `n ≥ 0` and `0 < d ≤ 1/2`. The construction in
`Symmetry.Shells.Layout` uses `2n + 6` distinct sites in a plane.
With `M = 256(n+1)`, set `rₖ = (d/100) M^(−2k)` and `a = rₙ₊₁`.
At each radius `r₀,…,rₙ`, put a charge `8d rₖ²` at each end of an
equatorial diameter. Put charges `d a²` at heights `±a` and unit charges
at `±1`. The open axial gap `(a,1)` contains exactly one axial equilibrium.

Reduce the charge at `−1` by `d`, keeping all charges positive and all
sites fixed. Each radius produces opposite field signs at `rₖ/M` and
`rₖ`. Clearing the pole factors supplies two endpoint signs, and
`Layout.combined` gives at least `2n + 3` distinct equilibria in that
same gap. Thus even an arbitrarily small imbalance can defeat any
constant bound per gap across configurations. The scale separation
grows with n.

### Regular equilibria after changing one charge

Fix that same layout and reduce the strength at −1 by u. The
[sign argument](Max/Hypotheses/Electrostatics/SymmetryShells.lean)
gives the same lower bound for **every** d/2 ≤ u ≤ d. The
[spatial derivative](Max/Hypotheses/Electrostatics/CoulombDerivative.lean)
holds the charges fixed. It is
[diagonal on this gap](Max/Hypotheses/Electrostatics/CoulombShells.lean).
The [matched equilibrium](Max/Hypotheses/Electrostatics/CoulombMatched.lean)
lies above twice the largest shell radius and has invertible derivative.

At a root, the field equation determines u. Substitute that value in
each of the three fixed-strength derivative entries.
[Clearing the poles](Max/Hypotheses/Electrostatics/AxialRegular.lean)
extends each obstruction analytically across the closed gap, with a
nonzero value at the outer pole. Compactness leaves finitely many bad
heights and hence finitely many exceptional decrements.
[Layout.select](Max/Hypotheses/Electrostatics/CoulombProliferation.lean)
selects a rational decrement in any open subinterval of [d/2,d].
Every axial equilibrium in the gap is then nondegenerate in three
dimensions. The proof leaves the exact count, regularity at the
specific decrement d, and equilibria outside the gap open.

The [four-site controls](Max/Hypotheses/Electrostatics/CoulombControls.lean)
realize a cubic sign change with singular axial derivative and a simple
axial zero with singular transverse derivative, both with positive strengths.

Build with `lake build Max.Hypotheses.Electrostatics.CoulombProliferation Max.Hypotheses.Electrostatics.CoulombControls`.

### Checking one axial bracket

[AxialBracket::verify](../crates/max-arith/src/axial.rs) scans borrowed
cells in coordinate order. Coordinates use one integer grid, and the
field and Jacobian use their own positive units. A rising crossing
requires signs (−,+,+) for the three diagonal entries and a falling
crossing requires (+,+,−). Neither zero nor a reversed interval
establishes a strict sign. The first failure identifies the cover,
endpoint signs, or Jacobian signs. The check uses constant extra space.

The [captured loop](Max/Generated/AxialSource.lean)
[decides](Max/Hypotheses/Electrostatics/AxialCapture.lean) exact coverage
and these signs on every input. Given inclusion of the true endpoint
values and the three entries throughout each cell in the supplied
enclosures, and containment in the open gap,
[certified](Max/Hypotheses/Electrostatics/AxialBracket.lean) proves
one axial equilibrium in the bracket, with invertible full derivative.
The caller must establish those inclusions for the same layout and
decrement. The check alone cannot establish the enclosures, count
roots elsewhere, or certify a three-dimensional box.

In the Rust test `uniform_two_shell_rise`, the grid is r₁·2⁻⁵,
the field unit is d·2⁻⁴⁸ and the Jacobian unit is (d/r₁)·2⁻⁴⁸.
Here d = 1/4, r₁ = (d/100)/512², and 19/80 ≤ u ≤ 101/400.

Run `merci capture check axial` and `cargo test --locked -p max-arith axial`
from the root and `lake build Max.Hypotheses.Electrostatics.AxialBracket`
from `proofs/`.

### One harmonic polynomial with many regular critical points

The [adjacent-plane model](Max/Hypotheses/Electrostatics/HarmonicJet.lean)
adds the real parts of α(x+iy)ᵖ and α(y+iz)ᑫ for α = exp(iπ/4).
For adjacent p,q ≥ 2, the [slope labels](Max/Hypotheses/Electrostatics/HarmonicJetAngles.lean)
give a [grid](Max/Hypotheses/Electrostatics/HarmonicJetGrid.lean) of
(p−1)(q−1) distinct nonzero critical points. The
[determinant identity](Max/Hypotheses/Electrostatics/HarmonicJetBasic.lean)
and [spatial derivatives](Max/Hypotheses/Electrostatics/HarmonicJetDeriv.lean)
give invertible Hessians there. The [controls](Max/Hypotheses/Electrostatics/HarmonicJetExamples.lean)
show why adjacent degrees matter. Degrees (2,2) give a line of singular points.
At (3,5), one label gives two distinct nonzero critical points and another
gives none.

For each D ≥ 3 use degrees 2 through D, alternating the
[coordinate planes](Max/Hypotheses/Electrostatics/HarmonicJetTerm.lean)
with coefficient t raised to the power binom(D−ℓ,2) at degree ℓ.
On spatial scale t^(D−d), normalizing the gradient leaves degrees d−1
and d at weight one. Every other term vanishes at t = 0.
[Implicit continuation and scale separation](Max/Hypotheses/Electrostatics/JetPersistence.lean)
keep the roots from all stages distinct at a single parameter.

[HarmonicJet.nested_roots](Max/Hypotheses/Electrostatics/NestedJet.lean)
proves that for all sufficiently small positive t the same harmonic
polynomial has at least [D(D−1)(D−2)/3](Max/Hypotheses/Electrostatics/HarmonicJetCount.lean)
nonzero critical points with invertible Hessians. It counts negative
determinants among the selected points. They outnumber positive ones
by D−1 for odd D and by zero for even D. In the same module,
`HarmonicJet.signed_roots` proves that each point retains its
[model determinant sign](Max/Hypotheses/Electrostatics/HarmonicJetSign.lean).
The [physical index refinement](Max/Hypotheses/Electrostatics/HarmonicJetIndex.lean)
assumes retention of the selected negative count and the global index
balance. Both follow for the positive spherical examples in
[PolyMax.Realization](Max/Hypotheses/PolyMax/Realization.lean).

Build with `lake build Max.Hypotheses.Electrostatics.NestedJet Max.Hypotheses.Electrostatics.HarmonicJetExamples`.

For the fixed-node route, [MomentFrame](Max/Hypotheses/Electrostatics/HarmonicMoments.lean)
takes positive normalized weights and centered columns with identity
weighted Gram matrix. The explicit correction matches all requested
moments, preserves total mass and uniquely minimizes the sum of squared
weight changes divided by the original weights. A squared row bound
keeps each weight between half and three halves of its original value.
The four-node example rules out testing each target coordinate in
isolation. All three coordinates equal to 1/2 violate a supporting plane,
so no nonnegative normalized solution exists. The proofs work over
ordered fields, including the rationals and the reals.

Build with `lake build Max.Hypotheses.Electrostatics.HarmonicMoments`.

### Spherical sampling and moment-preserving variations

[SpherePolynomial](Max/Hypotheses/Electrostatics/SpherePolynomial.lean)
uses products of affine functions to encode a degree bound. On the
two-sphere, [SphereDimension](Max/Hypotheses/Electrostatics/SphereDimension.lean)
reduces the last exponent to at most one.
[SphereLattice](Max/Hypotheses/Electrostatics/SphereLattice.lean) and
[SphereSampling](Max/Hypotheses/Electrostatics/SphereSampling.lean)
give a triangular interpolation proof that degree n needs exactly
(n+1)² nodes. All nodes in this example have positive first coordinate,
so no positive weights on them can cancel the first moment.

[SphereObstruction](Max/Hypotheses/Electrostatics/SphereObstruction.lean)
pairs the two halves of a great circle. A squared affine numerator would
force a polynomial of degree at most two to be divisible by a cubic.
[MomentResponse](Max/Hypotheses/Electrostatics/MomentResponse.lean)
transfers the obstruction to unit sites determining degree 2n+3 in
dimension at least two. Signed variations fixing moments through n
can prescribe the field and sum of inverse-cube weights independently
away from the center and poles. At the center, fixing the first moment
freezes the field, while fixing mass alone still allows arbitrary fields.

[PotentialResponse](Max/Hypotheses/Electrostatics/PotentialResponse.lean)
characterizes the joint potential and field image. At noncentral points
off the poles the only restriction occurs on the unit sphere, where the
potential equals twice the radial field. On a minimal degree n grid in
three dimensions, fixing moments through n leaves no variations at all.

Build with `lake build Max.Hypotheses.Electrostatics.PotentialResponse`.

### Positive spherical quadrature with prescribed sites

[SphereBalanceKernel](Max/Hypotheses/Electrostatics/SphereBalanceKernel.lean)
and [SphereBalance](Max/Hypotheses/Electrostatics/SphereBalance.lean)
put small positive weight on each mandatory node. Strict positivity
of the target moment functional puts zero in the interior of the convex
hull of evaluations restricted to its kernel. Carathéodory bounds the
number of correction nodes. Coincident nodes merge by adding weights.

[SphereBalanceArea](Max/Hypotheses/Electrostatics/SphereBalanceArea.lean)
instantiates the construction for normalized area on the two-sphere.
First moments force zero field at the center.
[SphereIsotropy](Max/Hypotheses/Electrostatics/SphereIsotropy.lean)
uses reflection and polarization to prove that degree-two exactness also
forces the full spatial derivative to vanish there.

[SpherePadding](Max/Hypotheses/Electrostatics/SpherePadding.lean)
represents each new evaluation by signed weights on the old nodes.
Subtracting the corresponding correction preserves the moments and,
for sufficiently small additions, positivity.
[SpherePaddingArea](Max/Hypotheses/Electrostatics/SpherePaddingArea.lean)
gives distinct unit sites determining degree k and positive area weights
exact through n for every N ≥ (k+1)²+(n+1)² when n ≤ k. For k = 2D+3
and n = 2D this suffices for the Gram products through D, with 689 sites
at D = 8. The proof gives a sufficient size and no numerical weights.

Build with `lake build Max.Hypotheses.Electrostatics.SphereIsotropy Max.Hypotheses.Electrostatics.SpherePaddingArea`.

### Degenerate limits of one-charge changes

[ChargeBoundary](Max/Hypotheses/Electrostatics/ChargeBoundary.lean)
proves that a change in total count along a positive one-charge segment
on distinct fixed sites forces a degenerate zero. For normalized starts
and fractional decrements tending to zero that each change the count,
a subsequence approaches
a configuration with a degenerate zero or a disappearing site where the
remaining field vanishes. The changed label may vary.

At a degenerate zero with nonnegative charges and positive total weight,
each site's share of the inverse-cube weight is at most 2/3. For sites on a sphere of radius R the collision alternative
is impossible. With separation d from the other sites a degenerate zero
for positive charges has distance at least d²/(6R) from that site for R > 0.

[ChargeBoundaryExamples](Max/Hypotheses/Electrostatics/ChargeBoundaryExamples.lean)
gives four fixed sites with a singular zero approaching a disappearing site
whose share tends to 2/3. At the limit the only residual balance lies at
an excluded label. This proves sharpness and realizes a singular collision.
It leaves the total count change for this family undecided.

Build with `lake build Max.Hypotheses.Electrostatics.ChargeBoundaryExamples`.

### One-charge stability and endpoint comparison

[ExteriorStability](Max/Hypotheses/Electrostatics/ExteriorStability.lean)
indexes every nearby zero in a compact region by a unique base zero.
It uses joint continuity at the base slice and locally unique branches
through interior zeros. Joint C¹ regularity at the zeros with bijective
spatial derivative suffices. The [counterexample](Max/Hypotheses/Electrostatics/ExteriorStabilityExamples.lean)
min(x, |x−t|) on [−1,1] preserves the regular zero at zero for every t
and acquires another zero at each small positive t.

For distinct sites and positive strengths,
[PositiveLocalization](Max/Hypotheses/Electrostatics/PositiveLocalization.lean)
traps all nearby equilibria inside one compact pole-free region. They
lie in the convex hull. Near each pole the other field terms stay bounded
while the pole term diverges. [PositiveStability](Max/Hypotheses/Electrostatics/PositiveStability.lean)
proves local constancy of the total count at a Morse configuration.
On a closed exterior it suffices that all exterior equilibria are regular
and none lie on the boundary.

[OneCharge](Max/Hypotheses/Electrostatics/OneCharge.lean) proves
`no_jump` even for varying starting strengths near a positive Morse limit,
uniformly over the changed label. For a possibly singular limit,
`assemble` gives a conditional global comparison for every sufficiently small
prescribed fractional decrement. Assume a stable exterior as above, nearby
normalized positive weights with R selected regular interior roots and at
most L interior roots, all regular, after decrementing the limit. The proof obtains
two positive Morse endpoints with C(initial) + L ≥ C(decremented) + R.
When R > L the decrement removes at least R−L equilibria from the total.
Only the initial weights are normalized. The same one-label decrement
applies after the last perturbation. Constructing the prescribed leading
jet and establishing the two cluster bounds remain open.

[ParameterChart](Max/Hypotheses/Electrostatics/ParameterChart.lean) and
[ParameterRegularity](Max/Hypotheses/Electrostatics/ParameterRegularity.lean)
prove a finite-dimensional parameter theorem for C¹ families with equal
spatial and target dimension. Surjectivity of the full derivative at
admissible zeros makes all such zeros regular for almost every parameter.
Kernel coordinates give local charts. The equal-dimensional critical
value theorem and a countable subcover suffice.

[MomentRegularity](Max/Hypotheses/Electrostatics/MomentRegularity.lean)
applies this to two different perturbations. For unit sites determining
degree 2n+3 in dimension at least two, arbitrarily small changes that fix
moments through n make every noncentral equilibrium regular.
For the final perturbation, only mass is
fixed. At a zero, a charge variation can cancel the anisotropic part of
the spatial derivative. Subtracting a multiple of the current strengths
restores mass without affecting the field there. The remaining scalar is
positive for positive charges. Thus `normalized_morse` supplies density
for any finite nonempty support, including sites in a proper affine subspace.

Build with `lake build Max.Hypotheses.Electrostatics.OneCharge Max.Hypotheses.Electrostatics.ExteriorStabilityExamples`.

### Harmonic cancellation on two radii

[TwoShellPolynomial](Max/Hypotheses/Electrostatics/TwoShellPolynomial.lean)
defines real polynomial evaluation and the formal Laplacian on coefficient
triples. [TwoShellSites](Max/Hypotheses/Electrostatics/TwoShellSites.lean)
puts total mass α on the six axes and the rest on twelve signed coordinate
pairs of squared radius t. [TwoShellMoments](Max/Hypotheses/Electrostatics/TwoShellMoments.lean)
factors the error through the Laplacian up to degree seven under two
moment constraints. [TwoShell](Max/Hypotheses/Electrostatics/TwoShell.lean)
proves necessity with quartic and sextic tests. The unique positive
parameters are α = 1/170 and t = 2/13. The 18 distinct sites fail at
degree eight. With α = 1/17 and t = 1/2 even degree five passes, but
degree six fails.

[OctahedralCapture](Max/Hypotheses/Electrostatics/OctahedralCapture.lean)
proves the entire extracted `verify_octahedral` verdict on four unsigned
32-bit words, including invalid inputs. For total masses A and B and
t = n/d, check 4Ad² = Bn² first. Positivity then reduces the sextic to
13n = 2d. Every intermediate fits 128 bits. `accepts_iff` relates success
to admissibility and exactness for all degree-at-most-seven harmonic
polynomials on these orbits.

Build with `lake build Max.Hypotheses.Electrostatics.OctahedralCapture`.
Run `merci capture check octahedral --repo-root ..` and
`cargo test --locked -p max-arith octahedral`.

### Signed support and positive representation

[HarmonicSupport](Max/Hypotheses/Electrostatics/HarmonicSupport.lean)
proves that exact harmonic evaluation through degree D needs at least D+1
distinct active nonzero sites if the total weight at zero differs from one.
Merge repeated sites and remove cancellations first. A complex null
projection constructs a real harmonic polynomial vanishing at every such
site with value one at zero. The single unit atom at zero works at every
degree. No positivity or restriction on the other radii is needed.

For the moments a, b, c, d of x⁴y², x²y⁴, z⁶, x²y²z²,
[Motzkin](Max/Hypotheses/Electrostatics/Motzkin.lean) proves d³ ≤ abc
for any positive measure with those moments. [MotzkinCapture](Max/Hypotheses/Electrostatics/MotzkinCapture.lean)
proves the extracted `MotzkinMoments::test` verdict for four unsigned
32-bit words in a common positive unit. A strict violation excludes a
measure. Equality and the reverse inequality are inconclusive.

[MotzkinGram](Max/Hypotheses/Electrostatics/MotzkinGram.lean) factors a
normalized sphere moment matrix into parity blocks and proves rank 13.
[MotzkinGramPolynomial](Max/Hypotheses/Electrostatics/MotzkinGramPolynomial.lean)
uses the sphere relation to cover all polynomials through degree three.
[MotzkinResidual](Max/Hypotheses/Electrostatics/MotzkinResidual.lean)
proves positivity on their squares together with nonrepresentation.
The extracted test excludes just four entries, (2, 2, 1, 2) in units of
1/1017.

[PoissonFiftyAtoms](Max/Hypotheses/Electrostatics/PoissonFiftyAtoms.lean)
checks 50 distinct unit directions with positive weights of sum one.
[PoissonFiftyIntegral](Max/Hypotheses/Electrostatics/PoissonFiftyIntegral.lean)
identifies the reference moments with probability area. For each
monomial through degree six, [PoissonFifty](Max/Hypotheses/Electrostatics/PoissonFifty.lean)
extends the boundary data harmonically before evaluating at the
half-radius nodes. If A is the area Gram matrix and G the mixture,
1001 A − 1000 G is exactly the rank-13 matrix above.
[PoissonSpectrum](Max/Hypotheses/Electrostatics/PoissonSpectrum.lean)
proves A positive definite, identifies 1001/1000 as the greatest
generalized eigenvalue of G relative to A, computes its eigenspace
dimension three and excludes any positive representing measure for
the normalized residual.

Build with `lake build Max.Hypotheses.Electrostatics.HarmonicSupport Max.Hypotheses.Electrostatics.PoissonSpectrum`.
Run `merci capture check motzkin --repo-root ..` and
`cargo test --locked -p max-arith motzkin`.

### Two-radius kernel bounds

[RepresentedKernel](Max/Hypotheses/Electrostatics/RepresentedKernel.lean)
normalizes the diagonal of an orthogonal projection. Its value is
between zero and one, and its average is the dimension ratio.
[RepresentedKernelWitness](Max/Hypotheses/Electrostatics/RepresentedKernelWitness.lean)
uses two such polynomials to test the outer and inner directions together.
[RepresentedKernelRim](Max/Hypotheses/Electrostatics/RepresentedKernelRim.lean)
assumes an exact positive rule through degree 2m and a linear, normalized,
positive extension with the prescribed radial multipliers. For a nonzero
degree-j restriction vanishing at the outer sites, j ≤ m,
[KernelSupport](Max/Hypotheses/Electrostatics/KernelSupport.lean)
proves (m−j+1)² ≤ 2n max(1,4(m+1)(1−r))² with n distinct active inner
directions. It also proves that the total inner mass times
`∑ (2ℓ+1) r^(2ℓ)` over ℓ = 0,…,m is at most n. At radius one, the identity
extension gives n plus the outer evaluation rank at least (m+1)².

[KernelSphereEnergy](Max/Hypotheses/Electrostatics/KernelSphereEnergy.lean)
realizes the squared projection kernel on area-normalized spherical
restrictions. A reflection interchanges the centers in its convolution
with each lower projection. This gives harmonic layer preservation.
The retained rows give an energy bound independent of the radius.
For these estimates assume nonnegative weights and `Multipliers T r (2*m)`.
The shorter multiplier range in `Radial T r m` alone does not suffice.

[KernelSmallMass](Max/Hypotheses/Electrostatics/KernelSmallMass.lean)
proves a second criterion. For b ≤ m, let A be the sum of (2ℓ+1)/r^ℓ
over ℓ = 0,…,2b. When the outer mass times A is strictly less than one,
the active inner sites determine every degree-b restriction and number
at least (b+1)². This threshold can be exponentially small.

Build with `lake build Max.Hypotheses.Electrostatics.KernelSphereEnergy Max.Hypotheses.Electrostatics.KernelSmallMass`.

[KernelSphereCount](Max/Hypotheses/Electrostatics/KernelSphereCount.lean)
proves the [uniform bounds](../docs/represented-kernel.typ) for finite
rules with the operator laws above and positive inner mass. With
q = floor(m/2¹⁷), the number n of active inner directions plus the
degree-q evaluation rank on the active outer support exceeds (m+1)²/2³⁵.
For a nonzero outer annihilator of degree j with 8j ≤ q, n > (q+1)²/4.

[KernelRotationCasimir](Max/Hypotheses/Electrostatics/KernelRotationCasimir.lean)
derives the Laplacian eigenvalue and a degree-plus-one norm bound.
[KernelEnvelope](Max/Hypotheses/Electrostatics/KernelEnvelope.lean)
controls the ordered complex exponentials on a polydisc.
[KernelSphereWord](Max/Hypotheses/Electrostatics/KernelSphereWord.lean)
applies the scalar half-identity only to the second factor.
Together with the energy estimate, these discharge both hypotheses of
`LayerEstimates` in [KernelCount](Max/Hypotheses/Electrostatics/KernelCount.lean).
The radius-uniform kernel bound for arbitrary j remains open.

Build with `lake build Max.Hypotheses.Electrostatics.KernelSphereCount`.

For the finite moment formulation start with
[KernelTwoRadius](Max/Hypotheses/Electrostatics/KernelTwoRadius.lean).
[KernelMomentRule](Max/Hypotheses/Electrostatics/KernelMomentRule.lean)
takes nonnegative weights of total mass one and harmonic balance through
degree 2m at radii 1 and 0 < r ≤ 1. The inner term on layer ℓ has factor
r^ℓ. [KernelRadialOperator](Max/Hypotheses/Electrostatics/KernelRadialOperator.lean)
constructs the extension, and
[KernelRadialMaximum](Max/Hypotheses/Electrostatics/KernelRadialMaximum.lean)
proves positivity by a maximum principle.
[KernelOuterRank](Max/Hypotheses/Electrostatics/KernelOuterRank.lean)
identifies the weighted Gram kernel with vanishing on the active support.
With positive inner mass, `TwoRadius.rank_bound_at_cutoff` gives
n + s_q > (q+1)²/2 for the degree-q Gram rank s_q. Its corollary
`TwoRadius.rank_bound` gives n + s_m > (m+1)²/2³⁵. The radius-dependent
bounds and small-mass criterion require no separate inner mass hypothesis.

[KernelJets](Max/Hypotheses/Electrostatics/KernelJets.lean)
gives two sufficient conditions for arbitrary j. Detection of the outer
kernel by inner values and tangent derivatives gives 3n ≥ (m−j+1)².
Excluding complementary annihilators gives n ≥ (m−j+1)². Both conditions
remain conjectural for general rules.
[KernelJetsControl](Max/Hypotheses/Electrostatics/KernelJetsControl.lean)
and [KernelJetsRank](Max/Hypotheses/Electrostatics/KernelJetsRank.lean)
test the 18-site configuration at m = 3. On the ten-dimensional outer
kernel, inner values have rank nine and miss exactly the span of xyz.
First jets have rank ten.

Build with `lake build Max.Hypotheses.Electrostatics.KernelTwoRadius Max.Hypotheses.Electrostatics.KernelJetsRank`.

[KernelComplement](Max/Hypotheses/Electrostatics/KernelComplement.lean)
proves both criteria for finite rules when 16(m+1) log(1/r) ≤ 7.
The union of the active supports determines every degree-m restriction.
Consequently n + s_m ≥ (m+1)², and a nonzero outer restriction of degree j ≤ m
vanishing on the active outer support forces n ≥ (m−j+1)². This includes equal radii and requires no mass
threshold. [KernelProductWords](Max/Hypotheses/Electrostatics/KernelProductWords.lean)
bounds differentiated products in the outer Gram form.
[KernelSquareReflection](Max/Hypotheses/Electrostatics/KernelSquareReflection.lean)
uses the sign of the Laplacian at a zero of a square. Only terms of
order four and higher need an absolute bound.

Build with `lake build Max.Hypotheses.Electrostatics.KernelComplement`.

The [exact jet search](../experiments/jets/README.md) checks
signed-permutation supports on a finite grid at every radius. At m = 6
and 7 it exhibits positive rules on which inner values miss the entire
outer kernel. First jets still determine those restrictions.

[KernelPlanesLow](Max/Hypotheses/Electrostatics/KernelPlanesLow.lean)
excludes complementary annihilators of total degree at most two for
every radius, including vanishing shell masses. Through degree four,
[KernelPlanes](Max/Hypotheses/Electrostatics/KernelPlanes.lean) rules
out a pair of affine planes carrying the two active supports, even with
different normals. The [parallel case](Max/Hypotheses/Electrostatics/KernelLatitude.lean)
uses four zonal moments. Otherwise, strict projection variance and mixed
third moments force both planes through the origin with perpendicular
normals. The mixed fourth moment then contradicts positivity.

Build with `lake build Max.Hypotheses.Electrostatics.KernelPlanesLow`.

[KernelGreatCircle](Max/Hypotheses/Electrostatics/KernelGreatCircle.lean)
treats any nonzero outer restriction p of degree j vanishing on the active
outer support, with moments through 2(j+1) and any radius. Inner directions
span the ambient space, so n ≥ 3. If they lie on a plane a = c with nonzero
linear normal coordinate a, then c times the area mean of a p² is positive.
[KernelAffineSupport](Max/Hypotheses/Electrostatics/KernelAffineSupport.lean)
applies this to p and its reflection. If p also vanishes at all antipodes
of active outer sites, the inner directions span affinely and n ≥ 4.
For 2j+1 ≤ m, multiplying by the reflected polynomial gives the same
conclusion without paired zeros. See the
[derivation](../docs/represented-kernel.typ) for the offset inequality.

Build with `lake build Max.Hypotheses.Electrostatics.KernelAffineSupport`.

### Axial tests, latitude crossings and first jets

[AxialResidualCapture](Max/Hypotheses/Electrostatics/AxialResidualCapture.lean)
proves the exact Charon/Aeneas verdict for four unsigned words in a
common positive unit. Assume nonnegative weights of total mass one in
three dimensions and 0 < r ≤ 1. With outer and inner masses a and b, set
F = |ν(rz)|, S = ν(1 − r² + 3r²z²), L = a + b − S along a unit axis.
Degree-two balance gives L = 3μ(z²). Positive representation requires
0 ≤ L ≤ 3a and 3F² ≤ aL. The caller must supply exact sums.
`Axial.of_rule` proves that every matching rule returns `Inconclusive`.
Replay with `merci capture check axial-residual --repo-root ..` and
`cargo test --locked -p max-arith axial_residual`.

[KernelLatitudeShape](Max/Hypotheses/Electrostatics/KernelLatitudeShape.lean)
derives interval superlevels from the circular moment equations.
[KernelLatitudeCrossing](Max/Hypotheses/Electrostatics/KernelLatitudeCrossing.lean)
turns the interval into a quadratic sign test.
[KernelLatitudeCrossingMoments](Max/Hypotheses/Electrostatics/KernelLatitudeCrossingMoments.lean)
uses [monic height harmonics](Max/Hypotheses/Electrostatics/KernelLatitudeCrossingLayers.lean)
to show that an inner latitude at 0 < c < 1 forces at least j+1 active
outer heights through degree 2j+2. This requires both masses positive
and 0 < r < 1. [KernelLatitudeConcrete](Max/Hypotheses/Electrostatics/KernelLatitudeConcrete.lean)
discharges the analytic hypotheses for the Poisson kernel in
`TwoRadius.offset_zonal_eq_zero` and `TwoRadius.offset_outer_heights`.
The [circle equations](Max/Hypotheses/Electrostatics/KernelCircleShape.lean)
control the sign changes. For reproduction, [self-adjointness](Max/Hypotheses/Electrostatics/KernelLatitudeApproximation.lean)
moves the mean to the height test. Its [product formula](Max/Hypotheses/Electrostatics/KernelLegendreProduct.lean)
reduces the integral to [axial moments](Max/Hypotheses/Electrostatics/KernelLegendrePoisson.lean).
Arbitrary nonzonal annihilators remain open.

[KernelJetsCubic](Max/Hypotheses/Electrostatics/KernelJetsCubic.lean)
classifies the singular directions of xy(z − c) using the tangent plane.
[KernelJetsCubicSeparator](Max/Hypotheses/Electrostatics/KernelJetsCubicSeparator.lean)
proves detection at c = 1/4 and r = 1/2 through degree five.
[KernelJetsCubicBand](Max/Hypotheses/Electrostatics/KernelJetsCubicBand.lean)
covers |c| ≤ 1/4 at every 0 < r ≤ 1 through degree six. It applies
[KernelTwoLayer](Max/Hypotheses/Electrostatics/KernelTwoLayer.lean)
to [two even harmonics](Max/Hypotheses/Electrostatics/KernelJetsCubicLayers.lean).
[KernelJetsMeridian](Max/Hypotheses/Electrostatics/KernelJetsMeridian.lean)
extends detection to xyF for any polynomial F with all sphere zeros in
z² ≤ 1/10. The cutoff stays at six even for [repeated tilted planes](Max/Hypotheses/Electrostatics/KernelJetsTilted.lean).
At z² = 1/9, [KernelJetsMeridianLimit](Max/Hypotheses/Electrostatics/KernelJetsMeridianLimit.lean)
rules out every degree-four plus degree-six separator for xy(z² − 1/9).
It pairs [exact orbit sums](Max/Hypotheses/Electrostatics/KernelJetsOrbit.lean)
with the [two reproducing kernels](Max/Hypotheses/Electrostatics/KernelJetsReproduce.lean).
[KernelJetsThreshold](Max/Hypotheses/Electrostatics/KernelJetsThreshold.lean)
gives the sharp strip cutoff for degrees four and six. For 0 ≤ s ≤ 1/9,
`strip_iff_transition` tests 105s⁴ − 56s³ − 10s² − 8s + 1 > 0.
[Symmetry reduction](Max/Hypotheses/Electrostatics/KernelJetsSymmetry.lean)
and [cubic interpolation](Max/Hypotheses/Electrostatics/KernelJetsTransition.lean)
rule out strict outer positivity on the two meridians together with
z² = s for each s from the root through 1/9.
Below the root the [explicit pair](Max/Hypotheses/Electrostatics/KernelJetsContact.lean)
gives first-jet detection via `StripPair.detect`.

[StripCapture](Max/Hypotheses/Electrostatics/StripCapture.lean) proves that
`max_arith::quartic_sextic_strip` decides `StripPair 3 5` for every valid
ratio of two `u32` words. Zero denominators and ratios above one give
`InvalidWidth`. The guard at 1/9 is essential since the transition is
positive again at one. From the root run `merci capture check strip` and
`cargo test --locked -p max-arith strip`.

[KernelJetsPairLimit](Max/Hypotheses/Electrostatics/KernelJetsPairLimit.lean)
proves that for s ≥ 0, some pair of positive degrees through eight works
exactly when s is below the threshold. Degrees four and six attain the
entire feasible range. Degrees two and six fail even on the meridians alone.
The [octic orbit tests](Max/Hypotheses/Electrostatics/KernelJetsOcticLimit.lean)
use [symmetrized kernels](Max/Hypotheses/Electrostatics/KernelJetsSymmetryOctic.lean).
[KernelJetsLeading](Max/Hypotheses/Electrostatics/KernelJetsLeading.lean)
extends this classification through degree ten. At or above the threshold,
`StripPair.degrees` forces degree four followed by an even degree at least
twelve, with no prior degree bound. A [belt test](Max/Hypotheses/Electrostatics/KernelJetsBelt.lean)
and [great-circle continuation](Max/Hypotheses/Electrostatics/KernelJetsContinuation.lean)
eliminate nonnegative leading layers of degree at least six.
[Five orbits](Max/Hypotheses/Electrostatics/KernelJetsDecicOrbit.lean)
exclude four and ten even for the meridians and equator alone.
`StripPair.normalized` gives the bound on the horizontal quartic after
[summing over symmetries](Max/Hypotheses/Electrostatics/KernelJetsOrbitLayer.lean).

[KernelJetsReduction](Max/Hypotheses/Electrostatics/KernelJetsReduction.lean)
proves `StripPair.residual`. Only upper degrees 12, 14, …, 110 remain at
or above the threshold. The [two Fourier modes](Max/Hypotheses/Electrostatics/KernelJetsFourier.lean)
of any upper harmonic couple the meridian and a [fixed cap circle](Max/Hypotheses/Electrostatics/KernelJetsTail.lean).
[Finite Taylor expansions](Max/Hypotheses/Electrostatics/KernelJetsTailSeries.lean)
and [rational enclosures](Max/Hypotheses/Electrostatics/KernelJetsTailBounds.lean)
establish the uniform estimates for every even degree from 112.
`pair_iff_of_residual` takes the fifty remaining obstructions as a hypothesis.

[KernelJetsGram](Max/Hypotheses/Electrostatics/KernelJetsGram.lean) reduces
annihilation of a whole layer to a single Legendre Gram form.
[KernelJetsResidual](Max/Hypotheses/Electrostatics/KernelJetsResidual.lean)
packages this test with support, positivity and the two quartic moments in
`OuterWitness`. The [integer checker](Max/Hypotheses/Electrostatics/KernelJetsCertificate.lean)
uses two natural-number vectors for the signed coefficients of a scaled
Legendre polynomial. [Summing the signs](Max/Hypotheses/Electrostatics/KernelJetsCertificateRadicals.lean)
leaves its scalar coefficient in even degree. Each checked row sums over
both horizontal orientations, with repetitions counted. [Soundness](Max/Hypotheses/Electrostatics/KernelJetsCertificateSound.lean)
turns those row identities and the two moment tests into a witness.

The [fifty certificates](Max/Hypotheses/Electrostatics/StripCertificates/)
contain 900 weighted entries. Reuse across degrees leaves 257 distinct
geometric orbits. Each tuple holds integer numerators of x², y² and z²
over 5120 and an unnormalized mass per orbit copy. Lean checks four
Gram rows at a time with `decide +kernel`. No search or external arithmetic
is needed to build the proofs. [KernelJetsClassification](Max/Hypotheses/Electrostatics/KernelJetsClassification.lean)
covers every even degree from 12 to 110 and proves `unrestricted_threshold`.
For any s ≥ 0, some pair of positive degrees works exactly when s < α.
[StripClassification](Max/Hypotheses/Electrostatics/StripClassification.lean)
proves `strip_unbounded_verdict` for every pair of input words, including
invalid widths. The same decision works for every degree budget at least six.

For meridians together with just 1/10 ≤ z² ≤ 1/9,
[KernelJetsOcticLatitude](Max/Hypotheses/Electrostatics/KernelJetsOcticLatitude.lean)
separates with degrees six and eight. For the full strip z² ≤ 1/9,
[KernelJetsOcticStrip](Max/Hypotheses/Electrostatics/KernelJetsOcticStrip.lean)
uses degrees four, six and eight. Its [radial bound](Max/Hypotheses/Electrostatics/KernelThreeLayer.lean)
requires nonnegative partial sums only on active inner directions.

[StripTriple](Max/Hypotheses/Electrostatics/KernelJetsTriple.lean) requires both
shorter sums to be nonnegative on the poles and strip. The strict outer
margin applies to the full sum on the meridians and strip.
[The sharp threshold](Max/Hypotheses/Electrostatics/KernelJetsTripleSharp.lean)
is β = (15 − 2√30)/35, including equality. Degrees four, six and eight
attain it with [explicit bounds](Max/Hypotheses/Electrostatics/KernelJetsTripleBounds.lean).
Above β the [first layer vanishes](Max/Hypotheses/Electrostatics/KernelJetsTripleUpper.lean)
and the remaining pair contradicts the unrestricted two-layer theorem.
[Endpoint controls](Max/Hypotheses/Electrostatics/KernelJetsTripleControls.lean)
show why the first sign and the order-eight angular component matter.
The optimality claim concerns these certificates. It does not bound
first-jet detection by other methods.

[TripleStripCapture](Max/Hypotheses/Electrostatics/TripleStripCapture.lean)
proves that `max_arith::three_layer_strip` decides existence over all
ordered triples and every degree budget at least eight. On valid inputs
n/d, the guard 8n ≤ d and the comparison 35n² + 3d² ≥ 30nd select the
closed feasible interval. Invalid ratios return `StripVerdict::InvalidWidth`.
The `strip` capture target also checks fixed-radius certificates.

[RadialStripCapture](Max/Hypotheses/Electrostatics/RadialStripCapture.lean)
proves the verdict of `max_arith::radial_strip` for all four input words.
Validate squared width in [0, 1] first and squared radius q in (0, 1]
second. [The affine profile](Max/Hypotheses/Electrostatics/KernelJetsRadialBounds.lean)
covers widths through 1/5 + q/1000. [Half radius](Max/Hypotheses/Electrostatics/KernelJetsHalfBounds.lean)
covers 1/4 at q = 1/4. A `Safe` verdict gives
[strict separation and first-jet detection](Max/Hypotheses/Electrostatics/KernelJetsRadial.lean)
under balance through eight, provided xyF vanishes at every active outer
site and all sphere zeros of F lie in the strip.

At q = 1/4, widths from 25159/100000 inclusive return `Bad`.
[Six outer and three inner orbits](Max/Hypotheses/Electrostatics/KernelJetsHalfRule.lean)
give a [supported rule](Max/Hypotheses/Electrostatics/KernelJetsRadialOrbit.lean)
through degree eight. [Squaring the latitude product](Max/Hypotheses/Electrostatics/KernelJetsRadialJets.lean)
realizes vanishing outer values and inner first jets. The degree of F is
unrestricted. Remaining valid inputs return `Unknown`.

The [five-contact criterion](Max/Hypotheses/Electrostatics/KernelJetsRadialThreshold.lean)
is independent of the rational witness. Given the
[sign tests](Max/Hypotheses/Electrostatics/KernelJetsRadialSign.lean),
a balanced reference with positive edge mass and a
[nonsingular minor](Max/Hypotheses/Electrostatics/KernelJetsRadialRank.lean),
[every supported rule must use the edge](Max/Hypotheses/Electrostatics/KernelJetsRadialMass.lean).
The criterion proves sharpness once the reference also has admissible
sites and normalized nonnegative weights. Isolating an algebraic solution
at a specific radius remains outside these proofs.

[Controls](Max/Hypotheses/Electrostatics/KernelJetsRadialControls.lean)
test prefix exclusion, radius substitution and interior longitudes.
[The low-moment identity](Max/Hypotheses/Electrostatics/KernelJetsRadialContact.lean)
characterizes equality in the width bound without dividing by a shell mass.
See the [certificate](../docs/represented-kernel.typ) for the sign bounds and counterexamples.

### A common polar cap through degree two

For physical radii 1 and 0 < r ≤ 1, let both sets of heights lie in
[−1,b] with 0 ≤ b ≤ 1. [CommonCap](Max/Hypotheses/Electrostatics/CommonCap.lean)
characterizes finite projected probabilities annihilating the first two
Legendre rows with multipliers r and r². With g = r − 2b − 3rb²,
feasibility is equivalent to g ≤ 0. The construction normalizes weights
rb, −rg and 1 at the outer south pole, outer equator and inner cutoff.
At equality only the first and last sites can carry mass. Both have
negative cubic row, so degree three requires strict inequality.

On the excluded side the test
(1+rb)s²(1−3x²) − (2(1+rb)+rg)sx has margin rg for every radius
r ≤ s ≤ 1. The [minimum common absolute residual](Max/Hypotheses/Electrostatics/CommonCapNoise.lean)
of the two rows with P₁(1) = P₂(1) = 1 is rg / (4(1+rb)+rg).
The threshold includes equality. At half radius and b = 1/5 it is 1/221.

Use [`is_pd_2x2_i64`](../crates/max-arith/src/quadratic.rs) on (3r, 3rb, r−2b)
encoded in a single exact positive unit. The determinant is 3rg before
scaling. The [bridge](Max/Hypotheses/Electrostatics/CommonCapCapture.lean)
uses the existing `pair-block` capture. In three-dimensional real space,
project the active unit directions of `TwoRadius` onto a common unit axis
to obtain the heights x. True excludes such a rule for every D ≥ 2
when all x ≤ b. False permits the two
projected rows with a free mass split. A fixed inner distribution has
additional constraints. [Controls](Max/Hypotheses/Electrostatics/CommonCapControls.lean)
include separately realizable outer rows with no joint realization.

[Two real samples](Max/Hypotheses/Electrostatics/CommonCapSamples.lean)
isolate the last step of Poisson reflection. After the analytic estimates,
the value at h/J must be at least 14/75 of the value at h.
The pointwise kernel comparison at scale ratio 11 contradicts
this for the same positive measure. The continuation estimates and the
kernel comparison are hypotheses.

### Positive completion at half radius

For a common cutoff b in [0,1] and physical radius 1/2,
[CommonCapHalf](Max/Hypotheses/Electrostatics/CommonCapHalf.lean)
proves D(1−b) < 2¹⁴³. The constant is loose. `half_radius_bound` applies
to finite nonnegative Borel measures and `half_radius_projection` to
three-dimensional spherical rules. Either shell can be empty.
`Completed.half_angle` gives D arccos(b)² < 2¹⁴²π².
See the [argument and Lean variants](../docs/common-cap.typ).

[CommonCapLocalization](Max/Hypotheses/Electrostatics/CommonCapLocalization.lean)
checks the key inequality. The inner moments prescribe a signed outer
density f through degree D. If L ≥ 0 and A ≤ s on the outer support
and deg A + deg L ≤ D, then ‖A‖₂² ≤ s² + ‖A−Lf‖₂² for uniform probability
on [−1,1]. Both tests L and AL use the same outer measure.

[CommonCapInner](Max/Hypotheses/Electrostatics/CommonCapInner.lean)
uses a sum of reproducing kernels to bound the density somewhere on
the interval. [Disk bounds](Max/Hypotheses/Electrostatics/CommonCapDisk.lean)
and [analytic continuation](Max/Hypotheses/Electrostatics/CommonCapAnalytic.lean)
force a Taylor coefficient at the pole. The [Taylor estimate](Max/Hypotheses/Electrostatics/CommonCapTaylor.lean)
and [Fejér kernel](Max/Hypotheses/Electrostatics/CommonCapKernel.lean)
then give incompatible energy bounds if both tests fit the degree budget.

### Coalescing radii

For physical radius r = exp(−τ) with 0 < τ ≤ 1 and D ≥ 1, the
[uniform argument](../docs/common-cap-uniform.typ) gives
D(1−b) = O(τ + 1/D) on paper. Lean checks the final polynomial step.
The [weighted upper bound](Max/Hypotheses/Electrostatics/CommonCapWeighted.lean)
and [kernel lower bound](Max/Hypotheses/Electrostatics/CommonCapKernel.lean)
both retain the cap area. In
[CommonCapScale](Max/Hypotheses/Electrostatics/CommonCapScale.lean),
`scaled_cap_bound` gives D√(1−b) < 340m under explicit bounds on a
polynomial density and its Taylor coefficients at scale R. Obtaining
those hypotheses by Poisson smoothing, reflection and truncation
remains to be formalized.

### Support from a band of vanishing degrees

[`spectral_gap_node(D, m)`](../crates/max-arith/src/strip.rs) returns
`None` for m ≥ D. Otherwise it selects the (m+1)th largest Legendre root
of order N = ⌈(D+m)/2⌉. For a finite probability on the unit two-sphere
annihilating every harmonic of degrees m+1 through D, every axis has
an active projection at least this large. [The capture](Max/Hypotheses/Electrostatics/PolarGapCapture.lean)
proves both word arithmetic and this support theorem. The result is
symbolic. Use `merci capture check strip` to replay the translation.

[Projection](Max/Hypotheses/Electrostatics/PolarProjection.lean) and
[orthogonality](Max/Hypotheses/Electrostatics/PolarDensity.lean) give a
signed polynomial density of degree at most m. A [positive Gaussian rule](Max/Hypotheses/Electrostatics/PolarQuadrature.lean)
on its own [Legendre roots](Max/Hypotheses/Electrostatics/PolarQuadratureRoots.lean)
integrates the two weighted square tests. With B = 2N − 1 − m the test
degrees are ⌊B/2⌋ and ⌊(B−1)/2⌋. [Counting nonpositive blocks](Max/Hypotheses/Electrostatics/PolarInertia.lean)
leaves at most m nodes strictly above the support. The buffered version
requires separate norm error bounds. [Controls](Max/Hypotheses/Electrostatics/PolarGapControls.lean)
test sharpness, dropping either square test and arbitrarily small residuals.

For a two-radius rule, [`pooled_gap_iff`](Max/Hypotheses/Electrostatics/PolarGap.lean)
requires coincident radii or separate vanishing on the band. Under that
condition, the marked strip satisfies 1 − s ≤ 16(1 − x) for the selected
root x. General two-shell cancellation alone cannot supply this premise.

### Measured harmonic residuals

Fix an axis and let L be its projected moment functional. Use probability
area and [Legendre polynomials](Max/Hypotheses/Electrostatics/PolarNormalization.lean)
normalized by P_d(1) = 1. The signed density W through degree m matches
the low moments exactly. For m < d ≤ D, charge each row
(2d+1)|L(P_d)|. [The sum R](Max/Hypotheses/Electrostatics/PolarResidual.lean)
bounds the error on f² by R times the uniform mean of f² when 2 deg f ≤ D.
For (b−a)f² multiply that bound by 1+|b| and spend one extra degree.
A certified reading contributes its absolute value plus its uncertainty
before weighting. These estimates assume the retained low rows are exact.

With common tolerance ε, [`spectral_residual_weight(D, m)`](../crates/max-arith/src/strip.rs)
returns the multiplier (D−m)(D+m+2), or `None` for m ≥ D.
[Word arithmetic](Max/Hypotheses/Electrostatics/PolarWeight.lean) reaches
the full unsigned 64-bit range. [The capture](Max/Hypotheses/Electrostatics/PolarResidualCapture.lean)
proves both error bounds with the returned word times ε. The caller
supplies certified rows. Replay with `merci capture check strip`.

[Residual bounds](Max/Hypotheses/Electrostatics/PolarResidualSupport.lean)
accept projected measurements, bounds on whole harmonic layers, or
outer moments bounded by r^d times the physical inner mass.

For the support conclusion, assume m < D, nonnegative weights and a
cutoff b < 1 with every positive-weight projection at most b. Set
h = 1−b and let S be the roots of order N = ⌈(D+m)/2⌉. Using
2h|b−a| ≤ (b−a)²+h² in the localized test gives the
[midpoint count](Max/Hypotheses/Electrostatics/PolarBuffered.lean).
For any upper bound R on the weighted residual sum, `projection_edge` proves

```text
#{a ∈ S : a > b+h/2} ≤ max(m,1) + #{a ∈ S : |W(a)| ≤ 2R}.
```

[Finite controls](Max/Hypotheses/Electrostatics/PolarResidualControls.lean)
show why dropping dimension weights, using only the largest weighted row,
or lowering the global localized multiplier below two can fail.

### Small values of the low density

Let M = L(1) be the total mass. For every positive integer stride q,
[`small_count`](Max/Hypotheses/Electrostatics/PolarSmall.lean) gives

```text
binom(2m,m) (32 N²)^m δ < (m!)² M q^(2m)
    implies #{a ∈ S : |W(a)| ≤ δ} ≤ m q.
```

The strict comparison matters. At m = 0 and δ = M = 1 every node
counts. No sign assumption on W is needed. If more than m q nodes
qualify, sample every q-th one in increasing order.
[Legendre spacing](Max/Hypotheses/Electrostatics/PolarSpacing.lean)
gives a span of at least k²/(16 N²) across k gaps.
[Products of differences](Max/Hypotheses/Electrostatics/PolarProducts.lean)
retain both factorials in each denominator. Summing the squared binomial
weights in [Lagrange interpolation](Max/Hypotheses/Electrostatics/PolarInterpolation.lean)
bounds W on the whole interval, contradicting its mean.

For a probability use M = 1 and δ = 2R. With m < D,
[`spectral_buffered_node(D, m, q)`](../crates/max-arith/src/strip.rs)
selects rank max(m,1) + m q + 1 from the right in order N. It returns
`None` for an empty band, zero stride or a rank beyond N. The
[captured theorem](Max/Hypotheses/Electrostatics/PolarSmallCapture.lean)
guarantees an active projection at least **2a − 1** for that root a
when the strict comparison holds. The caller certifies the row bounds
and precision inequality. A numerical cutoff also needs a certified
root comparison. A nonpositive root gives a vacuous bound.

At D = 80 and m = 2, common tolerance 2⁻⁴² gives R ≤ 6552 · 2⁻⁴².
Stride one fails this sufficient test. Stride two passes and selects
rank seven of order 41. The [counterexamples](Max/Hypotheses/Electrostatics/PolarSmallControls.lean)
use (m+1)((1−a)/2)^m to show why a fixed inverse power of N cannot
control the small count uniformly in m. Adding a small atom at the pole
makes R = (m+1)/2^m positive while at least half of N = 2(m+1)² nodes
still have |W| ≤ 2R. This obstructs a stronger count even with the actual
residual. It gives no empty cap at the pole.

```sh
lake build Max.Hypotheses.Electrostatics.AxialResidualCapture \
  Max.Hypotheses.Electrostatics.KernelLatitudeConcrete \
  Max.Hypotheses.Electrostatics.KernelJetsCubicSeparator \
  Max.Hypotheses.Electrostatics.KernelJetsCubicBand \
  Max.Hypotheses.Electrostatics.KernelJetsTilted \
  Max.Hypotheses.Electrostatics.KernelJetsMeridianLimit \
  Max.Hypotheses.Electrostatics.StripClassification \
  Max.Hypotheses.Electrostatics.KernelJetsOcticLatitude \
  Max.Hypotheses.Electrostatics.KernelJetsOcticStrip \
  Max.Hypotheses.Electrostatics.KernelJetsTripleControls \
  Max.Hypotheses.Electrostatics.TripleStripCapture \
  Max.Hypotheses.Electrostatics.KernelJetsRadialControls \
  Max.Hypotheses.Electrostatics.KernelJetsRadialContact \
  Max.Hypotheses.Electrostatics.KernelJetsRadialThreshold \
  Max.Hypotheses.Electrostatics.RadialStripCapture \
  Max.Hypotheses.Electrostatics.PolarGapCapture \
  Max.Hypotheses.Electrostatics.PolarGapControls \
  Max.Hypotheses.Electrostatics.PolarResidualCapture \
  Max.Hypotheses.Electrostatics.PolarResidualControls \
  Max.Hypotheses.Electrostatics.PolarSmallCapture \
  Max.Hypotheses.Electrostatics.PolarSmallControls
```

### Cost of a common radius

[OddSphereParity](Max/Hypotheses/Electrostatics/OddSphereParity.lean)
computes the dimension of the parity subspace on a two-sphere. For
degree 2m+1, [OddSphere](Max/Hypotheses/Electrostatics/OddSphere.lean)
uses a linear factor times a square to force at least (m+1)(m+2) sites
for area quadrature, even with signed weights.

For positive Cartesian harmonic rules on a single nonzero radius,
[OddSphereFischer](Max/Hypotheses/Electrostatics/OddSphereFischer.lean)
decomposes homogeneous polynomials using the squared radius.
[OddSphereMoments](Max/Hypotheses/Electrostatics/OddSphereMoments.lean)
derives a Laplacian recurrence and a gradient identity.
[OddSphereHarmonic](Max/Hypotheses/Electrostatics/OddSphereHarmonic.lean)
uses positivity to make homogeneous sampling injective and proves the
same bound directly. [OddSphereComparison](Max/Hypotheses/Electrostatics/OddSphereComparison.lean)
compares 18 against at least 20 under the same degree-seven tests.
No choice of positive weights and directions on a common sphere of
positive radius can match that site count. The growth rate with
unrestricted positive radii remains open. A single unit mass at the
origin would reproduce every test, so zero radius must be excluded.

Build with `lake build Max.Hypotheses.Electrostatics.OddSphereComparison`.

### Missing angular degrees

[SphereBandDensity](Max/Hypotheses/Electrostatics/SphereBandDensity.lean)
defines degree n+1 by area orthogonality to restrictions through n.
Take sites on the unit two-sphere and 0 ≤ L ≤ D. If the signed rule
vanishes on each layer from L+1 through D, its moments through D agree
with a polynomial density of degree at most L.
[SphereProduct](Max/Hypotheses/Electrostatics/SphereProduct.lean)
proves that two nonzero polynomial restrictions have nonzero product
by analytic continuation off the origin.

[SphereBand](Max/Hypotheses/Electrostatics/SphereBand.lean) combines
coincident weights before counting. With nonzero total mass, these
sites determine all restrictions through k = ⌊(D−L)/2⌋, forcing at least
(k+1)² sites. For a polynomial f vanishing on the support, test the
density times f². The resulting area integral is a square even when
the density changes sign.

[SphereBandEquator](Max/Hypotheses/Electrostatics/SphereBandEquator.lean)
shows why normalization matters. For every D ≥ 1 a nonzero signed
measure on at most 2D+2 distinct equatorial sites kills every test
through D, including constants. At D = 8 and L = 0 this gives at most
18 sites against the 25 required with nonzero mass.

Build with `lake build Max.Hypotheses.Electrostatics.SphereBandEquator`.

### A single prescribed singular equilibrium

[TopDirections](Max/Hypotheses/Electrostatics/TopDirections.lean)
identifies the 2D+1 independent changes to degree D moments that preserve
every lower moment on the two-sphere. Each direction lifts to signed
weights directly, so exact area integration through D suffices here.
[PreparedSupport](Max/Hypotheses/Electrostatics/PreparedSupport.lean)
fixes a support of any size N ≥ (2D+4)²+(D+1)² for D ≥ 3. For each
direction and all sufficiently small amplitudes, positive normalized
weights realize that change from area. The allowable amplitude may
depend on the direction. Every equilibrium away from zero is regular.
At zero the field and spatial derivative vanish for the entire moment
fiber, precluding global Morse regularity within that fiber.
[PreparedExamples](Max/Hypotheses/Electrostatics/PreparedExamples.lean)
checks D = 8, 17 directions and 481 sites.

[ExteriorRadius](Max/Hypotheses/Electrostatics/ExteriorRadius.lean)
finds arbitrarily small spheres avoiding the countably many noncentral
zeros. No isolation estimate at zero is required. `Prepared.compare`
uses such a radius in `assemble`, leaving the rich and depleted local
count hypotheses. Converting top moments to the desired harmonic jet
with controlled derivatives remains a separate step. The support bound
alone implies no count gain.

Build with `lake build Max.Hypotheses.Electrostatics.PreparedExamples`.

## Exact rational reaction equilibria

`Max.Arithmetic.RationalEquilibrium` models equilibrium constants as positive rational
monomials in the activities, using the signed integer stoichiometry as
exponents. Positive rational activities exist exactly when each valuation
vector of the supplied constants lies in the integer image of the
stoichiometric matrix. The prime support comes from reduced numerators and
denominators. Integral preimages reconstruct a positive activity vector.

`Max.Arithmetic.RationalEquilibriumPrimeReceipt` is the factorizing reference checker.
It verifies a table of integral preimages or a modular row combination
that proves infeasibility. The latter checks divisibility on every
stoichiometric column and a nonzero residue on the specified valuation
vector.

`Max.Arithmetic.RationalEquilibriumControls` checks a mass-balanced three-reaction
family whose integer cycles close for all positive constants of the form
$(k,1,k^2)$. At $k=2$, every row admits rational activities and the full
system admits real activities. The joint rational equations force an
activity ratio to square to two. A parity receipt excludes rational
activities at $2$, and an image table certifies them at $4$. A control
also checks the numerator and denominator primes of $9/4$. A
separate fixed-total control imposes $b=a^2$ and $a+2b=2$. It forces
$(4a+1)^2=17$, so the specified class has a positive real solution and
excludes a rational one.

`Max.Arithmetic.RationalEquilibriumCoprime` gives the same integer image criterion
for any supplied representation by pairwise coprime atoms greater than
one. Each atom must have no proper perfect-power representation. The
atoms may be composite. For each primitive atom, Bézout combines its
prime multiplicities to recover the atom's exponent vector in the image.

`Max.Arithmetic.RationalEquilibriumPowerReplay` checks this presentation with GCDs,
integer roots and exact division. The primitive test scans degrees up
to the atom's binary logarithm and starts each root search from a bound
that keeps the intermediate powers at linear bit length. Binding a
constant peels each claimed power from its reduced numerator or
denominator. Each claimed exponent is bounded by the residual's binary
logarithm before division.

`Max.Arithmetic.RationalEquilibriumCoprimeReceipt` binds a checked basis to the
original constants. One validated basis supports both integral preimage
checks and modular infeasibility checks. `Max.Arithmetic.RationalEquilibriumCoprimeControls`
checks a composite atom, signed denominator exponents, empty support and
refusal of malformed bases or oversized exponents.

From `proofs/`, run
`lake build Max.Arithmetic.RationalEquilibriumControls Max.Arithmetic.RationalEquilibriumCoprimeControls`.

## Directed redistribution

`Max.Arithmetic.DirectedRedistribution` models loopless atomic firings with a
shared refundable reserve. A checked firing preserves nonnegativity.
`Max.Arithmetic.DirectedRedistributionCanonical` proves total conservation and
reduces universal reachability to canonical pairs with disjoint support.

`Max.Arithmetic.DirectedRedistributionSchedule` checks a compact word by each
coordinate's final displacement and minimum over expanded prefixes.
Repeated subwords use exact arithmetic on their counts. Acceptance is
equivalent to a legal expanded word ending at the exact reserved
destination.

`Max.Arithmetic.DirectedRedistributionBarrier` checks a signed comparison inventory
using a registered positive integral kernel generator. A successful
word must contain at least its reduced counts. A first-crossing argument
with the word's own counts excludes every successful word. For equivalent
endpoints, failure admits a checked remainder. An accepted equivalent
pair obstruction also refutes universality of the fixed reserve.

The controls distinguish an enabled first move from a full continuation,
refuse zero reserve on the unequal two-vertex weighted-cut example,
and include a reduced phase that is positive in every coordinate.
A two-node schedule checks $2^{80}$ unit firings without explicit replay.

`Max.Arithmetic.DirectedRedistributionPeriod` constructs a registration on strongly
connected support from a positive kernel vector and an integer Bézout
row. The check binds the registered period to the supplied vector.
`Max.Arithmetic.DirectedRedistributionCappedPhase` proves that a reserve with
$R_v<d_v$ everywhere is universal exactly when there is no nonzero,
nonperiod phase $q$ in $[0,p]$ satisfying `(L q)_v ≤ d_v - 1 - R_v`
at every vertex. The checker can give
a conclusive refusal with one bad phase. The controls verify opposite
outcomes for the same reserve total on the $(2,1,2)$ cycle.

From `proofs/`, run `lake build Max.Arithmetic.DirectedRedistributionControls
Max.Arithmetic.DirectedRedistributionScheduleControls Max.Arithmetic.DirectedRedistributionCappedPhaseControls
Max.Arithmetic.DirectedRedistributionPeriod`.

## Collective fracture

`Max.Fracture.CollectiveFracture` defines the scalar energy for one increment
with prescribed displacements. The current edge set excludes old ruptures.
The comparison covers every admissible new rupture set and real feasible
displacement.

`Max.Fracture.CollectiveFractureDirichlet` checks rational anchor values and
exact free-vertex force balance on the selected edges. Completing the
square proves fixed-branch equilibrium, including disconnected gauges.
Its lower leaf charges forced ruptures and equilibrates just the
forced-intact springs.

`Max.Fracture.CollectiveFractureStress` checks balanced rational stresses, an
interval containing every anchor, and the two offset inequalities.
Clipping proves the bound applies to all feasible real displacements.
The rupture inequality applies to each undecided spring. The reference
checker computes divergence by scanning participating edges per vertex.

`Max.Fracture.CollectiveFractureCover` checks both children of each undecided-edge
split and propagates their minimum. An accepted bracket carries a
feasible candidate and a global lower bound on the same instance.
Equality proves global optimality and an exact gap proves the stated
tolerance. Controls cover the exact relaxation gap, anchor box and
rupture guards, old cracks, ties, disconnected gauges, and a collective
improvement missed by every singleton break. For the two-spring gap
fixture, every accepted root stress bound is at most $3/16$, while a
complete cover certifies the optimum $7/32$.

`Max.Fracture.CollectiveFractureParallelScore` proves that the first improving
coalition can be arbitrarily large. Every smaller nonempty rupture set
has higher equilibrated energy than the intact network. Breaking all
parallel edges is the unique optimal crack set in the construction.

`Max.Fracture.CollectiveFractureCappedEnergy` proves that the pointwise capped sum
is attained by a current crack mask that ruptures precisely the strictly
cheaper springs. A root envelope bounded by the capped score on every
feasible displacement supplies the existing root lower bound.

`Max.Fracture.CollectiveFractureResponse` and `Max.Fracture.CollectiveFractureEnvelope`
prove exact conditional addition, retained-spring minimization, and the
rupture reset from the complete child minimum. A subset of whole-line
branches may replace the original envelope if it attains the original
minimum at every point of a dense set. Continuity supplies the values
at ties. Removing a half-line branch's domain restriction can change
the retained value, as the control shows.

`Max.Fracture.CollectiveFractureFrozenPath` splits the response along a root-to-tip
path into the all-retained response and the response with a reset.
The latter forces the final reset and keeps the preceding reset values.
At parent displacement one the excluded response in the control is one.
Recomputing the upstream reset after truncation raises it to $5/4$.

`Max.Fracture.CollectiveFractureRetainGeometry` proves ordered minimizers for
positive retained stiffness, including ties. A genuine downward corner
cannot be a retained optimum. Covered input pieces bound the number of
output pieces sampled across distinct quadratic junctions. The exact
cap example has five maximal open quadratic intervals before transfer
and seven after retention and capping.

`Max.Fracture.CollectiveFractureOrderedProvenance` shows that two pairs of
polynomials from the supplied full-line branch lists agree componentwise
if they give the same sum response and it is active on a nonempty open
interval. An isolated cut tie can have multiple provenance pairs.
Strict enclosure orders the quadratic stiffnesses and rules out
strict winners in the order `p,q,p,q` at four ordered points.

`Max.Fracture.CollectiveFractureReturnCount` checks strict rational winners
against a supplied finite branch list and proves activity on real
open intervals of that envelope. The physical control separately
identifies its full-line envelopes with the capped objectives. Five
coincident pins and one shifted pin give six and two incoming active
formulas, twelve at the join, and twelve after the outgoing spring.
The outgoing certificate uses the attained subtree minimum and the
physical reset. The control refutes the active-count-only square-root
join bound. These counts concern distinct formulas.
Run `lake build Max.Fracture.CollectiveFractureOrderedProvenance Max.Fracture.CollectiveFractureReturnCount`.

From `proofs/`, run `lake build Max.Fracture.CollectiveFractureControls
Max.Fracture.CollectiveFractureDirichletControls Max.Fracture.CollectiveFractureParallelScore
Max.Fracture.CollectiveFractureCappedEnergy Max.Fracture.CollectiveFractureFrozenPath
Max.Fracture.CollectiveFractureRetainGeometry`.

### Native postorder replay

`crate::collective_fracture::verify` takes the physical forest and the
witness as separate borrowed inputs. The child row identifies its current
spring. Every parent is later in the same table. A vertex consumes exactly
one join per physical child in child order. Anchors are exact rational
coordinates, including at internal vertices.

`Trace::joins` contains `Join` records. Wrap an existing Cartesian stage
with `Join::Cartesian`. Its closed cells certify their winners against
every reconstructed candidate, including at quadratic cuts and on both
tails. The checker tests an interior minimum when endpoints alone are
insufficient.

`Join::Ordered` refines the two accepted source covers by checking a
single sum of active branches per cell. Exact comparisons advance both
cursors at equal cuts. The output copies the running cover's breakpoint
word at a tie and introduces branches in first-use order. Every branch
must appear in a cell. Ordered and Cartesian joins pass the same
pointwise sum to the minimum and retained-spring checks.

`Max.CollectiveFracture.NativeOrdered.check_add_sound` ties the captured
cursors to their source cells and bounds the refinement of `I` and `J`
cells by `I + J - 1` cells. Each emitted branch has whole-line sum
provenance and attains the sum of the envelopes on its closed cell.

The profile allows 256 vertices and one node row per vertex. Each of the
join, polynomial, kept, and cell tables allows up to 65,536 rows. A
stage allows 1,024 candidates, 1,024 kept branches, and 2,048 cells. An
ordered join allows 1,024 branches and 2,048 cells and charges four work
units per cell against the same cumulative limit of 4,194,304. Cartesian
joins and outgoing stages charge for candidate reconstruction, each
candidate and cell comparison, and the kept and cell scans. Signed
128-bit intermediate overflow and work refusal leave the bound unresolved.

`Max.CollectiveFracture.Native.verify_lower_bound` starts from success
of the captured public checker. It decodes the instance from the
physical rows, recovers the checked root sum, and proves
`Instance.LowerBound Context.root` for every admissible crack and feasible
real displacement. The proof sums local inequalities so every current
spring contributes its capped energy once.

From the repository root, run `merci capture check collective-fracture`
with the pinned tools and `cargo test --locked --lib replay::collective_fracture::`.
From `proofs/`, run `lake build Max.Fracture.CollectiveFractureNative`.

### Native load interval

`crate::fracture_load_interval::verify` replays both endpoints and checks that
their current springs, stiffnesses, rupture charges, and pin support agree.
The lift gives a rational increment at every vertex, including free
vertices. At each pin it must match the endpoint displacement change.
The prefix witness upper-bounds the intact energy of the lift by charging
each current spring in child order. The admitted receipt borrows the
start vertices and lift and can serve repeated queries.

`Receipt::verify_at` compares an independent target against this model,
with the pinned displacements advanced by `t` times the lift. It accepts a
bound at most `(1-t)*L0 + t*L1 - t*(1-t)*U`, where `L0` and `L1` are the
replayed endpoint lower bounds and `U` is the checked intact cap. The
negative correction accounts for elastic curvature even when the same
crack is admissible all along the interval. Out-of-range arithmetic
leaves the bound unresolved.

`Max.CollectiveFracture.NativeLoad.verify_at_lower_bound` starts from
success of both captured public calls. It proves that the returned
rational bounds every admissible crack and feasible real displacement of
a forest represented by the physical target rows.

The `collective-fracture` extraction target captures both verification calls.
From the repository root, run `cargo test --locked --lib replay::fracture_load_interval::`.
From `proofs/`, run `lake build Max.Fracture.CollectiveFractureNativeLoad`.

### Exact cover and path composition

`Max.CollectiveFracture.OrderedCover` merges two verified full-line covers
by advancing both cursors at a coincident cut. Every encountered sum has
provenance from actual input branches on an open cell. The merged cover
has at most `I + J - 1` cells, with one fewer per shared cut, and represents
the same response as Cartesian addition, including at the cuts. Its
encountered sums suffice for an exact retain operation.

`Max.CollectiveFracture.RetainHull` proves soundness for supplied contact
and overlap proofs. The overlap proofs equate each supplied quadratic with
the lifted source on its entire closed interval and cover the bridge from
start to end. The contact proofs establish equality with the source on
each gap and both tails. Ordered pieces with nonnegative curvature and
matching values and slopes give convexity. Under the overlap hypotheses,
checking the clamped stationary point suffices for bridge clearance. The
assembled certificate proves greatestness and preserves attained retention values.
Controls exhibit incorrect retained values from a skipped interior well,
an unchecked tail, and a minorant with only tail contacts.

`Max.CollectiveFracture.NativeHullFixture` starts from an accepted pinned
leaf stage with stiffness 4 and rupture charge 6. Its checked source
cells represent `min(2y², 6)` with cuts at `±√3`. Four captured interval
comparisons prove clearance for the two bridges. The assembled hull
certifies the retained value 6 at parent displacement 3, attained at
child displacements 1 and 3.

`Max.CollectiveFracture.Envelope.SeriesSpring.compress_sound` composes
the exact capped responses along a free unary path. The summary uses the
sum of compliances and the least rupture charge, and preserves the actual
child minimum. It consumes a nonempty list of spring data. Native replay
must bind the list to the current physical edges, free interior vertices,
and zero side messages.

```sh
lake build Max.Fracture.CollectiveFractureOrderedCover Max.Fracture.CollectiveFractureRetainHull \
    Max.Fracture.CollectiveFractureSeries Max.Fracture.CollectiveFractureNativeHullFixture
```

## Moving planar boundaries

`Max.Remeshing.MovingPlanar` reconstructs real affine trajectories and their
quadratic signed face determinants from rational endpoints.
`Max.Remeshing.MovingPlanarQuadratic` checks strict signs on closed rational slabs.
For a convex quadratic it checks the stationary minimum when it lies
in the slab interior. A zero at a slab endpoint or an interior
double root prevents strict acceptance.

`Max.Remeshing.MovingPlanarSegments` proves the exact closed-segment contact
predicate, including point segments and collinear overlap. For
noncollapsed edges sharing an endpoint, the determinant and outward
dot product decide whether they meet only at that endpoint.

`Max.Remeshing.MovingPlanarCoverage` checks a scope inherited from a root edge
group and time interval. A within split supplies both within children
and the cross child. Time splits include the shared time in both
children. `Max.Remeshing.MovingPlanarBoundary` binds the group to all registered
edge IDs, checks edge noncollapse, and accepts pair certificates based
on strict same-side or coordinate separation, a strict turn, or a
negative outward dot product.
A false result rejects the supplied positive evidence.
`Max.Remeshing.MovingPlanarContactReplay` checks a separate rational-time witness
of forbidden nonincident contact.

`Max.Remeshing.MovingPlanarBoundaryEmbedding` gives all-time injectivity on
boundary graph locations. A location is either a registered vertex
or a strictly interior parameter on a particular edge.
`Max.Remeshing.MovingPlanarDiskRegistration` fixes the source carrier as the union
of the registered triangles. The canonical source realization of the
edge graph must cover exactly its frontier. The affine face maps
determine the trace on those locations, so checked graph injectivity
gives injectivity on the full frontier. On a stationary triangular disk,
the face and one edge pass their checks while the opposite corner proves
that the one-edge registration misses part of the frontier.

`Max.Remeshing.MovingPlanarDiskInversion` proves static inversion and applies it
at each time to the checked face signs and full boundary trace. The
static map is a homeomorphism onto the closed bounded Jordan region.
The Jordan proof identifies the ambient frontier from the disk registration.
An interior point has nearby preimages by radial interpolation in an
original triangle. At an open edge that triangle contains both endpoint
identities, and at a vertex it contains the vertex. Off the original
vertices the positive affine charts are also locally injective. The
unbounded component excludes mixed interior and boundary fibers.
In the bounded component, a regular boundary chart and connectedness
give uniqueness away from the finite set of vertex images. Local
openness then rules out collisions at those images. The local
[JordanPick sources](JordanPick/README.md) supply planar separation.

`Max.Remeshing.MovingPlanarStaticInversionControls` checks all faces and boundary
edges of a translated square split into four triangles at its center.
At half time the fibers of $(1/2,0)$ and $(1,1/2)$ are the center and
the midpoint of the northeast spoke, respectively. The latter belongs
to precisely the two triangles incident to that open edge.

`Max.Remeshing.MovingPlanarEventCover` adapts the verified polynomial sign cover
to the closed unit step using the exact columns $t$ and $1-t$. It checks
an arbitrary sign predicate on every included cell, including endpoint
sections. The original-column adapter restores the constant zero sign
of each identically zero input column.

`Max.Remeshing.MovingPlanarRootCount` counts distinct roots of nonzero rational
polynomials through degree two, globally and strictly inside rational
intervals. Rational sign and square comparisons handle the two roots
of a positive discriminant. A repeated root counts once.
`Max.Remeshing.MovingPlanarRootCoincidence` checks that an isolated column root
is shared by the seed. It cancels the quadratic terms and checks a
rational root when the remainder is affine.
`Max.Remeshing.MovingPlanarCountedEventCover` recomputes this evidence from the
columns and ordered isolators. Every nonzero column root, including
roots outside the step, must be accounted for. The closed-step entry
returns `none` for rejected cover input and `some false` when a verified
cell falsifies the predicate. Its controls forward signs $-1,0,1$ at
the sectors and section of the positive root of $2t^2-1$, and reject
an interval that groups two distinct roots. Event coverage is separate
from the strict-slab boundary leaves.

The moving-ear controls check all 17 positive constant face
determinants and two nonincident contacts at $t=3/8$. The fixed
edge $(0,3)$ passes as a singleton graph, while every cover of the
full registered boundary fails.
`Max.Remeshing.MovingPlanarAlgebraicContact` proves that two segments with
rational affine endpoint trajectories first meet at the positive
square root of $1/2$, with a unique contact point at that irrational time.

`Max.Remeshing.MovingPlanarIsolatedContact` gives parallel noncollapsed edges that
overlap only at $\sqrt{\alpha}$ on the closed unit step $[0,1]$ for
rational $0<\alpha<1$. At $\alpha=1/2$ the pair is disjoint at every
rational time in the step. `Max.Remeshing.MovingPlanarPairEvents` reconstructs
orientation and box columns from a registered nonincident pair and
checks them on the closed step. The controls return `some false` for
the isolated overlap and the contact at time one. They reject an omitted
section and verify a separated collinear pair.

From `proofs/`, run `lake build Max.Remeshing.MovingPlanarControls
Max.Remeshing.MovingPlanarQuadraticControls Max.Remeshing.MovingPlanarAlgebraicContact
Max.Remeshing.MovingPlanarDiskInversionControls Max.Remeshing.MovingPlanarEventCoverControls
Max.Remeshing.MovingPlanarCountedEventCoverControls Max.Remeshing.MovingPlanarStaticInversionControls
Max.Remeshing.MovingPlanarPairEventControls`.

## Velocity coupling

`Max/BackwardEuler/ModalDamping.lean` models a single Fourier mode of a constant-coefficient periodic MAC grid. In physical face phases, the centered stencil has the real diagonal midpoint symbol `A = diag(cos(θₐ/2))`. Let `v` be the unit discrete derivative direction and `β = v · (adj(A) B)`. On either transverse polarization the signed normal current density is `σ β (u × v)` in A/m². Multiplying its component by the corresponding face area gives the current in amperes. Returning the force through the transfer transpose and using the same projector for pressure gives acceleration `−(σ/ρ) β² u`. The derivation permits arbitrary real diagonal factors, including zero. Sampling at the tail introduces a complex half-cell phase and requires its own adjoint. The direct-tail native fixture evaluates that case separately. The periodic mean has its own law because the potential gradient vanishes there. For the unfiltered transfer, scalar damping for every imposed field forces the two projection planes to agree. Reversing the field can leave work unchanged while reversing a nonzero current.

`Max/BackwardEuler/CenteredStencil.lean` derives the midpoint factors and the discrete gradient and divergence on a periodic Fourier mode. A positive face is indexed by its tail cell, including at the seam. The two neighbor averages multiply component `a` on face `k` by `cos(θₐ/2) cos(θₖ/2)`. On a mode with nonzero discrete derivative, exactly one scalar potential amplitude makes the corrected field divergence-free. The fluid projection acts on the input velocity. Electric elimination uses the same projection on the reconstructed motional field. The transposed transfer returns Lorentz force density in N/m³. Dividing by mass density gives acceleration in m/s². The final fluid projection removes its longitudinal component. The Nyquist example has nonzero, oppositely signed face samples on either side of a seam and zero centered average.

`Max/BackwardEuler/ReducedDrag.lean` tests approximate electrical elimination on a periodic gradient mode. A velocity can induce a nonzero voltage that the exact potential cancels on every face. On that mode a scaled inverse can introduce spurious current and heat. A positive inverse can even return mechanical power to the fluid. A coupled caller needs to recompute current continuity and the actual force transferred from the endpoint currents.

`Max/Whitney/TransferredWork.lean` embeds this row in the current certificate with zero ports and motional voltage equal to the negative of `motion u`, the voltage paired with current to compute native mechanical power. For a fixed velocity the squared mechanical power error is at most the checked gap times the conductance-weighted squared voltage norm. The half-inverse fixture attains equality with a gap of 13/16 W and signed power error of −13/8 W.

### One magnetic probe for torque and force

`Max.Whitney.MagneticAreaCertificate` binds the exact circuit's oriented faces to
node locations in a shared Cartesian chart. Each positive face distance
times its registered axis must equal its endpoint displacement. The check
replays currents from the supplied potentials, checks balance at every
original cell, and compares all three rational components of
`∑ Iₑ (r_tail × r_head)`, the doubled current-weighted vector area.
For finite field words, the same receipt links the extracted axis cross
to the segment force with exact replay-current and distance scaling.

When two replays have identical signed nodal inflow in the chart, their
doubled-area difference `Δa` gives a doubled torque difference `Δa × B`
in a uniform field. In an affine field `B(r) = B₀ + G r` the doubled force
difference is `(Gᵀ − tr(G) I) Δa`. The single vector resultant under
`B = (x, y, -2z)` detects every component. For fixed replayed currents,
agreement on that probe is equivalent to agreement of every uniform-field
torque and every affine-field resultant.

The L-shaped routes with two unit resistors give the same uniform-field
resultant at unit current and a torque difference of `e_y` for `B = e_x`.
The affine probe distinguishes them by a force difference of `-2 e_z`.
The two quadratic detours agree on their doubled area and nodal inflow.
In the harmonic-gradient field `(2xz, 0, x² − z²)`, their midpoint
resultants are `(-1, -5/2, 0)` and `(-3, -5/2, 0)`.

```sh
lake build Max.Whitney.MagneticAreaCertificateRegressions
```

### Rigid motion checks for force transfer

`Max.Whitney.TransferRigidMotion` proves the equivalence between preserving the
six assembled resultant and torque readings by transpose and reproducing
three translations and three rotations with the forward rows. Weighted
transpose preserves virtual work when the weights convert force
coordinates to integrated loads. The checked rows also preserve moments
after a common shift of origin. The arithmetic-mean fixture preserves
work and net force and gives torque $1/2$ for a force whose physical
torque is $3/4$.

The Rust checker tests the represented signed components and sparse rows in
the declared chart using bounded exact arithmetic. The caller supplies the
coordinate lift and quadrature and reuses the registered rows in both
actions. Rust regression tests exercise the Lean kernel model's cases.

`Max.Whitney.TransferRigidMotionPeriodic` registers integral period vectors and
one integer image vector per native or target slot. A single assembled
integer system covers all three torque components. With the translation
checks, solving it is equivalent to preserving force and torque for every
load and common origin. A scaled inverse gives an exact criterion using
rational range and modular feasibility. Physical registration and bounded
word replay use the supplied lifted samples.

In the period-four control, both midpoint rows pass the bounded probe
checker separately. Adding their two z-torque equations modulo eight
annihilates the image columns and leaves a defect of four, excluding a
joint chart. A second control passes all six probes with independent
torque corrections `4, -4, 4`, including a reversed sample direction.

```sh
lake build Max.Whitney.TransferRigidMotionPeriodic
```

### Unilateral wrench transfer

`Max.Contact.UnilateralWrenchTransfer` registers a point and a nonzero oriented
normal for each source and target contact. Loads are nonnegative ray
amplitudes. A scatter preserves every such load exactly when its
assembled entries are nonnegative. It preserves the resultant and
torque exactly when its transpose reproduces the six rigid probes.
A scatter with both properties exists exactly when every target wrench
lies in the cone generated by the source wrenches. Its transpose gives
the paired velocity interpolation.

`Max.Contact.UnilateralWrenchTransferGeometry` gives an exact criterion for
parallel, equally oriented normals with independent positive scales.
The target force line must intersect the convex hull of source
positions. For arbitrary normals, a twist with nonnegative work on
every source and negative work on the target certifies exclusion.

`Max.Contact.UnilateralWrenchTransferRegressions` accepts the existing signed
six-probe check at source positions zero and one and target position
two. A unit load scatters as `(-1, 2)`. Duplicate terms with those
same weights at one source instead assemble to a positive coefficient.
A target displaced along the common normal attains the midpoint
wrench despite lying outside the spatial hull. At an oblique midpoint,
the unique force-matching weights `(2/3, 1/3)` give torque
`(0, 1/3, -4/3)`. A twist annihilates the two source wrenches and
reads `-3` on the target, excluding even a signed fit.

```sh
lake build Max.Contact.UnilateralWrenchTransferRegressions
```

#### A common circular friction cone

`Max.Contact.UnilateralFrictionScatter` registers point forces in one Cartesian
frame, with the common normal in the first coordinate. When all sources
and the target have the same positive friction coefficient `μ`, a linear
scatter that conserves the resultant preserves the cone exactly when each
source passes the four loads `(1, ±μ, 0)` and `(1, 0, ±μ)`. These conditions
force its blocks to be scalar identities with nonnegative shares summing
to one. With those shares, point-force torque about a common origin is
preserved for every admissible load exactly when the target is the
weighted centroid of the source positions.

The wider-cone control has target coefficient `1` and both source
coefficients `2`. The blocks sum to the identity and pass all four
loads. On `(1, 3/5, 4/5)`, the first source has squared tangential force
`613/400` against its squared cap `1`.

```sh
lake build Max.Contact.UnilateralFrictionScatter
```

#### Unequal circular friction coefficients

`Max.Contact.UnilateralFrictionCertificate` checks each source block `A` in the
registered frame. For target coefficient `μ > 0` and source coefficient
`ν`, let `J(ρ) = diag(ρ², -1, -1)`. The first row `(a, b, c)` must satisfy
`a ≥ 0` and `a² ≥ μ²(b² + c²)` to keep the source normal compressive.
The remaining condition is a nonnegative multiplier `λ` with positive
semidefinite slack `Aᵀ J(ν) A - λ J(μ)`. Together these conditions
characterize all-load preservation over the reals. The rational replay
requires positive target and nonnegative source coefficients. It checks a
supplied multiplier and nonnegative diagonal Gram factor for each block.
The assembled check also requires the blocks to sum to the identity.
For zero target friction the admissibility theorem reduces to one load
on the normal ray.

An exact rational load can certify exclusion. In the wider-cone example,
the oblique load has zero input slack and source slack `-213/400`, so
every multiplier fails. A second scatter with target coefficient `1` and
source coefficients `3/2` and `2` conserves force with two non-scalar
blocks. The blocks require multipliers `9/16` and `1` respectively, and
both slack matrices are singular positive semidefinite.

```sh
lake build Max.Contact.UnilateralFrictionCertificate
```

#### Exact wrench synthesis and exclusion

`Max.Contact.UnilateralFrictionSynthesis` adds the moment equation to the rational
multiplier replay. For positive target friction, the equation is equivalent
to preserving point-force torque on every admissible load. Force balance makes
it invariant under every common origin shift. The tight normal-axis control
passes with zero slack. Every feasible scatter for that control saturates both
source bounds at `(1, 0, 1)`. Moving the target off-axis makes every real
scatter infeasible.

`Max.Contact.UnilateralFrictionGram` proves the exact real `4 × 4` positive
semidefinite lift for strictly positive coefficients. Linear reconstruction
recovers each source block, including singular and zero blocks, and commutes
with rational casting. `Max.Contact.UnilateralFrictionGramReplay` checks the supplied
rational diagonal factors and tests force and moment on the reconstructed
blocks. The tight replay uses two rank-one Gram matrices and recovers the
same blocks as the multiplier replay. An indefinite Gram with the same
reconstruction fails the diagonal factor check.
`Max.Contact.UnilateralFrictionGramImage` bounds each Gram entry in absolute value by
four times the resulting normal-force entry times that source's coefficient.
Compact sublevels give a closed force and moment image for positive source coefficients.

`Max.Contact.UnilateralFrictionGramDual` checks the computed source adjoints of
one force and moment pair and a strictly negative target pairing. It
excludes every real scatter for the registered data. The tilted two-site
control has two rank-one adjoints and pairing `-3/200`. Changing one pivot
or using the wider site's position as the target rejects the dual.

`Max.Contact.UnilateralFrictionTwoSite` proves the affine reduction for any two
distinct sites. With nonzero normal separation and `0 < ν₀ < μ ≤ ν₁`,
real feasibility implies rational feasibility. The canonical narrow row
uses the chord through two opposite rim requirements. The wide block absorbs
the released force along the normalized site direction. The construction
covers positive, zero, and negative narrow shares. For a positive in-segment
narrow share, nonzero tilt forces strict slack in the normal-axis harmonic
budget. Exact controls at fixed tilted sites admit a midpoint scatter when
the wide coefficient is `9/4` and exclude every one when it is `3/2`.
A second control accepts an exterior target with narrow share `-1/8`.

`Max.Contact.UnilateralFrictionTwoSiteRationality` proves that every real-feasible
two-site input with positive rational coefficients and rational geometry
has rational scatter matrices. Coincident and tangent-separated sites use
scalar blocks. A target beyond the source segment gives one negative share.
`Max.Contact.UnilateralFrictionTwoSiteExterior` uses one rim load to bound a
constant correction. In a singleton interval the endpoint equality forces
the slope length to be rational. The controls include an irrational slope
and a tilted singleton where every feasible scatter saturates both bounds
on `(1, -1, 0)`.

```sh
lake build Max.Contact.UnilateralFrictionSynthesisRegressions Max.Contact.UnilateralFrictionGramDualRegressions \
  Max.Contact.UnilateralFrictionGramImage Max.Contact.UnilateralFrictionTwoSiteRegressions \
  Max.Contact.UnilateralFrictionTwoSiteRationality
```

#### An inclusive energy cap

`Max.Contact.UnilateralWrenchEnergy` checks the assembled scatter in the
registered wrench coordinates. For symmetric metrics, positive
semidefinite slack `gM - TᵀNT` is equivalent to the cap for every signed
target load. A weighted rational Gram checks the full slack, including
zero pivots. A supplied metric orthogonality identity splits the signed
lift's Gram from that of its wrench-kernel perturbations.

A strict exclusion certificate uses a nonnegative wrench lift, rational
Gram factors for the source metric and trace weight, stationarity,
complementarity, and a strict trace gap. The replay proves exclusion
over all real scatters. The endpoint control separates signed fit at `9/10` from
joint exclusion, then accepts a unilateral lift at cap `1` with zero
slack. The duplicate-target control passes both unit-load checks at
`1` and gives slack `-2` on their sum.

`Max.Contact.PositiveZKernel` proves that a singular positive semidefinite
matrix with nonpositive off-diagonal entries and a connected negative
edge graph has a strictly positive generator of its kernel. A positive
chord can destroy that conclusion even when the negative edges stay
connected. This proves the sign-matrix ingredient of the rational
diagonal-metric existence argument.

From `proofs/`, run `lake build Max.Contact.UnilateralWrenchEnergy Max.Contact.PositiveZKernel`.

### Transfer work through a represented solve

`Max/Whitney/TransferSolveBudget.lean` uses the public heat claim's replay current gap to bound the change in work at the true steady current. The solve debit is $\sqrt{\mathrm{gap}\sum_f g_f v_f^2}$. The ledger adds the physical transfer debit at steady current and an outward allowance for drive and endpoint rounding. Fluid work takes the opposite sign from the oriented current–voltage pairing.

The retained cube specializes the ledger to both captured action orders at four current counts per amp and eight voltage counts per volt. Its two electrode half-links consume the decoded forward drives and pass the returned currents to the weak load. The exact solve reports $3/16$ W of heat and $-1/2$ W of fluid work. The full physical target at that steady current is $-1$ W. The $7/8$ W transfer allowance fits the 1 W budget with zero solve and rounding charges. A loose zero-iteration solve passes its ampere tolerance and leaves the work budget unresolved. Both orders report $1/4$ W of oriented work and the replay current error is $3/8$ W in the resistance norm squared.

Run `cargo test --locked --test transfer_solve_budget` from the repository root and `lake build Max.Whitney.TransferSolveBudget` from `proofs/`.

### Capacitor contact resets and event heat

`Max.Contact.ContactHeatRC` proves weighted-mean reset and total energy loss for
a connected contact graph with positive capacitors tied to one reference
and constant positive contact rates. Finite contact paths give decay.
An admitted trajectory follows the source-free RC equations with the stored prestate.
The symmetric witness is a quadratic form on centered charges. The
dissipation equation gives the integral of the named contact's power.
A common quadratic dissipation bound at two rate vectors holds at each
rate on their convex segment.

`Max.Contact.ContactHeatPath` checks the exact three-capacitor controls. The
reset fixes the signed charge transferred by each leaf capacitor, while
left contact heat is $3/8$ or $5/8$ J for two different rate ratios.
A closing delay that vanishes on the simulation clock and remains
$\log(2)/2$ in fast time changes $1/2$ J into $55/128$ J at equal rates.
An interval example
with three contacts exceeds both endpoint heat values at an interior rate.

`Max.Generated.ContactHeatSource` is the extracted integer kernel used at each
lower-triangular entry and for the exact heat products.
`Max.Contact.ContactHeatWords` identifies its successful word results and checked
arithmetic refusals. `Max.Contact.ContactHeatReplay` connects the registered words,
interpreted as exact integers, to the RC matrix and centered heat. The
Rust wrapper checks topology, binds rate order and prestate, and owns the
matrix traversal and readout assembly.
The model provider supplies the physical RC law and simultaneity evidence.

Run these checks from the repository root.

```sh
merci capture check contact-heat
cd proofs
lake build Max.Contact.ContactHeatReplay Max.Contact.ContactHeatPath
```

#### Finite contact schedules

`Max.Contact.ContactHeatSchedule` binds a nonempty ordered schedule of
positive-duration episodes to one graph, capacitance vector, marked
contact and symmetric quadratic witness. Each episode follows its
registered positive rate mode. The sum of the episode heat integrals
equals the initial potential minus the final potential, plus the sum of
potential changes from just before to just after each switch. The
schedule uses the witness on uncentered charges `qᵢ = cᵢ vᵢ` at both
endpoints and switches. A switch that changes total charge can give a
different potential change under the event readout's centered convention.

Matching voltages at every switch makes the episode integrals telescope
to the endpoint formula. The formula holds exactly when the signed
jump sum vanishes. Individual switches can preserve the scalar
potential while changing the voltage.

The four-capacitor controls use two nonproportional modes. An upward
jump and a downward jump each give heat `3/4`. The endpoint drops
alone are `-1/4` and `1` respectively. A sign flip at the switch
preserves the potential, and two nonzero jumps cancel in a three-episode
schedule. Switching two unit capacitors from uniform zero to uniform
one gives zero episode heat and a jump of `4` for a witness whose
centered potential vanishes at both switch states.

`Max.Contact.ContactHeatScheduleReplay` builds the checked mode family from
successful captured lower-triangle equations. Every mode uses the same
registered graph, capacitances, marked contact and decoded witness
words. A two-mode control checks distinct rate words and scales. The
trajectories and their switch voltages are model inputs.

From `proofs/`, run `lake build Max.Contact.ContactHeatScheduleReplay`.

#### Passive switch resets

`Max.Contact.ContactHeatReset` admits a switch when its adjacent episode states
have equal total charge and the stored capacitor energy is nonincreasing.
Charge conservation then holds across the schedule. The stored energy
drop `D` is nonnegative. It represents total reset dissipation when the
reset model accounts for all removed electrical energy as heat.

Marked episode heat plus total reset loss equals the schedule's witness
endpoint drop plus the sum of `D - witnessDrop` over its switches. Here
`witnessDrop` is the uncentered witness potential before minus after.
The endpoint formula holds exactly when that sum is zero. At one reset,
the witness drop equals `D` exactly when stored energy minus witness
potential agrees at the two states. For every passive reset to satisfy
this criterion, that difference must be a constant times total charge
squared, which also suffices. An unmarked positive-rate contact with
distinct endpoints guarantees a passive reset where exactness fails.

`Max.Contact.ContactHeatResetControls` checks averaging resets on a connected
four-capacitor network. One reset removes `3/8` J while the witness rises
by `1/16` J. Two resets from the same prestate share a witness drop of
`1` J and remove `3/2` and `3` J. A two-mode schedule has `51` J of
marked episode heat and `18` J of reset loss, with a witness endpoint
drop of `63` J. Another switch gives loss and witness drop both `6` J.
In a three-episode schedule, corrections of `6` and `-6` J cancel.
Allocating reset loss among contacts requires a reset process.

From `proofs/`, run `lake build Max.Contact.ContactHeatResetControls`.

#### Batching averaging resets

`Max.Contact.ContactHeatBatchReset` proves that each partition average over the
positive capacitor register preserves charge and removes the stored energy
in its discarded voltage deviations. Over one declared region, let $M$
be the total capacitance, $R_a$ and $C_b$ the group capacitances, and
$W_{ab}$ the capacitance of their intersection. Both reset orders yield
the joint weighted mean for every initial voltage exactly when
$M W_{ab}=R_a C_b$ for every overlap. Combining those stages preserves the
total loss under that criterion.

When the two orders agree at a voltage, the row stage dissipates at least
as much when it runs first. The difference is the stored energy in the
voltage direction discarded by both averages. The four-capacitor
checkerboard reaches zero in both orders with total loss 2, while the row
stage loses 2 when first and 0 when second. Other exact controls batch
unequal capacitances and reject a nonfactoring overlap.

From `proofs/`, run `lake build Max.Contact.ContactHeatBatchResetControls`.

#### RC switch processes

`Max.Contact.ContactHeatRCReset` gives each reset a finite source-free trajectory
on the registered graph and capacitances. Its constant per-contact rates
can differ from the episode modes and can be zero for open contacts.
The trajectory starts and ends at the actual adjacent episode voltages.
Total reset heat equals the passive ledger's stored-energy loss.

The marked reset heat is the integral of its own contact power. The
shared witness gives that heat when the exact matrix equation holds at
the reset's rates. For a fixed rate vector, the equation is also necessary
for exactness at every initial voltage and positive duration. Along one
trajectory, the difference between marked heat and witness drop is the
integral of marked power minus witness dissipation. The full schedule's
marked heat equals the witness endpoint drop when the signed differences
sum to zero.

At equal durations, resets with the same initial voltage and Laplacian
have the same voltage path. Their marked heats agree exactly when the
marked conductances agree or the marked voltage difference vanishes
throughout the reset.

`Max.Contact.ContactHeatRCResetControls` uses two parallel contacts with rate
splits `(1, 1)` and `(3/2, 1/2)`. The resets share the Laplacian, voltage
path, duration, endpoints, and total heat of `3/4` J. The marked reset
heats are `3/8` and `9/16` J, and the shared witness drop is `3/8` J.
With the same two neighboring episodes, the marked heats of the two
full schedules are `63/32` and `69/32` J.

From `proofs/`, run `lake build Max.Contact.ContactHeatRCResetControls`.

### Two-bath exterior covariance

`Max.BackwardEuler.TwoBathCovariance` characterizes lossless completions of a complete
signed exterior-input frame with an invertible bath-to-exterior block
and distinct bath variances. A real symmetric rational hot Gram of trace
one and determinant zero has real and Gaussian-rational completions.
Even an unrestricted complex completion needs both identities for that
covariance in the same frame.
Real-rational amplitudes additionally require a square first diagonal.
A separate actual-device identity derives the covariance from a specified
coupling and centered bath second moments.

`Max.BackwardEuler.TwoBathCovarianceWords` verifies the captured frame, determinant,
projector, and square-root checks over the fixed-width words.
`Max.BackwardEuler.TwoBathCovarianceReadouts` proves totality and the exact signed
contractions and denominators. `Max.BackwardEuler.TwoBathCovarianceReplay` relates
those calls to the registered frame, named baths, and three exterior
entries. The Rust wrapper dispatches the column pairs and assembles
the receipt. The standard-library square root proposes a word that the
captured checker validates independently.

`Max.BackwardEuler.TwoBathCovarianceObstructions` gives an exact Gaussian-rational
amplitude criterion for two-mode Hermitian Grams. It also exhibits two
obstructions to extending automatic Gaussian-rational feasibility.
A Hermitian two-mode Gram and a real three-mode Gram can each require
the scalar norm $1/3$, which is not a sum of two rational squares.

Run these checks from the repository root.

```sh
cargo test --locked --lib replay::two_bath_covariance::
merci capture check two-bath-covariance
cd proofs
lake build Max.BackwardEuler.TwoBathCovarianceReplay Max.BackwardEuler.TwoBathCovarianceObstructions
```

#### Signed returns after fresh-bath calibration

`Max.BackwardEuler.BathReturnCalibration` fixes the signed exterior-input columns
and compares the joint output covariance over diagonal fresh-bath
variances. In the real lossless model, equality leaves one sign per
bath-input column. For two baths with an invertible bath-to-exterior
block and distinct ordered nonnegative variances, equality of the
existing exterior covariance already gives that full calibration
equivalence for completions of the same frame.

For a fixed reference device with exterior outputs returned unchanged,
the second signed exterior response matrix recovers the effective bath
return. The checker needs a left inverse for the bath-to-exterior
coupling and a right inverse for the exterior-to-bath coupling. With
bath preparation `P`, a wire `S` matches the reference wire `R` at
every echo exactly when `P * S = R`. An invertible `P` determines
`S` uniquely. The diagonal sign matrices are self-inverse.
On the identity return, one coherent reference pulse can excite every
bath and identify all signs under the same coupling hypotheses.

The four-port control has the same fresh calibration and second-pass
exterior powers $1$ and $49/625$ under a shared coherent unit pulse
with both arms returned. Terminating the exterior arm gives opposite
signed amplitudes of magnitude $16/25$ and equal power. For reciprocal
completions in the same signed basis, a nonzero exterior coupling in
each bath column fixes each sign. With varying bath dimension, lossless
delay lines can agree on an arbitrarily long prefix of signed exterior
echoes and then disagree on the next echo.

```sh
lake build Max.BackwardEuler.BathReturnCalibrationRegressions
```

#### Correlated feeds after fresh calibration

`Max.BackwardEuler.BathCovarianceComposition` propagates the actual centered bath
covariance in a common signed input basis with quiescent exterior
inputs. Two fresh-equivalent orientations of a lossless device give
the same full output covariance exactly when their relative signs
agree on every nonzero covariance entry. Fresh calibration alone
determines that covariance exactly for diagonal feeds in this basis.
A left inverse on the observed bath columns supplies the converse
for a projected output. Re-encoding both the feed and the coupling
preserves the output covariance.

Pairwise sign comparisons suffice exactly when they join the endpoints
of every nonzero covariance entry by a path. A full-support rank-one
feed detects all relative orientations, with one common flip invisible.
The exact two-mode control mixes independent centered inputs of variances
$1$ and $2$. Two downstream lossless completions with identical fresh
calibration then give exterior variances $2$ and $674/625$ on the same
correlated feed.

```sh
lake build Max.BackwardEuler.BathCovarianceComposition
```

#### Partial covariance readouts

`Max.BackwardEuler.BathCovarianceReadout` expresses the change in joint projected covariance
as twice the sum of signed covariance tensors across the relative sign cut.
The known comparisons restrict the cut to unions of connected components.
In a positive-definite three-mode control, every off-diagonal covariance
has a nonzero projected tensor. Flipping the first mode changes the full
covariance and leaves the joint projected covariance `[[4, 6], [6, 10]]`
unchanged.

`Max.BackwardEuler.BathCovarianceComparison` gives the uniform criterion over all starting
sign assignments. The comparison graph must join the endpoints of each
nonzero feed entry whose projected tensor is nonzero. Four starting
orientations isolate the coefficient of any one crossing pair. Two
calibrations can share a noisy report of one projected entry exactly
when that absolute cut entry fits the raw error allowance.

`Max.BackwardEuler.BathCovarianceReadoutSeparation` proves that one variance with
positive integer row weights separates the distinct covariances of any
fixed finite family of symmetric feeds, including a fixed feed's sign
orbit. The row can depend on the family. For any prescribed rational
scalar row in three modes, a positive-definite feed hides a predetermined
single-mode flip.

`Max.BackwardEuler.BathCovarianceDifferenceReadout` reconstructs a symmetric covariance
from its registered diagonal and the joint covariance of differences
against one anchor mode. The readout has a constant-vector kernel.
For $n$ modes, its $n-1$ projected coordinates are necessary for
uniform recovery on a whole fixed-diagonal symmetric class.

```sh
lake build Max.BackwardEuler.BathCovarianceComparison Max.BackwardEuler.BathCovarianceReadoutSeparation \
    Max.BackwardEuler.BathCovarianceDifferenceReadout
```

### Steady response to a change in drive

`Max/Heat/SteadyDriveResponse.lean` keeps the ordered faces, conductances, electrode potentials and port injections fixed. Let $\Delta m$ be the change in motional voltage, $\Delta i$ the change in steady current and $\Delta p$ the change in cell potential. For any balanced current $j$, the graph Green identity gives $\langle\Delta i,j\rangle_R=\Delta m^T j$ in the resistance metric $R$. The current $\Delta i$ is itself balanced. For $r\ge0$, $\|\Delta i\|_R^2\le r$ is equivalent to $(\Delta m^T j)^2\le r\|j\|_R^2$ on every balanced direction.

The exact heat change is $\|\Delta i\|_R^2+2\Delta m^T i_0+2\Delta p^T q$, where $i_0$ is the original steady current and $q$ the fixed ideal-port inflow. Adding a free gradient $B^T v$ to the drive and subtracting $v$ from the potential preserves the current and heat. Its signed mechanical power change is $-v^T q$.

`Max/Heat/SteadyDriveBudget.lean` derives the response bound from a uniform transfer bound when the signed drive discrepancy and the current metric comparison hold on the balanced circuit directions in the registered coordinates. It transports the public steady heat enclosure to the replacement drive. The original replay error is resistance-orthogonal to the balanced drive response, so their squared errors add exactly. Transporting the public replay heat interval uses the resistance radius $\sqrt{\mathrm{gap}+r}$.

`Max/Heat/SteadyDriveWork.lean` adds the direct drive work at the old steady current, the response work against the new drive, the old solve debit and a rounding allowance. The direct term has its own evidence when ideal ports carry current.

The three-electrode regression has zero drive-change pairing at the original steady current. Re-solving changes the certified heat from 4 to 6 W and mechanical power from $-4$ to $-6$ W. A separate gradient-drive regression with a fixed 1 A ideal port preserves the 1 W heat and increases mechanical power and ideal-port input by 1 W each. The combined regression exercises both debits with observed squared resistance errors of 1 W from the loose solve and 4 W from the drive response. Their sum is 5 W. The transported heat enclosure contains the reference value of 9 W, and the work ledger bounds the signed difference between reported $-2$ W and reference $-9$ W.

Run `cargo test --locked --test steady_drive_response` from the repository root and `lake build Max.Heat.SteadyDriveResponse Max.Heat.SteadyDriveBudget Max.Heat.SteadyDriveWork` from `proofs/`.

### Steady replay after resistance edits

`Max.Heat.SteadyResistanceUpdate` keeps the original face identities,
incidence, prescribed voltage offsets, and ideal-port inflows. A unit
voltage on one face of the old circuit gives a balanced response `u`
by subtracting the base steady replay. The two original cell scans
verify that its resistance pairing with any balanced current `j` is
the face evaluation `j(e)`.

For a resistance change `δ` on face `e`, the replacement resistance
must be positive. The response leverage `ℓ = u(e) = H_old(u)` lies
between zero and the old conductance on that face, which guarantees
`m = 1 + δℓ > 0`. If `i₀` is the old steady current, the new one is
`i₀ − a u`, where `a = δ i₀(e)/m`. The same combination of the two
old potentials reconstructs a steady potential on the edited circuit.
The signed steady heat change is
`δ i₀(e)²/m − 2 a ⟨i₀,u⟩_old`. For nonzero affected current, zero
port inflows give the opposite sign to the edit and zero prescribed
voltage offset gives the same sign. The edited resistance energy of
the current change is `δ² i₀(e)² ℓ/m`.

`Max.Heat.SteadyResistancePatch` verifies simultaneous edits at distinct
original face indices. For the old unit responses `u_i` it uses
`L_ji = u_i(e_j)` and the diagonal edit matrix `D`. The small system
`(I + L D) x = i₀|_edited` solves for the new currents on the edited
faces. The positivity of the entire new resistance metric proves
bijectivity, including for dependent response columns and mixed signs
of the edits. The exact check validates every old steady replay on
all cell rows and checks each small-system equation. Acceptance
reconstructs the new potential and the full steady face replay. With
the old responses already bound, checking the small system uses
`k²` response products for `k` edited faces. Materializing the new
potential or current uses a linear combination of `k` columns.

`Max.Heat.SteadyResistanceUpdateControls` checks a face whose current is
fixed by its port, an empty patch, and two identical resistance
increases giving heat changes of `−2/3` W under voltage drive and
`+2/3` W under port drive. A second two-face family changes both
resistances from one to a common `r > 0` under opposing voltages.
Each isolated denominator is at least one half, while the joint
heat increases from `2` W to `2/r` W as `r` decreases toward zero.
Adding two isolated corrections misses the coupled solution and
fails the exact check. A mixed-sign update of original faces `2` and
`0` in that order checks the full face replay and rejects a reduced
solution with the edited currents swapped. Face `1` keeps its
resistance while its current changes from `−1` A to `−6/7` A.

The native path starts at `Circuit::prepare_resistance_patch` and
borrows its original face order. `Max.Generated.ResistancePatchSource` captures
public preparation, original circuit projections, every admission and
coupling loop, and both public reads. The adapter interprets the
stored binary64 conductances as their raw words at the one `to_bits`
site. Scratch allocation success or refusal is an external input.
The captured constructor checks input shapes and scales before
consulting the allocation outcome. It maps allocation refusal to
`Allocation` and passes allocated rows into admission.

`Max.Heat.ResistancePatchConductance` identifies every accepted stored
conductance with its positive dyadic count. `Max.Heat.ResistancePatchAdmission`
checks all original outflow rows for the declared base replay and
each homogeneous one-volt response. The cell increments are stored
in consecutive columns of the original cell order. The coupled
verifier requires the same distinct original face IDs in the same
slots. For conductance, voltage, resistance-edit and current
denominators `G, V, D, X`, the exact integer test is
`x_j D G V + Σ_i d_i x_i U_i(e_j) = I(e_j) D X`, where `I` and
`U_i` are the base and unit current numerators over `G V`.
The proof covers the signed row subtotals, full coupled verification
for every supplied witness, and totality of the accepted in-range
reads within the native integer widths.

`Max.ResistancePatchSound.acceptance_sound` connects both public
successes. The replay is steady on the original incidences with
positive edited resistances and the declared load. Each edited
coordinate equals the proposed current, every original coordinate
can be read, and original conductances agree with their exact stored
words. The certificate uses supplied electrode voltages, oriented
motional voltages and port inflows. Witness storage adds one face ID
and one original-cell potential column per cached response, plus one
integer pair per edit. Preparation uses one scratch row per cell.

The Rust controls check the two simultaneous-edit examples above,
a coupled two-cell cycle, one-ULP conductance mismatch, reversed
orientation with stale responses, a transposed response table,
isolated and gauge rows, and a 64-response wide-count replay. Run
`cargo test --locked --test resistance_patch` and
`max-proof-extract check resistance-patch` from the repository
root. Build `Max.Heat.SteadyResistanceUpdateControls` and
`Max.Heat.ResistancePatchSound` from `proofs/`.

### Identifying a harmonic ladder with feedback

Each length-n [ladder](Max/Heat/HarmonicLiftSeparation.lean) has the same
terminal response and the same heat under any fixed drive. An experiment
returns one bit, whether the balanced state lies on a common dyadic grid.
Assume a single unknown ladder and exact answers. Batches have fixed
capacities, with the next probes chosen after seeing the preceding answers.

| Probe family | Necessary and sufficient budget for identification |
| --- | --- |
| Positive integer edges XY and YZ, X fixed at one and Z at zero | At least 2ⁿ − 1 probes in total, for every batching schedule |
| Arbitrary integer drives on the three terminals | Sum of ⌊log₂(k + 1)⌋ over batches of capacity k at least n |
| X and Y free, Z grounded, edges from one to X and from X and Y to ground | Same as integer drives, even with at most 4n + 6 bits per positive conductance |

The [two-edge test](Max/Heat/HarmonicLiftExterior.lean) accepts at most
one ladder. The divider can test any prefix. For a batch of k probes, ask
about all but one of the possible continuations of length ⌊log₂(k + 1)⌋,
shortening that length if fewer digits remain. All negative answers
identify the omitted prefix.
Keep the divider topology fixed and vary its conductances between probes.
One batch needs 2ⁿ − 1 tests and sequential feedback needs n. The two-edge
family fixes X, so the comparison between families establishes no minimum
edge count for other topologies.

The [lower bound](Max/Heat/BatchedProbes.lean) tracks complete binary
subtrees that remain after a common transcript. Even two batches of two
[integer drives](Max/Heat/HarmonicLiftBatches.lean) cannot identify a
three-digit ladder. The [exact budgets](Max/Heat/HarmonicLiftFeedback.lean)
count experiments only. Build with `lake build Max.Heat.HarmonicLiftFeedback`.

### When ladder readings can fail

Allow u visible erasures and t hidden bit errors across the whole run.
Each repetition occupies a new position. For N = 2ⁿ > 1 possible ladders
put d = u + 2t + 1. At length zero no experiment is needed.

| Design | Worst-case experiments |
| --- | --- |
| One batch in any of the three families | Exactly (N − 1)⌈d/2⌉ + ⌊d/2⌋ |
| Sequential two-edge experiments | Exactly N(t + 1) + u − 1 |
| Sequential integer drives or bounded divider | At most (r + t)(b + t) + u whenever n ≤ rb |

For [one batch](Max/Heat/HarmonicLiftRobust.lean), ask about one ladder
⌊d/2⌋ times and every other ladder ⌈d/2⌉ times. Each pair differs in at
least d positions. A [tree argument](Max/Heat/RobustProbes.lean) proves
that testing entire prefixes cannot lower this budget.

[Sequential strategies](Max/Heat/AdaptiveProbes.lean) track the number of
errors each candidate could still explain. With prefix tests, guess up to
b digits and confirm the full prefix up to t times. A rejected block costs
the adversary at least one error. Retry erased probes. For a 100-digit
ladder with one hidden error and no erasures, ten blocks of ten digits
give a budget of 121 experiments. The [divider strategy](Max/Heat/HarmonicLiftAdaptive.lean)
keeps the 4n + 6 bit bound on each conductance. These are worst-case
identification guarantees. They do not supply an executable decoder.

For one hidden error [the optimum](Max/Heat/HarmonicLiftOneLie.lean)
for integer drives and the divider is n + u + e, where e is the smallest
nonnegative integer with e(e − 1) ≥ 2n. For n = 100 and u = 0 the exact
budget falls to 115. Guess up to e − 1 digits, then confirm once. Upon
acceptance reduce e by one. Upon rejection the error is spent, so read
the unconfirmed suffix again. The [matching adversary](Max/Heat/TreeLies.lean)
keeps an entire sibling subtree alive after a negative answer. This limits
the length of each run of probes that splits the remaining fresh tree.
Build with `lake build Max.Heat.HarmonicLiftOneLie`.

### Two hidden errors with feedback

For n > 0 put γ = √(3 + √5) and d = (√5 − 1)/4. With u erasures the
[optimal budget](Max/Heat/HarmonicLiftTwoLies.lean) for mixed integer
drives or either divider family lies in

    n + u + ⌈γ√n + d⌉  through  n + u + ⌊γ√n⌋ + 5.

The gap between these closed-form bounds is at most four. The
[exact test](Max/Heat/HarmonicLiftMinimax.lean) for a uniform start
is existence of a positive rolling schedule in the budget left after
subtracting u. At n = 100 the optimum is 126 + u. At n = 0 stop
immediately, even when u exceeds the entire budget.

The [adversary](Max/Heat/TreeTwoLies.lean) replies no on successive
splits of the fresh subtree. Before the first probe constant on a
full-height remainder, every original leaf still has a lie left.
After that probe a fresh subtree survives. Together these observations
bound the affordable height at overhead e by L(e), where L(0) = 0 and
L(e+1) is the largest height affordable with one lie in L(e)+e+1 probes.
The [quadratic envelope](Max/Heat/TwoLieEnvelope.lean) yields the lower
endpoint. The recurrence alone gives no strategy.

The [rolling strategy](Max/Heat/HarmonicLiftRolling.lean) keeps certified
and tentative prefixes of remaining heights m and h. Outside the tentative
one, all live candidates must answer truthfully. Guess a block of digits
and check the extension. Yes certifies the previous tentative prefix.
No leaves one possible lie inside that previous prefix and none outside.
This mixed exit costs at most max(m+1, h+e) when 2m ≤ e(e−1).
The [block rule](Max/Heat/RollingBound.lean) chooses ⌈√((3−√5)h)⌉ digits
for h > 0. A [finite schedule](Max/Heat/HarmonicLiftRollingFits.lean)
can use other widths. [Integer replay](Max/Heat/RollingSchedule.lean)
checks both rejection costs at each step and the final singleton check.

Allow a [recheck](Max/Heat/RollingRecheck.lean) before guessing another
digit. [Normalization](Max/Heat/RollingNormalization.lean) proves that
this never improves a uniform start. More precisely, at ordered heights
h ≤ m a budget k admits a plan only with rechecks exactly when
0 < h < m, k = m+2 and the uniform height h admits a positive-width
plan in k−1 questions. At (m,h) = (4,1) this saves the seventh question.
With one more question of outer slack, replace a recheck by guessing one
bit and shorten the uniform continuation by one digit. Every nonterminal
successor already has that slack.

The [inverse table](Max/Heat/RollingCapacity.lean) indexes each row by
the gap g = m−h at fixed overhead q = k−h. A missing entry rules out
even h = 0. An entry a admits exactly the heights 0 through a. Sweeping
the gaps downwards consumes each candidate width at most once per row.
Up to overhead q this takes O(q²) arithmetic operations and O(q) live
entries. At zero gap the capacities at 25 and 26 are 98 and 106.
The [synthesizer](Max/Heat/RollingCapacityPlan.lean) retains O(q²)
entries and reads the rows backwards. Choose the first width whose
acceptance can fit the remaining digits. Smaller widths only ease the
rejection tests. Its failure rules out every positive-width schedule
at that budget. For 100 digits in 126 questions it returns 22 widths.
The 18-width certificate below meets the same budget.

[Extraction](Max/Heat/HarmonicLiftExtraction.lean) proves necessity
against unrestricted play. Suppose a height-m block is live, its
height-r subblock is heavy and a nested height-s subblock is fresh.
Any win in k questions yields a plan allowing rechecks in k + (r−s)
questions at the preceding checkpoint (m,r). The proof charges guesses
already made. If a query preserves the parent of the fresh block,
move the check back one guess. A separate induction handles a query
that leaves the sibling of the fresh block entirely truthful.
At s = r the plan is also sufficient when the outer block contains
every live leaf, the inner block contains every heavy leaf and weights
are at most three. At a uniform root normalization removes every recheck.

[One guess later](Max/Heat/HarmonicLiftFirstGuess.lean), when s = r−1
and these blocks describe the weights exactly, a win in k questions is
equivalent to a positive plan at (m,r) in k+1. For any specified first
child, its rejection alone decides whether both answers fit. Build with
`lake build Max.Heat.HarmonicLiftFirstGuess Max.Heat.HarmonicLiftMinimax`.

The [mixed cost](Max/Heat/HarmonicLiftMixed.lean) is exact when every
outer leaf is still possible and every inner leaf can absorb one lie.
For m > 0 take the least e satisfying the inequality above. If the inner
prefix is proper, the opposite outer child remains live. That child and
the inner subtree force both terms of the maximum. At m = 2 the costs
for h = 2, 1 and 0 are five, four and three. Charging a full restart
after a delayed rejection would lose this distinction.

In fact, the opposite outer child and the inner subtree suffice. Holes
elsewhere leave the cost unchanged, including the additive erasure cost.
This gives a [dominance rule](Max/Heat/HarmonicLiftAncestor.lean) for
two-error states. Suppose the weight-three leaves form a subtree, the
opposite outer child is live and a proper prefix covers every leaf of
weight at least two. Tighten that prefix as long as it still covers all
those leaves. Rejection has the same mixed cost and acceptance can only
remove candidates or reduce their allowances. Thus a nested search can
skip ancestors strictly above its middle prefix. Checks between the
middle and fresh prefixes are still relevant.

### Fragmented one-lie search

Call a candidate heavy if it can absorb a lie. At full height-m support
and budget m + 1, [localization](Max/Heat/HarmonicLiftLocalization.lean)
reduces play to the longest common prefix of all heavy words if it is
nonempty and proper. The restricted game gets m questions. Any probe
splitting that prefix leaves a heavy candidate and the full opposite
half on rejection.

[Two disjoint heavy blocks](Max/Heat/HarmonicLiftConsecutive.lean) of
heights r − 1 and r − 2 force the full heavy height-r budget, regardless
of the other candidates. Orienting each cut away from one survivor
preserves both replies and turns two equal heavy arms into a single tree.
For a heavy child and a heavy quarter in its sibling, the
[exchange](Max/Heat/HarmonicLiftPeel.lean) covers the other regime.
The height-r ancestor must contain every heavy candidate and the
opposite top half must remain live. If r fits at overhead e − 1
but m needs e, and r + e ≥ m + 2,
every first move winning in r − 1 + e probes can be replaced by asking
the whole heavy child. Only its rejection needs further analysis.

For the [shell and island](Max/Heat/HarmonicLiftShell.lean), all words
of length m are live. Write B(j) for the height-j subtree on the zero
path. The heavy leaves form B(r) outside B(a), together with B(s),
where s < a < r ≤ m. The [exact budget](Max/Heat/HarmonicLiftFragmentExact.lean)
holds for every represented and selectable prefix model. At the least e
with m ≤ e(e−1)/2, take the [threshold test](Max/Heat/FragmentPlan.lean)
between max(m+1,r−1+e) and max(m+1,r+e). Each visible erasure adds one.

Above b = (e−1)(e−2)/2, a saving requires a single shell sibling.
At r−1+e probes any winning first probe must [split it](Max/Heat/HarmonicLiftForced.lean).
At r+e probes a whole-sibling query is affordable.
Follow negative replies to a heavy block of height b−1. The
[terminal obstructions](Max/Heat/HarmonicLiftTerminal.lean) force
s+2 ≤ b and m+3 ≤ b+e. Conversely, [halving](Max/Heat/HarmonicLiftHalving.lean)
then testing the remaining block gives a strategy. Below the boundary
or at equality, exchange and localization reduce the critical case
to this same test one overhead lower. The [first move](Max/Heat/HarmonicLiftFragment.lean)
and both continuation bounds survive arbitrary reductions in weight.
Optimality uses the original full state.

[A control outside the family](Max/Heat/HarmonicLiftFragmentControl.lean)
shows why the geometry matters. Start with all sixteen leaves live and
twelve heavy. Heavy leaves 0 through 3 and 8 through 15 cost eight probes.
Moving the heavy set to 0 through 5 and 8 through 13 costs seven. Both
have the root as heavy ancestor and require 100 transcripts at seven.

[`max_arith::plan_fragment(m, r, s, a)`](../crates/max-arith/src/fragment.rs)
returns the optimal count and the first prefix relative to B(r).
The three suffixes are empty, `1` and `10`. Heights are u32. The scan
adds successive integers in u64, using constant space. Malformed tuples
return `None`. The [extraction](Max/Generated/FragmentSource.lean) and
[refinement](Max/Heat/FragmentCapture.lean) prove totality, optimality
and both continuations, including for bounded dividers. A caller still
needs to track the actual state. At (4,4,0,3), rejection of `10` leaves
five heavy words spanning both halves, outside the four-height family.

From the repository root run `merci capture check fragment`. From this
directory run `lake build Max.Heat.FragmentCapture Max.Heat.HarmonicLiftFragmentControl`.

### When a single missing leaf matters

Take a prefix of positive height b with one impossible leaf and every
other leaf truthful. At least one candidate outside can absorb a lie.
[The lower bound](Max/Heat/TreeVacancy.lean) rules out b questions.
At b + 1 the [exact test](Max/Heat/HarmonicLiftVacancy.lean) has two
conditions. The outside game alone must fit in b, and its only candidate
with spare lies must have exactly one. Test the prefix. On acceptance,
that candidate is now truthful. Ask for the sibling away from the hole
at each step to use the vacant place without needing a union query.

For example, in lexicographic order the weights (2,0,0,0,1,1,1,1)
require four questions by the mixed bound. Moving one truthful candidate
gives (2,1,0,0,1,1,1,0). Three now suffice. The outside pair costs two
questions and one missing leaf in the opposite half makes room for
the survivor. Both states have demand eight at budget three.

### Several missing leaves

For a [fragmented truthful prefix](Max/Heat/HarmonicLiftVacancies.lean)
of height m, suppose each exterior candidate can absorb at most one lie.
At budget m + 1 without erasures, `first_move` permits a probe constant on
the prefix. If the exterior alone fits in m, `membership` lets us test the
prefix itself. It remains to solve the truthful interior together with
the exterior candidates that could absorb a lie, now truthful, in m.

Suppose there are 2^h such survivors and their truthful game fits in h.
Then `exact_budget` characterizes the remaining test by a local saving.
Find an empty subprefix of height h, or a subprefix of height d > h whose
interior alone fits in d − 1. When the interior and survivors together
fill all 2^m slots and m > 0, `saturated_budget` also proves the exterior
budget is necessary.

For example, take leaves 0 through 7 truthful except for two holes.
Leaves 8 and 9 each have weight two. All other leaves are impossible.
Both placements (0,2) and (0,4) have demand 16 at budget four. The first
leaves two live words in a quartet, so one question suffices there. The
second leaves three in each quartet and no empty pair. Four questions
suffice only for the first placement.

For arbitrary truthful supports, [demand](Max/Heat/HarmonicLiftFrontier.lean)
is an exact summary. On the path of negative answers, a probe with j
questions left after it reserves 2^j slots for its yes branch. The final
candidate costs one slot. A subtree exports the least total reservation.
Empty and live leaves cost zero and one. `merge` allocates the slots to
the two children with one recursive call per bit. A demand D fits in k
probes exactly when D ≤ 2^k.

At the root it suffices to compare the sum of the child demands to 2^k.
Inside the tree, merging 4 and 1 gives 5, while merging 3 and 2 gives 6.
Thus exteriors {8,9,10,11,12} and {8,9,10,12,13} both cost three probes
alone but cost three and four respectively beside {0,1,2}.

The [policy](Max/Heat/HarmonicLiftFrontierPolicy.lean) descends through
the larger child until that child fits the remaining budget, then asks
for it. Uniform regions can be skipped. Equal demands are interchangeable
in every truthful exterior, and a sibling distinguishes any unequal pair.
`membership_demand` decides the residual above when the one-lie exterior
alone fits in m. It leaves that prerequisite to the caller.

Build with `lake build Max.Heat.HarmonicLiftTwoLies Max.Heat.HarmonicLiftAncestor Max.Heat.HarmonicLiftVacancies Max.Heat.HarmonicLiftFrontierPolicy`.

### How many truthful candidates always fit?

The [Fibonacci threshold](Max/Heat/HarmonicLiftFibonacci.lean) is exact
when only the height m and a candidate cap N are known. Every such
support fits in k probes iff m ≤ k or N < F(k+3), with F(0) = 0 and
F(1) = 1. At every height above k, the smallest counterexample has
2, 3, 5, 8, 13, 21, … leaves for budgets starting at zero.

The proof assigns a lower bound on leaf count to each demand. A fork
can charge at most the sum of its children's charges. Crossing 2^k
costs at least F(k+3) leaves. Joining the previous two extremal trees
makes their demands sum to exactly 2^k + 1, attaining the bound.
The first fork joins two singletons.

Build with `lake build Max.Heat.HarmonicLiftFibonacci`.

### Building a truthful prefix plan in Rust

[`PrefixDemand`](../crates/max-arith/src/prefix.rs) summarizes a binary
subtree of height at most 63. Start with `uniform(height, live)` on each
known empty or full block. Fold equal-height siblings with
`left.join(right)`. Keep the parent summary and cache the returned
`PrefixStep` at that fork. Read `probes()` for the exact worst-case cost.
The height limit keeps the full demand 2^63 representable in a u64.

From the root, `Done` means zero or one candidates remain. Append the bit
on `Descend` and continue at that child. On `Ask`, append the bit and test
the resulting prefix. A full non-leaf asks for its zero child. After a
yes restrict to the selected region. After a no replace it with an empty
block and update the ancestors. Each join uses constant space, with two
scans of at most 63 steps. The caller owns the trie and validates any
uniformity assumptions.

[The captured constructors](Max/Generated/PrefixSource.lean) and
[their refinement](Max/Heat/PrefixCapture.lean) cover the height errors,
both scans and the compositional policy. `uniform_plan` and `join_plan`
build the invariant. `Plan.optimal` and `Plan.winning` give the exact
budget and both winning replies for represented, selectable prefixes.

From the root run `merci capture check prefix` and
`cargo test -p max-arith prefix::`. From `proofs/` run
`lake build Max.Heat.PrefixCapture`.

### Why a one-lie exterior needs more than the truthful score

A [trace](Max/Heat/HarmonicLiftAdversarial.lean) records which lists of
truthful cut bounds a subtree can meet, with a final residual bound.
Each bound permits skipping or removing a prefix whose surviving leaves
fit that demand. Interleave the two children's traces in order. A later
cut can also take both remaining pieces together.

For an exterior where each candidate can absorb at most one lie,
[`factor`](Max/Heat/HarmonicLiftAdversarialContext.lean) separates an
interior trace from an exterior schedule. A local cut's yes reply uses
the last lie of every surviving outsider. The resulting game is truthful.
Trace inclusion for lists up to the budget and residual bounds zero or
one suffices for one-sided substitution. The schedule still requires
exterior strategies, and trace interleavings can grow exponentially.

For [one outsider with a lie](Max/Heat/HarmonicLiftAdversarialPoint.lean)
at positive budget k the bounds are 2^(k−1)−1, …, 1, 0, ending with
no residue. At budget zero the list is empty. With outsider 8, truthful
leaves {0,1,2,3} lose at three probes, while {0,1,2,4} win. Both sets
have demand four. `relocation` generalizes this separation to moving one
leaf of any full block of height m ≥ 2 into its empty sibling.

Build with `lake build Max.Heat.HarmonicLiftAdversarialPoint`.

### Checking a rolling schedule in Rust

[`max_arith::verify_rolling_schedule`](../crates/max-arith/src/rolling.rs)
takes the digit count, budget before erasures and a slice of block widths,
all in u32. Only the sequence of affirmative checkpoints is supplied.
The verifier checks positive progress, both rejection costs, exact
exhaustion of the digits and the final check. It widens products to u64.
It uses constant extra space and makes a single pass. For example,
`verify_rolling_schedule(4, 11, &[2, 1, 1])` succeeds. Widths `[2, 2]`
need 12. A rejection concerns only the proposed schedule.

The [captured scan](Max/Generated/RollingSource.lean) terminates on every
input. [Refinement](Max/Heat/RollingCapture.lean) proves its success
condition equivalent to integer replay. Every accepted list with
u32 digit count and budget has an Aeneas slice with those exact widths.
Storing it in Rust also requires enough address space and memory. The
[experiment theorem](Max/Heat/HarmonicLiftVerified.lean) applies acceptance
to mixed drives and bounded dividers, including the 100-digit certificate
at 126 + u. For query families that represent and select prefixes,
`certificate_iff_win` gives the converse too. A winning strategy exists
exactly when some slice succeeds. The synthesized widths themselves
give such a slice. For a successful replay at positive overhead,
`optimal` also certifies leastness if the preceding capacity falls
short. At 100 digits the preceding row covers only 98, so
`hundred_optimal` gives exactly 126 + u for bounded dividers.
Running the experiments and decoding their answers remain separate tasks.

From the repository root run `max-proof-extract check rolling` with the
pinned tools. From this directory run `lake build Max.Heat.HarmonicLiftVerified`.

### Where the three-height strategy loses a probe

Consider four digits. Two yes answers to `0` and `0000` leave weight
three on `0000`, two on the other seven words under `0` and one on
the opposite half. A [checked strategy](Max/Heat/PrefixExchange.lean)
wins in seven more probes by asking `00` first. Six probes cannot
cover the 79 possible transcripts required by the live words.

Neither the middle prefix `0` nor the heavy singleton `0000` can start
a seven-probe strategy. Yes to `0` needs 71 transcripts in 64 slots.
No to `0000` needs exactly 64, but none of the 31 prefixes divides
that demand evenly. This refutes the proposed first-move restriction
on all nested states. The uniform-start theorem above explains why
this reachable state does not force a larger initial budget.

From the uniform four-digit start the [exact cost](Max/Heat/HarmonicLiftFour.lean)
is 11 + u for mixed drives and both divider families. The rolling schedule
`[2, 1, 1]` proves sufficiency. For necessity, test the answer volumes
at ten probes. Whenever both replies fit, a negative reply advances
to the next of five states. No question survives the last test. The
proof checks each possible heavy half and quarter, the empty prefix
and the probe that accepts nothing.

Build with `lake build Max.Heat.HarmonicLiftFour`.

### Exact transcript histories

The [height-indexed trie](Max/Heat/PrefixHistory.lean) represents one
physical word length. An unsplit node gives the weight of its entire
block. Each recorded probe has a length proof. A reply charges exactly
the inconsistent candidates, clipping at zero. Starting from t+1, a word
survives precisely when it has the required length and disagrees with at
most t readings across the entire history. Erasures leave the trie alone.

A probe of length d adds at most 2d nodes. Thus q probes from a uniform
start need at most 1+2qn nodes at height n. Normalization merges equal
uniform siblings and gives identical keys exactly for identical physical
weight functions. Reordering recorded question-answer pairs keeps the
key, even though an adaptive policy may never ask them in that order.
This bounds storage along one play. It does not bound the number of plays.

Charging the exterior can traverse existing nodes. The
[volume calculation](Max/Heat/PrefixHistoryVolume.lean) counts the
compatible answer strings of one word per uniform block, multiplied
by the number of physical words in the block. At horizon zero a volume
of zero means an impossible history and one means a unique survivor.
At any horizon k a volume above 2^k rules out every binary strategy.

Build with `lake build Max.Heat.PrefixHistoryVolume`.

[Adjacent binomial coefficients](Max/Heat/PrefixBall.lean) compute each
block's demand in at most k coefficient updates, with a direct power of
two for weights above k. The [prefix symmetry](Max/Heat/HarmonicLiftOrbit.lean)
inside each uniform block preserves the whole game, including erasures.
It suffices to try one suffix per depth there. After q replies from a
uniform start, the [representative list](Max/Heat/PrefixHistoryOrbits.lean)
has length at most n + 1 + qn². Different representatives may still
be equivalent.

Build with `lake build Max.Heat.PrefixHistoryOrbits Max.Heat.PrefixHistoryVolume`.

[Policies](Max/Heat/PrefixHistoryPolicy.lean) check both children of
every query. Leaves may stop, read a truthful suffix or invoke the
mixed one-lie bound. A [refutation](Max/Heat/PrefixHistoryReplay.lean)
either overflows the available transcripts or supplies a losing reply
for every representative. Rejecting a prefix covers its descendants.
Accepting one covers its ancestors. Both checkers are sound and complete
for represented families selecting all prefixes, on any residual.
Completeness guarantees a finite certificate. Its size can still grow
exponentially. A win and a loss one question apart also price erasures.

Build with `lake build Max.Heat.PrefixHistoryReplay`.

A [greedy adversary](Max/Heat/PrefixHistoryGreedy.lean) proposes the
reply with larger transcript demand. The choice can be wrong. From
weights (1,4,2,2), probing `0` with five further questions leaves
29 transcripts on yes and 28 on no. Only yes fits. Both counts are
below the capacity of 32.

The [subtree bound](Max/Heat/PrefixHistoryReserve.lean) augments
the volume test. Each subtree supplies its minimum weight, while the
largest exterior weight accounts for a surviving outside candidate.
Using an extra bound in a proof requires showing its necessity.

Build with `lake build Max.Heat.PrefixHistoryGreedy Max.Heat.PrefixHistoryReserve`.

### Reusing a weighted prefix policy

The [fixed-map checker](Max/Heat/PrefixHistorySplit.lean) compares
an explicit list of distinct physical words to the live count. It checks
distinct images, weight domination and one orientation on the whole list
for each prefix of an image. Other queries use the reversed empty prefix.
`Embeds.checked` validates the recovered route. It remains valid after
either reply and composes with further verified maps. A harder reference
win transfers to the physical state. A physical loss transfers back.

The [indexed checker](Max/Heat/PrefixHistoryIndex.lean) synthesizes the
route from the leaf map. It traverses occupied image prefixes, testing
the longest common physical prefix of each side against the physical
counts. One of those two candidates must work if any split works.
`Embeds.Index.iff_list` proves an exact test given the full physical
list. With at most three live leaves every weight-bounded injection
works. At four, swapping two labels can preserve every image count
and destroy a required split.

The [Rust check](../crates/max-arith/src/prefix_split.rs) takes one
borrowed pair at a time. The [capture](Max/Generated/PrefixSplitSource.lean)
and [refinement](Max/Heat/PrefixSplitCapture.lean) prove termination
and exact agreement with the row predicate, including length checks.
The caller must still bind weights to the tries and cover every live
word and required reference query with a single injection.

[Rematching](Max/Heat/PrefixHistoryRematch.lean) permits a new reply
table at each step. With physical terminal decoding this compares prices
capped at the horizon plus one. A two-leaf reference already recovers
the full budget decision. The [controls](Max/Heat/PrefixHistorySplitControls.lean)
separate rematching from fixed injections and show why local reversals
and weight histograms can give wrong answers.

Run `merci capture check prefix-split` from the root and
`lake build Max.Heat.PrefixSplitCapture Max.Heat.PrefixHistorySplitControls Max.Heat.PrefixHistoryIndex`
from this directory.

### A forced older check with three hidden errors

Start with five digits and three lies. Yes to `0`, `00000`, `00000`
leaves weight four on the first leaf, two on the rest of the first
half and one on the second half. The [exact opening test](Max/Heat/HarmonicLiftThree.lean)
selects only the region `00` at the optimum of 9 + u questions.
Both replies leave a cost of 8 + u. Every other first probe costs
10 + u in total, even with unrestricted continuations. In particular,
immediate confirmation of the tentative leaf loses a question.
This example concerns the residual. Its reachability alone says
nothing about which transcripts an optimal uniform strategy must allow.

Build with `lake build Max.Heat.HarmonicLiftThree`.

### Three survivors and the cost of splitting a lie allowance

A [pair or triple of live words](Max/Heat/HarmonicLiftThreeSurvivors.lean)
forces at least their total weight minus one, plus u erasures. On these
words a binary probe isolates at most one after exchanging its labels.
Singleton probes attain the bound if those are the only survivors.
Four unit weights already break the formula at two digits.

Retain at least half by answering truthfully for n−2 steps. For n ≥ 2,
three full allowances force a total of at least n + 3t + u questions,
even for arbitrary binary tests. At n = 1 the exact prefix cost is
1 + 2t + u. Assigning all t lies to the final digit and solving the
first n−1 truthfully therefore underprices the combined game by at
least t. This rules out a uniform sublinear correction for arbitrary
allocations when t grows proportionally to n.

Build with `lake build Max.Heat.HarmonicLiftThreeSurvivors`.

### Counting survivors after noisy replies

The [finite feedback converse](Max/Heat/HarmonicLiftDense.lean)
holds for arbitrary binary questions and accounts for early stopping.
Reserve r lies for each of three candidates. If fewer than 3r+2 probes
remain after d replies, each reply string can support at most two such
candidates. Sum the compatible strings after deducting the reserve
from every weight. For n ≥ 2 and φ the golden ratio this yields

    k ≥ 3t + u + 1 + min(n log(2)/log(φ), √5(t+1)) − log(10n)/log(φ).

The proof chooses a binomial mode and bounds the loss from the other
terms. It needs no assumption of a limiting rate or feedback coding
theorem. A simpler integer consequence is

    5k + 56 ≥ 5(3t+u) + min(7n, 11t).

Both blocks in the resulting composition counterexample grow and have
positive lie density. For positive integer a, blocks of 80a and 10a
digits with separate allowances a and 59a admit budgets 100a−2 and
197a−2. Sharing the 60a lies over the whole word requires at least
9a−7 questions beyond their sum, even with arbitrary binary cuts.

Build with `lake build Max.Heat.HarmonicLiftDense`.

### A variable number of lies

The [first pause](Max/Heat/TreeLieRuns.lean) gives two witnesses on a
single run at height n > 0 against t ≥ 1 lies. Answer no while the
question splits a fresh subtree, retaining an untouched child. Before
the first constant question, after d splits, a tree of the original height n
still supports t−1 lies. Just afterwards a tree of height n−d supports
all t lies. For the physical lower bound, `Represented` restricts
the available probes to prefix tests or silent probes. The upper
strategy needs `Selects` so that every prefix can actually be tested.

Put γ₀ = 0 and choose γₜ > 0 with γₜ(γₜ−γₜ₋₁) = 2. For n,t > 0
the [overhead bound](Max/Heat/TreeLieOverhead.lean) forces at least

    n + γₜ√n + 1 + γₜ²/4 − t + u

questions with u erasures. Each extra lie reduces the correction by
1/γₜ². Its cumulative loss from 1 is at most half the t-th harmonic
number. The integer two-lie obstruction uses the same first pause.
Build with `lake build Max.Heat.TreeLieOverhead Max.Heat.TreeTwoLies`.

The [matching strategy](Max/Heat/HarmonicLiftBacktrack.lean) keeps a
stack of tentative prefixes. On acceptance guess another block. On
rejection discard the top prefix, spend one unit of credit and check
its parent. The empty prefix needs no check. At a leaf, keep a copy
for each confirming answer. For every live word, its remaining lies
plus the number of stack entries it fails to extend never exceed the
credit a. With q extra copies of a leaf, every rival misses at least
q+1 entries. Stop as soon as q ≥ a. At zero credit read any remaining
digits truthfully. The potential P(h,a)−q pays for both replies.
Rejecting a duplicate decreases q by one but releases at least two
units of price. Skipping the initial root check gives P(n,t)−1 for
positive n,t.

The [budget interface](Max/Heat/TreeBacktrackBudget.lean) accounts for
undoing a width chosen earlier with more credit. At h remaining digits
and credit a, the [variable-width rule](Max/Heat/TreeBacktrackPrice.lean)
uses the smaller of h and ⌈√(4h+γₐ²)/γₐ⌉ when h,a > 0. The shift under
the radical bounds the cost of retreat even at the last digit.
The [combined bounds](Max/Heat/HarmonicLiftLieBounds.lean) give

    n + ⌈γₜ√n⌉ + 7t + u

as a sufficient budget for all positive n,t. The gap to the rounded
lower bound is at most 8t. At any fixed positive integer width d,
a truthful suffix needs no checks. This saves another question and gives

    n + ⌈n/d⌉ + (d+2)t − 2 + u.

The [rounded envelope](Max/Heat/TreeBacktrackRounded.lean) realizes
the minimum of these latter budgets with a single rule. Choose the
smallest width minimizing ⌈h/d⌉ + da. This minimum drops by exactly
one on extension. A width chosen at higher credit cannot be larger.
Ties matter when popping a block. At h = 4 and a = 2, widths one
and two tie, but restoring width two would require ten probes with
only nine available. These budgets certify existence of a strategy.
Build with `lake build Max.Heat.HarmonicLiftLieBounds`.

The [fixed-width comparison](Max/Heat/TreeBacktrackEnvelope.lean)
limits the power of this accounting method. For 0 < n ≤ N³ and any
credit t, some fixed width has price at most 2N² above the proposed
price. Choose N as the ceiling cube root of n. At t = ⌊ρn⌋ for fixed
ρ > 0 and u = o(n) visible erasures, the best certified number of
questions per digit therefore converges to

    1 + min over positive integer d of (1/d + (d+2)ρ).

If u/n tends to a positive value, add that value to the limit. The
finite comparison is mechanized. The limit follows by dividing by n
and observing that the term dρ bounds the minimizing widths at fixed
positive density.

This is a limit on local price certificates. It leaves open whether
their inequalities overcharge the actual strategy, and whether another
strategy beats it. Build with `lake build Max.Heat.TreeBacktrackEnvelope`.

### A different first block and exact small games

At a [root restart](Max/Heat/HarmonicLiftRoot.lean), one extra digit
can be guessed before the first check. Popping that block must still
fund a restart at every reduced credit, including a truthful suffix
at zero. For n ≥ 3 and t > 0 this gives n + 2t + E(n−1,t) − 2
before erasures, where E(h,t) minimizes ceil(h/d) + dt over d ≥ 1.
Shifting by two already fails at n = 3, t = 1.

The [adversary](Max/Heat/HarmonicLiftRootLower.lean) gives a necessary
trade for n ≥ 2 and t ≥ 1. From k questions one can either solve one
less level with k−2, or tolerate one fewer lie with k−3. The converse
fails at (n,t,k) = (5,2,12). Combining the trade with sharp base cases
gives these [exact prices](Max/Heat/HarmonicLiftRootExact.lean)
for represented families selecting all prefixes. Add u for erasures.

| Digits | No lies | One lie | t ≥ 2 lies |
| --- | --- | --- | --- |
| 2 | 2 | 5 | 3t + 2 |
| 3 | 3 | 6 | 3t + 3 |
| 4 | 4 | 8 | 3t + 5 |
| 5 | 5 | 9 | 3t + 7 |

Build with `lake build Max.Heat.HarmonicLiftRootExact`.

### Exact cost at high lie density

For n ≥ 2 a full tree requires at least n + 3t + min(t,n−3) + u
questions (subtraction on naturals). The key is to preserve
[one outside candidate](Max/Heat/HarmonicLiftOutsider.lean) while
restricting to a fresh subtree. The candidate must be apart from the
subtree. Any test hitting both must accept both in full. At height
h ≥ 2, outside weight e
can force min(e,h−2) questions beyond h + 3t.

For n ≥ 3 and t ≥ n−3 this [lower bound](Max/Heat/HarmonicLiftSaturation.lean)
meets the two-digit root strategy. The exact cost for represented
families selecting all prefixes is 2n + 3t − 3 + u. In particular, if
t/n tends to ρ > 1 and u/n tends to zero, the price per digit tends
to 2 + 3ρ. The theorem is finite and does not claim the threshold
is necessary.

Build with `lake build Max.Heat.HarmonicLiftSaturation`.

Keeping the [outside tree](Max/Heat/HarmonicLiftOutsideTree.lean)
improves this result for n ≥ 7 and t > 0. Every win needs at least
n + 3t + min(t+1,n−3) + u questions. Thus the same exact price holds
from t = n−4. The external tree must have at least six levels and be
at least as tall as the inside tree in the auxiliary comparison.

Build with `lake build Max.Heat.HarmonicLiftOutsideTree`.

The [general outside-tree argument](Max/Heat/HarmonicLiftOutsideShift.lean)
lets d grow with height. When n ≥ (d+3)(d+2)/2 + 1 and t > 0, it forces

    K_t(n) ≥ n + 3t + min(t+d,n−3).

Here K is the unrestricted prefix price before visible erasures. For
every d > 0 the one-lie game refutes this bound one height earlier.
At each n ≥ 5 the [largest shift](Max/Heat/HarmonicLiftThreshold.lean)
valid for every positive t is exactly floor((√(8n−7)−5)/2).
Equivalently, for n ≥ 4 and t ≥ 1 the one-lie price gives

    K_t(n) ≥ min(K_1(n) + 4(t−1), 2n + 3t − 3).

When the second term is smaller or tied, the two-digit root strategy
attains it. This identifies the strongest bound of this form. It leaves
room for sharper bounds at particular allowances.

Build with `lake build Max.Heat.HarmonicLiftThreshold`.

### Exact prices through eight digits

The [next three heights](Max/Heat/HarmonicLiftSmallGames.lean) combine
the one-lie threshold, adjacent two-lie capacity tests and the outside
tree argument. Prices exclude erasures. Add u as before.

| Digits | No lies | One lie | Two lies | Three lies | t ≥ 4 lies |
| --- | --- | --- | --- | --- | --- |
| 6 | 6 | 10 | 14 | 18 | 3t + 9 |
| 7 | 7 | 12 | 16 | 20 | 3t + 11 |
| 8 | 8 | 13 | 17 | 21 | 3t + 13 |

At eight digits and three lies, open with three digits. A pop back
to the root with two lies left can switch to the 17-question rolling
strategy. The resulting 21 beats both Rust stack budgets by one.
Neither stack planner performs this switch.

An [eleven-digit refutation](Max/Heat/PrefixHistoryThresholds.lean)
rules out 24 questions for three lies. The elaborator proposes a tree.
The kernel checks every cover and obstruction. Since ten extra questions
cover at most eleven digits with two lies, the height-credit trade
forces at least n + 14 + u questions with three lies for all n ≥ 11.

Build with `lake build Max.Heat.HarmonicLiftSmallGames Max.Heat.PrefixHistoryThresholds`.

### Fixed reset openings and the last saving

For a [fixed opening](Max/Heat/HarmonicLiftReset.lean), guess r digits
then check the whole guessed prefix. With t positive, the all-zero
transcript realizes both worst exits. Rejection resets to t − 1 lies.
On that transcript acceptance leaves weight t + 1 inside the block
and t − 1 outside. Other guesses can reduce exterior weights further.
Testing one child twice either narrows the block or spends a lie on
every surviving word.

The [annulus lower bound](Max/Heat/HarmonicLiftAnnulus.lean) retains
the baseline on older siblings. From the fourth height of each plateau
of the one-lie overhead E, it forces at least n + 4t + E − 3 questions
for 2 ≤ t < n − E. At t = n − E, a [fixed reset saving](Max/Heat/HarmonicLiftResetWidth.lean)
forces width two in this region.

The [two-digit trade](Max/Heat/HarmonicLiftNestedTrade.lean) gives
K(n,t) ≥ min(K(n−2,t) + 4, K(n,t−1) + 3) for n ≥ 3 and t ≥ 2.
Either older block can supply the fresh side when restoring the lower
allowance. The [reset reduction](Max/Heat/HarmonicLiftDiagonal.lean)
converts any unrestricted win below K(n−2,t) + 4 to a fixed opening
at the same budget for n ≥ 3 and t ≥ 1. At t = n − E and n ≥ 5, every
strict saving admits such an opening of width at most three. Width
one requires a jump in E. At height 14 the unrestricted price for
eight lies is 48 exactly if the seven-lie price is 45 and the accepted
width-two continuation fits in 45. Both tests remain open.

The [finite reductions](Max/Heat/HarmonicLiftResetExamples.lean)
prove the two-lie prices 18 and 20 at nine and ten digits. The
[checkpoint bridge](Max/Heat/PrefixHistoryReset.lean) transfers policy
and refutation certificates on the extremal residual.

A [nested cover](Max/Heat/PrefixChain.lean) stores one prefix per unit
of weight. Confirm or split the innermost prefix. On acceptance discard
the outermost layer. The [decision procedure](Max/Heat/PrefixChainCheck.lean)
is exact for these two moves. Its [applications](Max/Heat/PrefixChainPrices.lean)
give the exact 18-question continuation for a fresh six-digit interior
with three lies and up to four exterior digits. The reachable five-digit
fresh-leaf state takes ten questions in this class and nine in general.

The [gap can be any nonnegative integer](Max/Heat/PrefixChainGap.lean).
Accept the same leaf m times from the uniform (m + 1)-lie game. Its
weight is m + 2 and every other weight is two. For m ≥ n ≥ 2, the
unrestricted price is m + n + 3. A nested plan requires m + n + E(n).
At m = n = (d + 3)(d + 2)/2 the difference is exactly d. This result
concerns reachable residuals. Uniform starts remain a separate question.

The [ten-digit refutation](Max/Heat/HarmonicLiftBoundary.lean) carries
both an outside candidate and a complete outside subtree through the
trie. A kernel-checked cover excludes 31 questions with five lies.
The [exact budgets](Max/Heat/HarmonicLiftTen.lean) include visible
erasures for every represented family selecting all prefixes. With
two through five lies the prices before erasures are 18, 22, 26, 30
at nine digits and 20, 24, 28, 32 at ten. Both heights saturate
from five lies onward. Ten is the first height from five onward to
lose the saving at t = n − E.

A [memoized search](Max/Heat/PrefixChainGuided.lean) produces shared
proofs of strict savings at (digits, lies) = (14, 6), (15, 7), (16, 7),
(17, 8), (18, 8) and (19, 9). The kernel checks the selected moves.
[Persistence](Max/Heat/HarmonicLiftPersistence.lean) holds from height
five through nineteen. Once the root-two strategy is optimal, it stays
optimal at every larger lie allowance. At height sixteen, a price of
53 at eight lies forces at least 56 at nine by the two-digit trade.
This excludes the reversal without computing either price.

Build with `lake build Max.Heat.PrefixHistoryReset Max.Heat.PrefixChainGap Max.Heat.HarmonicLiftTen Max.Heat.HarmonicLiftPersistence Max.Heat.HarmonicLiftDiagonal`.

### Price per digit

The [unrestricted minimum](Max/Heat/HarmonicLiftDensity.lean) is
attained at every height. A represented family selecting all prefixes
needs precisely that budget plus the erasure allowance for a nonempty
word. The empty word costs zero. For any sequences with t/n → ρ ≥ 1
and u/n → ε, the optimum divided by n tends to 2 + 3ρ + ε. This also
covers approaches to ρ = 1 from below where the finite exact formula
may not apply.

Build with `lake build Max.Heat.HarmonicLiftDensity`.

### Planning prefix checks in Rust

[`max_arith::plan_backtrack`](../crates/max-arith/src/backtrack.rs)
takes a digit count and lie allowance as u32. It returns the uniform
budget before erasures as u64 and the first width as u32. For example,
100 digits and 25 lies give 248 questions and width two. At a later
extension use the width for the remaining digits and credit. Keep the
stack. The returned budget prices a fresh start. A zero-length word
returns (0, 0), and at zero credit one block reads the entire suffix.

The [crossing comparison](Max/Heat/TreeBacktrackCrossing.lean) gives
two binary searches. Find the first positive d with d(d+1)a ≥ h.
This minimizes the unrounded cost and hence its ceiling. Then find
the first width up to d attaining that rounded cost. At h = 3 and
a = 1 the crossing is two but the first minimizer is one.

[Refinement](Max/Heat/BacktrackCapture.lean) proves termination and
arithmetic safety including the output casts for every input.
For positive digit and lie counts it proves agreement with the rounded
policy. At either zero boundary it proves the direct return above.
`sufficient` transfers the count to
any family selecting all prefixes, plus one probe per erasure.
The [capture](Max/Generated/BacktrackSource.lean) covers both planners.
Executing the probes and maintaining the stack remain caller duties.
The count minimizes the fixed-width bound. For two lies the separate
rolling verifier can certify smaller budgets.

For the improved bound call `max_arith::plan_backtrack_root` on every
visit to the empty prefix, including after a pop. Continue to use
`plan_backtrack` at every nonempty prefix. Three digits and three lies
now cost 12 with width two. The [root refinement](Max/Heat/BacktrackRootCapture.lean)
proves exact outputs on all u32 inputs, a sufficient budget, and a saving
of zero or one question versus the ordinary planner. The two results
describe the arithmetic and existence of a strategy. They do not check
a caller's execution trace.

From the root run `max-proof-extract check backtrack` and
`cargo test --locked -p max-arith backtrack`. From here run
`lake build Max.Heat.BacktrackRootCapture`.

The [optimality bridge](Max/Heat/BacktrackOptimal.lean) links the
captured root function to the unrestricted minimum. For n ≥ 3 with
n ≤ t + shift(n) + 3 its returned budget is exact. The integer square
root in `shift` is a proof-side test. For 100 digits and 86 lies the
price is 455. At eight digits and three lies the captured root budget
exceeds the minimum by one.

Build with `lake build Max.Heat.BacktrackOptimal`.

### Identifying a pool from parity readings

Suppose a shared probe returns the XOR of the individual lift bits for
a set of distinct ladders. Count one pooled bit as one experiment. An
error or erasure affects that bit after pooling. This is a mathematical
readout model. Physical aggregation and decoding costs remain open.

Let N = 2ⁿ, d = u + 2t + 1, h = ⌈d/2⌉ and l = ⌊d/2⌋. With four possible
ladders, one hidden error and no erasures, the exact one-batch budgets
are 7, 9 and 12 in the three cases below.

| Prior information | Probe family | Minimum batch size |
| --- | --- | --- |
| Known parity of the pool size, N > 1 | All three | (N − 1)h + l |
| Any subset, including empty | Integer drives or divider | Nh + l |
| Any subset, including empty | Two-edge | Nd |

[Known parity](Max/Heat/HarmonicLiftParity.lean) gives the same guarantee
as identifying one ladder, for each fixed batch. So does knowing the
exact size m for 0 < m < N. A known empty or full pool needs no probes.
At N = 1 known parity determines the pool, while unrestricted recovery
still costs d. For [unrestricted pools](Max/Heat/HarmonicLiftPools.lean)
the divider can test each singleton h times and the empty prefix l times.
The two-edge family can only test one ladder at a time.

The two settings have different obstructions. Consider guarantees that
must hold on every candidate subset and for every batch.

- With known parity, singleton guarantees [transfer](Max/Heat/ParityProbes.lean)
  exactly when no two probes realize all four answer pairs. Otherwise
  the pools {00, 11} and {01, 10} both return 11 on those probes.
  Without that obstruction, [one matching](Max/Heat/ParityMatching.lean)
  of the symmetric difference works simultaneously for every probe.
  The pooled Hamming distance equals the minimum cost of pairing these
  changed members, using their singleton Hamming distances as costs.
- With [unrestricted pools](Max/Heat/UnrestrictedParity.lean), testing
  the singletons against each other and the empty pool suffices exactly
  when intersecting positive regions are nested. The three outcomes
  11, 10 and 01 already obstruct this guarantee. Together they return
  the same bits as the empty pool.

Build with `lake build Max.Heat.HarmonicLiftPools`.

### Counting minimum-size prefix batches

A [design](Max/Heat/PrefixDesign.lean) assigns a multiplicity to each
prefix of a length-n word, including the empty prefix. Leaves are labeled.
The order of readings does not matter. Each prefix has an incoming edge
weighted by its multiplicity. Distances between leaves count separating
positions. The nearest leaf distance m from above the root is the fewest
positive readings for any singleton.

For required pair distance d, put h = ⌈d/2⌉ and l = ⌊d/2⌋. The
[minimum cost at fixed m](Max/Heat/PrefixDesignCost.lean) is

    (2ⁿ − 1)h + m + n max(l − m, 0).

At every split, the larger child distance must be at least
h + max(l − m, 0). Equality there and optimality in both children
characterize all minimizers at m. With n ≥ 2 the cheapest m is l for
known parity, or d when the empty pool must also be separated.
[The general count](Max/Heat/PrefixDesignOptima.lean) allows any lower
bound on m. At n = 1 with known parity every split of d tests between
the two leaves is optimal, giving d + 1 designs.

For n ≥ 2 the optimum is unique in each model at even d. At odd d
with n ≥ 2 the [counts](Max/Heat/PrefixDesignCount.lean) P for known parity and U
for unrestricted pools start at (1, 1). Apply the following update n times.

    (P, U) ↦ (2PU, 2PU + U²)

The two orientations of unequal children give 2PU. Only the larger
nearest distance permits two long children, giving U² more. The ratio
U/P is exactly 2 − 2⁻ⁿ.

[Increasing d by two](Max/Heat/PrefixDesignPadding.lean) adds one test
of each singleton and, for unrestricted pools, one test of the empty
prefix. Every optimum at the new distance arises in exactly one such
way. This holds for n ≥ 2 with known parity and for all n with
unrestricted pools.

A [response profile](Max/Heat/HarmonicLiftDesign.lean) records the
multiset of sets of length-n words accepted by individual probes.
It forgets order and physical parameters. For mixed integer drives and
passive dividers, including bounded dividers, every design can be
realized at its stated cost. [Conversely](Max/Heat/HarmonicLiftDesignConverse.lean),
discarding probes that accept no words gives a unique design. A
minimum-length correcting batch has no such probes.

The [profile counts](Max/Heat/HarmonicLiftDesignCount.lean) therefore
use d = u + 2t + 1 for u erasures and t hidden errors. Every prescribed
pool size strictly between 0 and 2ⁿ gives the same optimal profiles as
known parity. For four ladders and no erasures there are 12 optimal
profiles with known parity and 21 for unrestricted pools, for every t.
With one erasure each count drops to one.

Build with `lake build Max.Heat.HarmonicLiftDesignCount`.

### Ideal short circuits

`Max.Heat.IdealShortLimit` sets the resistance to zero on a declared short
set and keeps the original positive resistances elsewhere. Given a
feasible port flow, an ideal steady current exists exactly when the
fixed voltage offset does zero work on every balanced direction
supported on the short set. An ideal replay can check the original
cell balances and the face law with a supplied potential. When an
ideal steady current exists, a linear readout is uniquely determined
exactly when it vanishes on those same short directions.

For a steady replay with any positive replacement resistances on
the short set, the squared error in the retained resistance metric
is at most one quarter of the added resistance energy of an ideal
reference current.
If the offset does nonzero work on a short direction, its squared
work divided by that direction's added resistance energy bounds
the regularized heat from below. The two bounds require no common
scale for the positive resistances.

`Max.Heat.IdealShortLimitControls` attains the one-quarter coefficient and
the reciprocal heat bound on parallel faces. A fixed one-ampere port
with two shorts yields exact branch splits of $(1/2,1/2)$ and
$(3/4,1/4)$ for resistances $(a,a)$ and $(a,3a)$ with $a>0$.
The corresponding heats are $a/2$ and $3a/4$.

#### Sparse replay at zero resistance

`Max.Heat.SteadyShortPatch` uses the old verified unit responses `U` for
the distinct selected faces. Write `E` for restriction to those faces
and `D` for their diagonal old resistances. The small equation
`(I − E U D) x = E i₀` uses the new shorted-face currents `x`.
Its solutions correspond bijectively to the ideal currents
`i₀ + U D x`. The reduced equation binds `x` to the shorted-face
entries of the reconstruction. The potential replay satisfies the law
on every original face, including the zero-resistance faces.

The kernel of the small action identifies exactly the original
balanced currents supported on the shorted faces. A rational left-null
row with nonzero load pairing certifies incompatibility. For a
consistent load, a row `λ` satisfying `λ A = T U D` certifies the
unique linear target `T i₀ + λ b` for `A = I − E U D` and `b = E i₀`.
The empty patch returns the old replay. With the old responses bound,
forming the small action reads `k²` response entries. Checking a
reduced solve or a separating left-null row takes `O(k²)` rational
operations. For a dense target, preparing `T U D` uses `k` dot products
over the original faces and costs `O(k · faces)`. The target row check
takes `O(k²)` after this preparation. Full current and potential
reconstruction take `O(k · faces)` and `O(k · cells)` operations.
Arithmetic widths remain a separate obligation for an executable profile.

On three parallel faces, two shorted branches admit currents
`(−1, 0, 2)` and `(0, −1, 2)`. The retained value `2` has a reduced
row certificate, while either shorted branch can vary. With opposing
voltage offsets on the pair, each isolated short has a unique solution
and the simultaneous pair is incompatible. The separating row pairs
with the joint right-hand side to give `2`. With three shorts and a
zero voltage offset, the zero vector reconstructs the ideal current
`(1/3, 1/3, 1/3)`. The reduced equation rejects the proposed zeros
because the three reconstructed coordinates are nonzero.

```sh
lake build Max.Heat.SteadyShortPatchControls
```

### Local heat after positive resistance edits

`Max.Heat.SteadyHeatReflection` compares two steady replays with the same
faces, voltage offsets, and port inflows. The current change is
balanced. In the midpoint resistance metric, adding twice the
current change to the resistance forcing preserves the forcing's
squared norm. The face heat identity gives a sharp squared bound
for signed heat observations after subtracting a quadratic correction.

A second bound uses the old steady replay alone. With old current
$i$, old resistance $r$, and positive replacement $s$, its forcing
energy is $U=\sum_e (s_e-r_e)^2 i_e^2/s_e$. It bounds the squared
current change in the replacement metric for every steady replacement
on the same circuit and loads. For row $z$, the signed
heat cap adds $2K+LU$ to $\sum_e z_e(s_e-r_e)i_e^2$. The row
bound is $|z_e|\le L$, and $K$ bounds the pairing through the
squared comparison $\bigl(\sum_e s_e(z_e i_e)^2\bigr)U\le K^2$.
Both witnesses are nonnegative and can be checked before solving
the replacement circuit. The old feasible current certifies that a
steady replacement exists.

In `Max.Heat.SteadyHeatReflectionControls`, a 30 V series circuit has
resistances $(1,4)$ and then $(2,4)$. The edited face goes from
36 W to 50 W while total heat goes from 180 W to 150 W. The signed
row $(5,-6)$ attains the midpoint bound and exercises the old-replay
cap.

## Two measured rows of a planar response

`Max.Geometry.PartialPlanarTerminalCompletion` checks two complete signed rows in
a normalized cyclic order of six terminals. Check reciprocity, conservation
and nonpositive off-diagonal entries in both reported rows. The additional
same-arc tests decide whether a symmetric completion with all 48 weak
circular-minor signs exists. Both arcs are oriented from the first measured
terminal toward the second. With positive mutual magnitude, each same-arc
two-by-two determinant must be nonnegative. At zero mutual magnitude,
each crossing attachment product must vanish.

The explicit completion covers all three separations. It divides each
same-arc crossing product by that sector's share of the positive mutual
magnitude, and sets all hidden-pair magnitudes to zero at zero mutual magnitude.
The zero-mutual control passes every entrywise-observed minor while a
hidden-entry coefficient vanishes and leaves a fixed negative minor.

`Max.Geometry.PartialPlanarTerminalWords` links two six-word rows in the normalized
order to the full rational completion theorem. Each word row has a positive
denominator. The cleared row sums, overlap products and arc tests fit
signed 64-bit arithmetic for signed 32-bit coefficients and unsigned
32-bit scales when signs are checked before determinant subtraction.
A physical interpretation uses the disk realization theorem. A
connected-network claim requires its own connectedness evidence.

From `proofs/`, run `lake build Max.Geometry.PartialPlanarTerminalWords`.

## Physical period corrections

`Max/BackwardEuler/PeriodLift.lean` proves the finite-dimensional criterion for correcting the actual period defect `D = L − ZᵀR₀`. Given a symmetric positive definite voltage metric and a period map `A` on the allowed correction space, a lift exists exactly when `range D ⊆ range A`. The unique lift orthogonal to `ker A` minimizes the squared correction for each input. Any other feasible lift adds the squared norm of its kernel component. Injectively re-expressing the periods, including adding dependent rows, preserves the criterion and the minimum lift.

`Max/BackwardEuler/PeriodLiftCertificate.lean` implements an exact rational check for an assembled pair. It forms `A = ZᵀN` and `G = NᵀMᵧN` using the allowed voltage embedding `N`. It checks preservation `FN = 0`, feasibility `AK = D`, and stationarity `GK = AᵀΛ`. The checker takes a weighted Gram factor with nonnegative weights for the margin `βMₓ − KᵀGK`. Acceptance gives `ZᵀR = L` and a quadratic correction bound of `β` for `R = R₀ + NK`. Positive definite input and voltage metrics and independent allowed coordinates make this a physical squared-norm bound and make the lift pointwise minimum. Positive semidefiniteness of that minimum lift's margin is then equivalent to existence of a feasible lift at the threshold. Returning the force by the transpose preserves signed work and gives `RᵀZ = Lᵀ` on period currents.

The assembled baseline, period rows, physical metrics, and identification of `range N` with the intended correction space come from the discretization. The check covers the supplied pair and correction space. A uniform refinement claim requires the bound over all admitted mesh pairs and a physical reconstruction and approximation argument for their observation rows.

`Max/BackwardEuler/PeriodLiftRegressions.lean` evaluates a certificate with dependent periods and an unchanged baseline voltage. It rejects a negative-weight Gram witness. Further exact examples exhibit an unattainable defect hidden by a least-squares inverse, two different correction costs on the same weak period map, and a costly kernel lift that preserves signed work while changing the returned force. An indefinite voltage form admits a cheaper lift even though the stationarity check passes. Run `lake build Max.BackwardEuler.PeriodLiftRegressions` from this directory.

`Max/Geometry/WindingProjection.lean` relates the winding voltage and its transpose load on two partitions of a common physical refinement. The mesh supplies the positive atom measures, normalized current profile and orientation. `Max/Geometry/WindingProjectionFixture.lean` checks each field-cell load and the change in voltage under one reversed seam.

### Closed corrections on a winding class

`Max/Geometry/WindingTopology.lean` checks two conserved unit-cut currents and the signed filling connecting them. `Max/Geometry/WindingTopologyFixture.lean` evaluates the check on the 24 admitted faces of a periodic 3 × 2 × 2 relative cubical complex. It rejects a wrong filling, a reversed cut, and a reversed seam. The certificate concerns the supplied pair of currents.

`Max/Geometry/WindingClass.lean` proves that every closed correction gives those currents the same period. With a positive current Gram matrix and its dual voltage metric, the squared defect on a field probe is bounded by the broad current's energy times the correction energy on that probe. A nonzero representative orthogonal to the curls attains the reciprocal class energy for a normalized lift. For an inexact calculation the broad-period identity retains both the filling error and the curl residual paired with the filling. `Max/Geometry/WindingClassRegressions.lean` exhibits a thin-port correction costing less than one on a unit probe where every closed correction costs at least 250,000. A physical application must identify the cut and return, enclose the Gram matrices, and establish what defect the field tests resolve.

#### Integral fillings

`Max.Geometry.IntegralWindingObstructions` checks an integer numerator `B` and
positive modulus `d` with `ABA = dA` for the supplied equation
`Ax = b`. The target test `ABb = db` decides rational image membership.
For targets in that image, solving modulo `d` is equivalent to an
integer filling. A modular representative with `b - Ax = dz` lifts
by adding `Bz`. A single modulus exists for each matrix. Testing
its prime-power factors is equivalent, and a modular row annihilating
`A` can exclude a target by reading it nonzero.

A signed four-column control has fillings over the rationals and every
prime field. A row modulo four rejects it, and every valid modulus for
its matrix is divisible by four. A second target passes modulo four
but fails the rational range test. `Max.Geometry.IntegralWindingProductFixture`
binds the archived `(3, 2, 2)` curl to a denominator-one numerator with
15 signed entries. Multiplying by that numerator fills every integer
target in the rational image. Larger product grids and restricted
write sets require their own certificates.

From `proofs/`, run `lake build Max.Geometry.IntegralWindingProductFixture`.

### Integer face currents with a winding constraint

`Max.Heat.CurrentRoundingPeriod` proves that the balanced currents supported
on a registered signed simple cycle form one line. It checks every
original incidence row from the signed endpoints. For an integer
background plus a strict fraction of that cycle, each face has its
original floor and ceiling as bounds. Every joint integer rounding
that preserves the balances is one of the two complete cycle endpoints.
Hence any signed cut can take only its two endpoint values. For integer
cut weights, every interior fraction with an integer cut reading can
preserve that reading precisely when the cycle's absolute winding is
at most one.

For an integer row matrix, every rational input with integral row
values admits a floor and ceiling integer rounding preserving those
values exactly when every independent column set is saturated.
Saturation means that a rational combination of the selected columns
with integral output already has integral coefficients. The proof pivots
on dependent fractional columns until at least one becomes integral.
An integer left inverse certifies saturation of a given set. Appending
an integer cut preserves every original balance row and specializes
the criterion to winding. A graph-specific reduction can use a
spanning forest to express the balance kernel by its fundamental
cycles. The cut equation then restricts linear combinations of those
cycles.

`Max.Heat.CurrentRoundingPeriodControls` uses the original 24 faces and all
12 cell rows of the periodic 3 × 2 × 2 winding fixture. Half of a signed
cycle that crosses the seam twice is balanced and has winding one.
The supported integer roundings have windings zero and two. The
existing single-wrap current realizes winding one by changing one
formerly frozen face. It also rounds the fixture's distributed quarter
currents within their original brackets.

### Work of an independently driven winding

`Max/Geometry/WindingPortWork.lean` treats the signed winding current as `c = Hᵀi`. Replacing the field period with a drive voltage `d` assigns `cd` to the drive and returns `R₀ᵀ(i − cz)` to the field. For a normalized winding carrying a pure port current, the drive owns all the work. If the period comes from a field observation, the observation error still contributes at a pure port. A signed regression doubles the work by retaining the original field load after replacement.

`Max/Geometry/WindingBoxWork.lean` applies this split to one captured `BoxTransfer::voltage` call and two captured `BoxTransfer::weak_load` calls on the same registered box pair. Dividing the signed numerators by the stored positive denominator gives values in the input count units. The caller supplies a normalized lift and a drive in the same voltage units as the decoded field period. The final combination is over the rationals and needs no integer encoding of `i − cz`. A curved device also needs independent registration, integration, and field-error evidence.

## Mixed volume-pairing error

`Max/Frontiers/MixedPairing.lean` bounds the signed work error for every current and field vector. Partition the error of the stored matrix against its physical reference into a sum of local matrices. For each piece, enclose the entries about a signed center. A nonnegative block Gram controls the center. Row and column sums of the radii charge uncertainty to the current and field energies. Two global quadratic inequalities bound those accumulated charges by the supplied physical metrics. If their factors are $a$ and $b$, the squared work error is at most $a b$ times the two physical energies. This permits overlapping pieces and exact local nullspaces. `Max/Frontiers/MixedPairingRegressions.lean` checks a unit action on a null direction, repeated field-energy charges, aligned endpoint errors about cancelling centers, and concentration on an arbitrarily small omitted region.

`verification/mixed_gram.rs` checks entries of a weighted Gram from one shared factor matrix and weight vector. The bounded integer profile accepts at most 64 samples and 32 columns in the whole supplied Gram. Using a smaller factor for a sparse piece of a larger action requires a proof that embeds the local coordinates and accounts for the remaining entries. Its verdict distinguishes unequal entries, malformed shapes, and unsupported sizes. `Max/Frontiers/MixedPairingNative.lean` interprets the captured checks as evidence for the quadratic inequalities. `Max/Frontiers/MixedPairingAction.lean` applies the error bound to decoded native voltage and transpose work on a constructed box pair. Physical registration, coverage, the reference integrals and the physical metrics must be established for the particular pair.

`Max/Frontiers/MixedPairingActionFixture.lean` proves the results of both captured actions on a constructed unit cube with six faces and twelve edges. The manufactured reference doubles the coefficient at face 1, edge 2 (zero-based) from 1/8 to 1/4. Native verdicts on the signed 18-column Gram and both budget slacks certify a squared operator bound of 1/64 in the identity count metrics. With current −3 on that face and field 2 on that edge, voltage and transpose work both equal −3/4. The reference work is −3/2, so the squared error attains the certified bound of 9/16.

From `proofs/`, replay the Gram checker and box-transfer captures against Rust, then build the proofs and fixture.

```sh
merci capture check mixed-gram --repo-root ..
max-proof-extract check box-transfer --repo-root ..
lake build Max.Frontiers.MixedPairing Max.Frontiers.MixedPairingNative Max.Frontiers.MixedPairingAction Max.Frontiers.MixedPairingRegressions Max.Frontiers.MixedPairingActionFixture
```

## Concentration on unresolved regions

For one registered pair, let a measurable set cover every point with an ownership error. A reversed contribution has signed multiplicity defect −2. In `Max/Frontiers/MaskedPairing.lean`, the signed action integrates the two reconstructions on that set in a common physical measure. If the defect has magnitude at most $m_0$ and the set contains at most fractions $a$ and $b$ of the respective input energies, the squared operator bound is $m_0^2\min(1,a)\min(1,b)$. A field graph Gram on the filled domain can supply the denominator when it dominates the field volume energy on the conductor. A bounded physical current gives a square-root volume rate with its own evaluation constant.

To apply the result in admitted coordinates, bound each reconstructed restricted energy with an upper Gram and compare that Gram with the scaled lower full-norm Gram. Verify the physical comparisons, the signed action identity and the support of the defect. Normalization as an operator norm requires positive denominators on the admitted space.

`Max/Whitney/ProjectedResidual.lean` accounts for the signed difference between the stored and reference matrices. Given the admitted physical gradient matrix $G$, the identities $P=GL$ and $PG=G$ bind the projector to the range of $G$ even when $G$ has dependent columns. Self-adjointness in the physical field Gram yields an orthogonal energy split. Vanishing physical curl on the projected component carries the split over to the graph Gram. On the complement, a mask bound $b_m$ and a repair bound $t$ add. With gradient leakage at most $d$, the full squared bound is $(b_m+t)^2+d^2$. Separate annihilation of the gradients by the stored and reference matrices gives $d=0$. The result has the `UniformBound` type consumed by `MixedPairingAction.actions_of_new` for native box actions.

The `MaskedPairingRegressions` fixture omits and duplicates equal masses in a space of total mass one. Its signed volume defect vanishes. A constant current and a field with opposite signs on the two masses attain a normalized work error equal to the square root of their combined mass. In `ProjectedResidualRegressions`, a gradient-compatible repair exceeds any proposed bound on an empty mask. A second fixture attains squared bound 25 with complementary mask and repair allowances of 2 each and gradient leakage of 3.

`MaskedProjectionFixture` follows one signed omission through a compatibility repair on two atoms. In its nonorthogonal coordinates the gradient probe sees $-1+1=0$. On the graph-orthogonal complement, the mask and repair contribute $2/5$ and $1/5$ in the same direction. The squared bound $9/25$ is attained. The fixture supplies the discrete curl evaluations explicitly.

`MaskedGradientPatch` places shrinking cubes in one Cartesian space with Lebesgue measure. After zero extension the current has weak divergence zero and the field is a weak gradient with zero weak curl. Their full pairing vanishes. Omitting the positive half of the cube gives squared normalized error $33075/720896$ in both the volume and graph norms, for arbitrarily small mask volumes. Applying this witness to a mesh pair requires admission of its physical fields and mask.

For a compatible reference $R$, signed mask matrix $B$, and physical gradient complement $Q=I-P$, the ideal projected rule is $(R+B)Q$. Its residual is $BQ$. For every nonnegative squared budget, `projected_raw_bound_iff` equates the full bound for that residual with the mask bound on the complement. For actual stored coefficients $S$, `stored_projected_raw_bound` charges the two blocks of $S-(R+B)Q$. The complementary block adds to the mask allowance and the gradient block accounts for leakage.

`MaskedPatchProjection` takes the potential as its single scalar basis function. Its weak gradient and the conserved current span the field coordinates. In the physical volume metric they are orthogonal. Exact projection cancels the half omission on the gradient. On the current tested against itself, the omitted half contains exactly half its energy. The sharp squared bound on the projected residual is therefore $1/4$ at every positive scale. With an empty mask, a stored perturbation along the same complementary coordinate can exceed any proposed bound while preserving gradient compatibility.

From `proofs/`, run `lake build Max.Frontiers.MaskedPairingRegressions Max.Whitney.ProjectedResidualRegressions Max.Whitney.MaskedProjectionFixture Max.Whitney.MaskedPatchProjection`.

### An omitted cell through both native actions

`RetainedBoxPhysical` uses one conductor cell on $[0,1]^2\times[0,2]$ and two field cells split at $z=1$. The admitted port current is $i\,e_x$. Each positive-coordinate $x$ face carries flux $2i$ on the parent and $i$ on a unit slab. The admitted fields are $a\nabla[x(z-1)]+b\,y e_x$. In these coordinates the full current Gram is $[2]$, the field volume Gram is $\operatorname{diag}(4/3,2/3)$, and the field graph Gram at unit length is $\operatorname{diag}(4/3,8/3)$. The admitted scalar space is spanned by $x(z-1)$.

The full pairing row is $[0,1]$. Omitting the upper field cell leaves the row $[-1/2,1/2]$ on the retained unit cube. Exact projection removes the first coordinate, leaving a signed residual $[0,-1/2]$ against the full integral. `RetainedBoxActions` binds the retained row to the coefficients decoded from the native constructor. It applies the projected edge coordinates to `voltage` and the transpose of the same coordinate map to the decoded `weak_load`. At $i=-2$, $a=0$, $b=3$, both give work $-3$ against reference work $-6$. The probe attains squared bounds $3/16$ in the volume norm and $3/64$ in the graph norm.

The caller selects the retained cell and applies the projection. The complete native registration also serves as an exact control in `tests/box_transfer.rs`. This is a port-driven Cartesian fixture with one admitted gradient. Applying it to a closed current space or curved cells requires their own flux, trace and metric evidence.

From `proofs/`, replay `max-proof-extract check box-transfer --repo-root ..` and run `lake build Max.Remeshing.RetainedBoxActions`. From the repository root, run `cargo test --locked --test box_transfer retained_slab_projection_has_a_signed_physical_residual`.

### Sixth-moment bounds on the physical complement

`Max/Frontiers/ComplementSixthMoment.lean` converts a sixth-moment bound $\int\|w\|^6\le K E^3$ into a restricted volume-energy fraction $\alpha$ of the same complementary graph energy $E$. The cube check is $K V^2\le\alpha^3$ for a measured volume upper bound $V$. The moment bound can come from an integrated pointwise evaluation bound proved by an exact reconstruction and a finite Gram comparison. `Max/Frontiers/ComplementSixthMomentMask.lean` requires square-integrable field and curl reconstructions. It combines the fraction with the current restriction and the signed mask identity in a `ComponentBound`.

`Max/Arithmetic/BoxSixthMoment.lean` follows the omitted cell through both decoded box actions. The applied field $b\,y e_x$ has sixth moment $(2/7)b^6$ and graph energy $(8/3)b^2$. With $K=27/1792$ and $V=1$, the field fraction is at most $1/4$. The current fraction $1/2$ gives a squared graph work bound of $1/8$ against the full physical reference.

`Max/Frontiers/ComplementSixthMomentRegressions.lean` holds the exact volume and graph Grams fixed while concentrating a complementary mode on an arbitrarily small weighted atom. Its sixth moment is unbounded. For two disjoint modes, the Gram comparison and evaluation theorems compose to give a sixth-moment bound of 2. The exact constant is 1. A single active atom attains the cube threshold.

`check_cube` replays $KV^2\le\alpha^3$ for ratios with 16-bit numerator and denominator and a signed 8-bit power of two. It refuses a zero denominator and reports valid bounds above budget as insufficient. `Max/Frontiers/SixthMomentNative.lean` proves the meaning of every captured verdict. The box proof takes its cube inequality from the captured check on $27/1792$, 1, and $1/4$.

From `proofs/`, replay `max-proof-extract check box-transfer --repo-root ..` and `merci capture check sixth-moment --repo-root ..`, then run `lake build Max.Arithmetic.BoxSixthMoment Max.Frontiers.ComplementSixthMomentRegressions`.

`Max/Frontiers/CurvedSixthMomentGeometry.lean` registers the determinant-one shear and evaluates integrals with its physical volume. `Max/Frontiers/CurvedSixthMoment.lean` uses two cells with a shared middle edge. Exact integration identifies the gradient pairing and its complete two-coordinate complement. Four weighted cubic squares prove $\Phi\le(7633/500000)E^3$. The captured cube check then gives a fraction of $1/4$ for every cover of volume at most one on this space.

Two unit-volume covers have sharp fractions $1/26$ and $7/32$. They give opposite decisions at $1/10$. For the registered signed pair the action is $-1/4$ and the squared normalized debit is $3/256$. A feasible complement vector separately refutes the sixth-moment target $1/1000$.

`Max/Frontiers/SixthMomentBlocks.lean` characterizes the joint bound for an independent product of admitted blocks with additive energies and moments. A sum of nonnegative energy cubes is bounded by the cube of their sum. Single-block activation gives the converse. For two blocks constrained to share one coordinate, the exact joint ratio can be $1/4$ even when each local ratio is one.

From `proofs/`, replay `merci capture check sixth-moment --repo-root ..` and run `lake build Max.Frontiers.CurvedSixthMoment Max.Frontiers.SixthMomentBlocks`.

### Perturbed projection and coupled intersections

`Max/Remeshing/PhysicalComplement.lean` compares two mass projectors onto the same admitted gradient range. The difference between their complements maps into that range and vanishes on gradients. If the approximate gradient energy is at least $c$ times its physical value, with $c>0$, a squared bound $d^2$ on the cross block of the mass defect gives squared projection error at most $d^2/c^2$ times the physical complementary energy. The complementary denominator can use the graph Gram directly. If the reference action annihilates gradients, only the mask acts on this projection error. The resulting component bound supplies the projection term in `projected_storage_error_decomposition`.

`Max/Remeshing/PhysicalComplementRegressions.lean` shows that a small mass defect can break physical orthogonality, that exact gradient Grams can coexist with arbitrarily large complement error, and that a fixed mass defect can coexist with an unbounded scalar differential. On the retained slab, `Max/Remeshing/PhysicalComplementBoxActions.lean` certifies the two captured actions with a squared graph bound of $3/64$ on the projection term. One sign of the mass perturbation cancels the omission error. The opposite sign aligns both errors and attains the combined squared bound $3/16$.

`Max/Frontiers/IntersectionMajorant.lean` bounds a nonnegative matrix of parent-pair coefficients using complete weighted row and column sums. Their factors $r$ and $c$ give a squared bound $r c$. Supply the identity for the complete signed sum, a local upper bound for each piece, and the two physical energy budgets for the parent norms. The resulting `UniformBound` can certify the decoded native actions. Curved registration, the support and multiplicity of the defect, and the parent energy enclosures are evidence supplied for each pair.

`Max/Frontiers/IntersectionMajorantRegressions.lean` checks a row of $(n+1)^2$ shrinking entries whose squared action bound remains one. For $0 < h \le 1$, the alternating-parent fixture has both separate restricted-energy factors equal to one and attains a coupled squared bound of $h^2$.

From `proofs/`, run `lake build Max.Remeshing.PhysicalComplementRegressions Max.Remeshing.PhysicalComplementBoxActions Max.Frontiers.IntersectionMajorantRegressions`.

### Supported tests on a complement patch

`Max/Heat/PatchComplement.lean` carries a `KernelEnergyBound` to the restricted physical energy of the global complement. The local rows must pull back through the actual restriction to supported global gradient tests. The cut mass is bounded above and the patch graph energy is bounded below. Agreement of both field and curl reconstructions binds these comparisons to the physical domain. The multiplier slack stays an available certificate, including singular weighted factors.

`Max/Heat/PatchMixedCongruence.lean` checks an exact front solve $PL=C$ and the outgoing $Q-C^T L$ by triangular congruence. An exact row right inverse forces one independent negative direction per constraint. A checked signed diagonal record with the remaining entries nonnegative gives a bound on the true kernel, including exact zero modes. On the four-edge chain in `PatchComplementRegressions`, this record proves the sharp half-cut fraction and the signed unit-current omission bound. A remote load induces the free-interface mode even when the local load and supported test residual vanish. For that load, omitting the left patch interval gives work error $-1$ against a unit current. Pinning the artificial endpoints loses that mode.

`Max/Heat/PatchCoarseBound.lean` checks full feasible coverage by a graph-orthogonal retained/omitted split. It charges both diagonal cut fractions and their cross term with a two-by-two determinant comparison. Its controls expose an unobserved private mode and two cuts with the same diagonal fractions and opposite decisions at $3/4$.

`Max/Heat/PatchKernelTransport.lean` transfers a nominal kernel bound $a^2$ using a nominal right inverse whose lift is graph-orthogonal to the nominal kernel. For symmetric forms with nonnegative cut energy bounded above by the graph energy, a lifted row defect of graph norm at most $d$ times the true feasible input norm gives fraction $(a+d)^2$. Full row rank and arbitrarily small raw row error can still change the sharp fraction from zero to one. In the tilted control the lift attains the transferred fraction $9/25$.

From `proofs/`, run `lake build Max.Heat.PatchComplementRegressions Max.Heat.PatchCoarseBoundRegressions Max.Heat.PatchKernelTransportRegressions`.

### Curved slab with an omitted owner

`Max/Remeshing/CurvedSlabGeometry.lean` uses the volume-preserving chart $F(x,y,z)=(x,y,z+xy)$. It maps one conducting parent of chart height two and two unit field cells onto the same curved physical domain. The Piola reconstructions preserve mixed work and the face flux and edge circulation cochains. The admitted current has a port through the two $x$ faces. The field coordinates represent the chart fields $a\nabla[x(z-1)]+b\,y e_x$.

`Max/Remeshing/CurvedSlabMetrics.lean` computes the exact Lebesgue energy Grams. The full current Gram is $[8/3]$. The field volume Gram has diagonal entries $88/45$ and $2/3$ and off-diagonal entry $-1/3$. The graph Gram at unit length adds two to the second diagonal. The upper-cell restricted volume Grams use current entry $4/3$, field diagonals $131/180$ and $1/3$, and field off-diagonal $1/12$.

`Max/Remeshing/CurvedSlabActions.lean` binds the physical cochains and decoded coefficients of the retained chart registration to the curved lower-cell integral. The ledger expects each owner once and records a signed defect of zero on the lower cell and minus one on the upper cell. The resulting defect row against the full physical integral is $[-1/2,-1/2]$. Its sharp squared bounds are $333/1288$ for field volume and $1071/11024$ for the graph norm. With current count $-2$ and field coordinates $(135,103)$, both native actions give work $32$ against reference work $-206$. The signed residual is $238$ and attains the graph bound. The common chart is part of this certificate's geometry.

`Max/Remeshing/CurvedSlabRegressions.lean` rejects a diagonal surrogate for the physical volume Gram and a graph bound used with the volume norm. It also checks the actual emitted row on a pure gradient. Omitting either cell removes the same physical volume, but the two ledgers predict opposite signed work on that probe.

From `proofs/`, replay `max-proof-extract check box-transfer --repo-root ..` with the pinned tools and run `lake build Max.Remeshing.CurvedSlabRegressions Max.Remeshing.CurvedSlabActions`. From the repository root, run `cargo test --locked --test box_transfer retained_chart_actions_attain_the_curved_slab_bounds`.

### Intersection of independently mapped slabs

`Max/Remeshing/IndependentSlabGeometry.lean` uses separate conductor and field maps with vertical shifts $x^2$ and $x^2+x^3/2$ over $x\in(-1,1]$. The curved faces meet tangentially at zero and exchange order there. No single vertical shift makes both bottom graphs affine. The physical overlap is the disjoint union of the left and right fiber regions. Their vertical lengths are $1+x^3/2$ and $1-x^3/2$, respectively. The reference current is $(i,0,0)$ and the reference field is $(a,0,b(1+x))$. The Piola factors from the two maps give mixed density $i(a-3b(x^2+x^3)/2)$ in physical coordinates.

The verification emitter in `verification/independent_slab.rs` evaluates integer-scaled moments for the selected owners. The exact rows on the left and right intersections are $[294,-36]/336$ and $[294,-216]/336$. `Max/Remeshing/IndependentSlabCertificate.lean` binds the decoded Rust return to the two physical intersection actions and their signed ownership, with one expected contribution per piece. It uses the exact Grams on the full parents and on the omitted right region. The left-only emission has sharp squared bounds $1770939/20851264$ in the field volume norm and $1047537/12401312$ in the unit-length graph norm.

Both overlap pieces have volume $7/8$. On the second field coordinate with unit current, retaining the left piece gives signed error $9/14$, while retaining the right gives $3/28$. `Max/Remeshing/IndependentSlabRegressions.lean` checks both emitted rows and rejects the common Piola substitution, the graph bound used with volume energy, and the diagonal substitution for the lower physical Gram.

From `proofs/`, replay `merci capture check independent-slab --repo-root ..` with the pinned tools and run `lake build Max.Remeshing.IndependentSlabCertificate Max.Remeshing.IndependentSlabRegressions`. From the repository root, run `cargo test --locked --test independent_slab`.

### Height-dependent inverse evaluation

`Max/Arithmetic/HeightDependentSlabGeometry.lean` uses the same independent charts with reference field $(a,0,bt)$. At a physical point $(x,y,z)$, the field inverse gives $t_X=z-x^2-x^3/2$. The conductor current and the field Piola map give mixed density $i(a-3bx^2t_X/2)$. Integrating over the physical height fibers gives rows $[42,-11]/48$ on the left and $[42,-7]/48$ on the right.

`Max/Arithmetic/HeightDependentSlabCertificate.lean` binds the captured `emit_height_dependent_row` return for each owner selection to the physical work in both action orders. The signed residual is the sum of the two owner-count defects times their actual physical contributions. Retaining only the left owner gives residual row $[-42,7]/48$ against the full overlap.

`Max/Arithmetic/HeightDependentSlabRegressions.lean` substitutes the conductor inverse only for the field basis evaluation. It uses the field derivative on both paths. At $(-1/2,1/2,1/2)$ the two inverse heights are $5/16$ and $1/4$, both admitted. With unit current and $(a,b)=(0,1)$ the wrong inverse changes the pointwise density by $3/128$. Its signed work error is $1/12$ on the left and $-1/12$ on the right. The full sum cancels, so the check compares each owned contribution.

From `proofs/`, replay `merci capture check independent-slab --repo-root ..` and run `lake build Max.Arithmetic.HeightDependentSlabCertificate Max.Arithmetic.HeightDependentSlabRegressions`. From the repository root, run `cargo test --locked --test independent_slab`.

### Outward bounds at a near-tangent crossing

`Max/Remeshing/NearTangentSlabGeometry.lean` shifts the field chart downward by $3/2^{20}$. The gap between the two bottom graphs is $g(x)=x^3/2-3/2^{20}$. Its root lies strictly between consecutive ticks $2/128$ and $3/128$. The exterior fibers have certified ownership on each side. The stored rule omits the overlap in the half-open strip $(2/128,3/128]$, so the signed multiplicity there is $-1$.

The physical overlap length in the strip is $1-|g(x)|$. It lies between $1-\gamma$ and one, with $\gamma=15/2^{22}$. Multiplying a strip of unit fiber length by these factors gives ordered upper and lower energy comparisons in the actual physical Grams. The omitted moment for the $a$ coordinate is positive. The moment for the $b$ coordinate is negative, so its outward bounds use the width factors in reverse order.

The verification emitter in `verification/near_tangent_slab.rs` returns the bracket and the exact scaled row for the retained exterior. `Max/Remeshing/NearTangentSlabCertificate.lean` ties the captured integers to the physical split and retained integral. It bounds the squared work error by $2^{-16}$ times the product of the two full parent volume energies. It also identifies the full field graph Gram on the shifted chart. The strip Gram enclosures use volume energy in each of the two physical bases.

`Max/Remeshing/NearTangentSlabRegressions.lean` shows that either single-branch extension through the strip overstates the overlap volume, the unit-width Gram fails as a lower bound, and the $b$-only mode has strictly positive retained-minus-full work error.

`Max/Arithmetic/HeightOrdering.lean` proves the signed defect when the two width formulas switch at a cut $c$ in place of a root $\rho$. On the full base interval, the continuous gap $g$ must be nonpositive to the left of $\rho$ and nonnegative to its right. A nondecreasing gap with $g(\rho)=0$ suffices. The physical unit-depth interpretation requires $|g(x)|\le 1$ throughout the base and a cut in the base interval. For the same continuous density $f$ on both branches, the defect is $\int_\rho^c 2gf$. If $|g(x)|\le M|x-\rho|$ and $|f(x)|\le F$ between root and cut, its magnitude is at most $MF|c-\rho|^2$. A uniform change $\delta$ in the gap changes exact work by at most $\delta\int |f|$, without locating a crossing. `Max/Arithmetic/HeightOrderingRegressions.lean` attains the quadratic bound with an affine gap, detects a missed crossing despite a cut at an exact root, and exhibits linear loss from omitting a strip around a cubic contact.

The midpoint emitter uses $c=5/256$ on the same near-tangent pair. `Max/Remeshing/NearTangentSlabMidpoint.lean` binds its decoded row and transpose to the two branch integrals. The physical residual obeys the squared bound $(27/2^{31})^2$ times the two full volume energies. A normalized work budget of $2^{-26}$ accepts this row and is violated by the exterior-only row on the constant first field coordinate with unit current.

From `proofs/`, replay `merci capture check near-tangent-slab --repo-root ..` with the pinned tools and run `lake build Max.Remeshing.NearTangentSlabCertificate Max.Remeshing.NearTangentSlabRegressions Max.Arithmetic.HeightOrderingRegressions Max.Remeshing.NearTangentSlabMidpoint`. From the repository root, run `cargo test --locked --test near_tangent_slab`.

### Height-dependent work at the midpoint cut

`Max/Arithmetic/HeightDependentMidpointGeometry.lean` uses $(a,0,bt)$ on the shifted field chart. The formal left and right intervals in the field inverse height are $(-g,1]$ and $(0,1-g]$. Both have midpoint $(1-g)/2$. The physical density is independent of $y$ and affine in that height, so integrating either interval gives its width times $f(x)=i(a-3bx^2(1-g)/4)$. The actual overlap uses the branch selected by the sign of $g$.

`emit_height_dependent_midpoint_row` evaluates those branch moments at $c=5/256$. The exact common scale $24\cdot256^9$ uses signed 128-bit words. `Max/Arithmetic/HeightDependentMidpoint.lean` binds the decoded row in both action orders and proves the stored-minus-full residual $\int_\rho^c 2gf$ for the true crossing $\rho$. Its normalized work bound is $27/2^{31}$ in the full parent volume norms. `Max/Arithmetic/HeightDependentMidpointMetrics.lean` proves the physical field Gram with diagonal entries $2$ and $167/90$ and off-diagonal entry $-1/2$.

`Max/Arithmetic/HeightDependentMidpointRegressions.lean` keeps the cut and field derivative fixed and evaluates the basis at the conductor inverse. On the unit second-column probe this increases the midpoint work by more than $2^{-20}$ and violates the $2^{-26}$ normalized work budget.

From `proofs/`, replay `merci capture check near-tangent-slab --repo-root ..` and run `lake build Max.Arithmetic.HeightDependentMidpoint Max.Arithmetic.HeightDependentMidpointRegressions`. From the repository root, run `cargo test --locked --test near_tangent_slab`.

### Quadratic vertical modes at the midpoint cut

`Max/Frontiers/QuadraticHeightMidpointGeometry.lean` uses $(a,0,bt^2)$ on the shifted field chart. A reference height interval of width $w$ and midpoint $m$ has second moment $w(m^2+w^2/12)$. The two assigned branches have the same $m=(1-g)/2$. Their different widths give inner works of the form $h+(1\pm g)f$, where $h=ibx^2(1-g^2)/4$ and $f=i(a-(3/2)bx^2(1/2-g/2+g^2/3))$. The exact overlap selects the branch by the sign of $g$.

`emit_quadratic_height_midpoint_row` evaluates the exact branch integrals at $c=5/256$ with common scale $96\cdot256^{12}$ in `i128`. `Max/Frontiers/QuadraticHeightMidpoint.lean` binds the captured row and transpose to these integrals. The common term cancels from the stored-minus-full work, leaving $\int_\rho^c 2gf$ for the true crossing $\rho$. The normalized bound is $27/2^{31}$ in the full parent volume norms. The field Gram has diagonal entries $2$ and $167/150$ and off-diagonal entry $-1/3$.

`Max/Frontiers/QuadraticHeightMidpointRegressions.lean` uses the same cut and field reconstruction and samples only the center of each vertical fiber. On the unit second-column probe the sampled-minus-exact work is $x^2w^3/8$ per fiber. It is positive on the correctly ordered right fiber at $x=1/2$. The integrated difference exceeds $1/32$ and the sampled work violates the $2^{-26}$ normalized budget against the full physical overlap.

From `proofs/`, replay `merci capture check near-tangent-slab --repo-root ..` and run `lake build Max.Frontiers.QuadraticHeightMidpoint Max.Frontiers.QuadraticHeightMidpointRegressions`. From the repository root, run `cargo test --locked --test near_tangent_slab`.

### Replay a stored quadratic-height row

`replay_quadratic_height` checks the two vertical chart polynomials in their registered roles, the base intervals $(-1,c]$ and $(c,1]$, and the exact stored row words. The row cut $c$ is on the $1/256$ grid. The independent bracket is on the $1/1024$ grid. It contains the cut, has strict opposite gap signs at its endpoints, and has an upper tick at most 512. For upper tick $H$ and maximum distance $R$ from the cut to either bracket endpoint in bracket ticks, the checker returns $3H^2R^2$ on scale $2^{41}$. Valid evidence above budget returns `Insufficient` with that same computed bound. Malformed evidence returns a typed error.

`Max/Frontiers/QuadraticHeightReplay.lean` binds the captured outcomes to disjoint physical ownership, inverse round trips on the true overlap, and the signed residual of both decoded action orders. The formal branch rule can include excess fiber between the cut and the crossing. The work bound charges that excess in the full physical parent volumes.

At cut $5/256$ and budget $2^{-26}$, bracket ticks $[18,21]$ certify debit $5292/2^{41}$ and $[15,25]$ give insufficient evidence for the same stored row. A second exact row certifies at cut $4/256$. The regression rejects rows made by midpoint sampling and by evaluating the quadratic field at the current inverse. `Max/Frontiers/QuadraticHeightReplayInverse.lean` proves the latter row changes just that inverse evaluation and exceeds the budget on the unit second mode.

From `proofs/`, replay `merci capture check near-tangent-slab --repo-root ..` and run `lake build Max.Frontiers.QuadraticHeightReplay Max.Frontiers.QuadraticHeightReplayInverse`. From the repository root, run `cargo test --locked --test near_tangent_slab`.

### Exact ownership at coalescing crossings and a fold

`verification/coalescing_ownership.rs` classifies signed $1/256$-grid points for two registered shears and one fold. The shear labels distinguish both simple crossings at $\epsilon=1/4$ and the double touch at $\epsilon=0$. `Max/Remeshing/CoalescingOwnership.lean` proves the extracted results on the full `i16` range. `Max/Remeshing/CoalescingOwnershipGeometry.lean` binds them to the independent chart inverses and half-open ownership. The fold at $\lambda=3/4$ includes the inner endpoints, excludes the outer endpoints and the gap, and owns the join once.

`Max/Remeshing/CoalescingOwnershipActions.lean` integrates the registered unit-density actions on physical regions. The declared positive-branch extension adds $1/3$ at the split and zero at the touch. The fold hull adds $1/6$ of exterior work. Duplicating the fold join changes point ownership with zero change to the unit fiber action. The shear inverse control shows that a current height can lie in the field reference interval while reconstructing a different physical point.

From `proofs/`, replay `merci capture check coalescing-ownership --repo-root ..` and run `lake build Max.Remeshing.CoalescingOwnershipActions`. From the repository root, run `cargo test --locked --test coalescing_ownership`.

### Uniform signed work across shear events

`Max/Whitney/UncertainShearWork.lean` integrates the intersection of two independent unit-depth shear charts for a height-independent density. When the absolute vertical gap stays at most one across the base, the directed residual width for the nominal-sign branch is bounded by twice the positive part of the gap radius minus the nominal absolute gap. The exact quadratic family includes the contact, two crossings and a shared vertical offset. Its saturated regime gives excess $10\eta/3$ at curvature $b=\eta/2$. Explicit chart and inverse bounds persist along this family, which refutes a uniform superlinear event bound based on those regularity constants alone.

The fixed two-mode rule uses the physical moments and both full-parent Grams for the modes $1,x$. Its signed matrix gives sharp normalized error $9/40$ over $0\le\eta\le1/4$. An admitted endpoint pair fails $11/50$. From `proofs/`, run `lake build Max.Whitney.UncertainShearWorkRegressions`.

## High-contrast patch energies

`Max/Contact/PenaltyKernel.lean` tests a proposed velocity–potential decomposition in exact rationals. Its lower bound uses a linear functional of the fine mode that every patch must reproduce from its current-driving voltage. A uniform upper bound needs both an affordable split of the mass energy and control of the voltage left after splitting.

On the periodic 3×3×3 fixture, conductances are κ, wᵧ and 1 S with 1 ≤ wᵧ ≤ κ. The gauged coupled mode carries zero current, is divergence-free, and has 54 J of energy in the stated unit parameters. For the three overlapping slab spaces that each omit one x layer, every decomposition whose individual pieces each satisfy the original pin costs at least 2κ/243 times that energy. If only the assembled potential must satisfy the pin, two unpinned slab pieces cancel their pin voltages and reproduce the mode for 36 J at every κ. The certificate tests original face rows even if the pieces vary transversely. Adding a single coupled coarse vector gives a split bounded by 5/2 on the x-dependent transverse-velocity slice. Even an unrestricted potential-only coarse correction leaves a lower bound proportional to κ. A stable hierarchy on general coefficient fields requires a separate construction.

`Max/Heat/ConductingChannels.lean` uses a different periodic 3×3×3 fixture. Nine x-directed rings conduct at κ S and their transverse links at 1 S. The imposed field points along the rings, so velocity cannot cancel their potential drops. With a one-second step and unit velocity mass, a 1 V offset on one ring costs 12 J on the fine grid. Any split over three slabs that each omit a different x layer costs at least κ/4 J, even with independent additive potential gauges and arbitrary slab velocities. A coarse space containing the channel offsets attains the fine energy. Suppose one fixed coarse space admits a split of every channel mode into a coarse piece and three floating slab pieces, each piece having zero strong-face voltage. For any k selected rings, the strong kernel of that coarse space has dimension at least k−1. A single prescribed channel mode can use its own one-dimensional coarse space.

`Max/Whitney/MagneticPressure.lean` probes the velocity response to a pressure gradient before imposing incompressibility. For an x-only mode with field along z, assume positive conductance is spatially constant within each face orientation. On a nonzero pressure mode the induced current has only a y component, which vanishes at the x Nyquist frequency. Only y-face conductance enters the magnetic part of the pressure response. On a three-cell period the composition of the two midpoint averages acts as 1/4 on mean-free x data. With unit spacing, density, field and time step, and zero viscosity, the pressure response relative to zero field is 1/(1+σᵧ/4). Raising the x-face conductivity alone and raising both x- and y-face conductivities give different pressure responses at the same maximum-to-minimum contrast κ > 1. Both give 4/5 when κ = 1. This is a discrete operator result. It supplies a test for a pressure approximation before choosing a solver.

## Public heat certificates

`Max.HeatPublicCertificate.public_zero_from_candidate_success` and
`Max.HeatPublicCertificate.public_port_from_candidate_success` state the
certificate contract for successful adapted executions of the two public Rust
methods. The replay interval contains exact replay heat. The gap bounds the
squared resistance-weighted replay current error. The steady interval contains
the unique steady heat, and the signed error interval contains the original
reported heat word minus that heat. The exact circuit decodes the stored
conductance words, the accepted and electrode potentials, the evaluator's
motional voltage words and the supplied ideal-port currents.

The adapted executions take the measured solve outcome and its matching circuit
and slices as inputs, including a finite prescribed port word per cell. The
motional evaluator body is opaque. The contract assumes the supplied motion
words are the binary64 words returned by the native evaluator on the original
faces and driving fields. The proofs assume IEEE binary64 round-to-nearest
multiplication and division for finite results. The captured bracket check
validates the square-root proposal.

Forest preparation is assumed to preserve the original measured currents and
port words. The ideal-port theorem assumes exact candidate and scratch storage
of the required shape for every successful candidate result in the zero-port,
seeded and port-only search modes. Each premise uses the measured circuit, the
corresponding prepared forest, and the original port and seed inputs. The storage
premises cover search modes skipped by a particular execution, including the
port-only search at a zero replay gap. The captured witness producers pass the
vectors and original circuit and ports to the acceptance kernel. Its success
proves every face witness total rounds finite and every original cell balances.
The witness adapter checks the two calls in Charon's typed output that reuse the
borrowed port slice and supplies their Lean handoff. The pinned Aeneas backend translates the producer branches and the
acceptance kernel.

Both signs of zero take the zero-port dispatch path. For loaded ports, a zero
gap returns replay directly. The required seeded and optional port-flow rescans
have independent allocation outcomes. `Max.Heat.HeatLoadedScanRegressions` checks
the captured loaded wrapper from accepted witness replay through certificate
assembly with both optional allocation outcomes. It returns a strictly tighter
upper bound when the optional reserve succeeds. A finite norm bound can
certify steady heat after an optional port-flow or tightening failure. A finite
signed bound can also rescue an infinite intermediate norm upper endpoint. The package
verifier independently checks replay, steady heat and the signed error against
small exact-rational circuit solutions.

From `proofs/`, check the dispatch, witness, enclosure and arithmetic
captures against the same checkout, then build the proofs.

```sh
max-proof-extract check --repo-root .. compact compact-update wide round signed \
    accumulator words rescan product heat-arithmetic heat-enclosure heat-wire \
    heat-witness heat-dispatch
lake build Max.Heat.HeatPublicCertificate Max.Heat.HeatPortBoundsRegressions Max.Heat.HeatLoadedScanRegressions
```

### Branch heat from two conductance probes

`Max.Heat.SteadyConductanceProbe` uses the old unit face response to derive one
nonnegative compliance for every increase on the marked conductance. The
heat response is `t U / (1 + t ρ)`, where `t` is the exact increase and
`U` is the squared baseline drop. Existence and uniqueness of steady heat
also cover floating cells.

`Max.Heat.BranchHeatProbeInterval` reuses the captured directed addition,
product, and quotient theorems for successful endpoint traces. The proof
uses the difference of the two probe totals directly. A reverse endpoint
touch forces the original marked heat to be exactly zero. The positive
denominator path encloses marked heat and the closed interval determines
the watt-limit verdict, including equality at its upper endpoint.

`Max.Heat.BranchHeatProbe` binds the exact topology, drive and untouched
conductances of the three circuits to that response theorem. The Rust
entry point checks the ordered circuits and supplies one borrowed drive
to all three heat-certifying solves. Native tests cover this host binding
and the interval control flow around the captured arithmetic primitives.

```sh
lake build Max.Heat.BranchHeatProbe
```

`Max.Heat.BranchHeatFeasibility` eliminates a single shared baseline by intersecting
the three shifted total-power bands. With compliance fixed, the three
pairwise differences give the exact heat interval for the shared response.
When compliance varies, the rational check uses an outer bound. A lower
bound on the weaker rise and an upper bound on the direct probe gap can
raise the compliance and heat lower bounds even if the probe bands overlap.

`Experiment.feasibility_sound` derives both relative changes from the same
original conductance and proves the decision for that circuit's marked heat.
`Max.Heat.BranchHeatFeasibilityRegressions` replays the exact power formula for a
seven-face circuit. Both probe readings occupy the same binary64 band.
The Lean check proves the heat is at least `1/56` W and therefore exceeds
`1/64` W. At a limit of `1/16` W, one circuit attains equality and another
exceeds it. Both match all three bands.

```sh
lake build Max.Heat.BranchHeatFeasibilityRegressions
```

`Max.Heat.BranchHeatProjection` eliminates the common baseline with quadratic
constraints in normalized compliance and absolute original drop. Open
input bands impose strict inequalities at active endpoints. A checked
rational cutoff compares the increasing probe-gap bound with the decreasing
physical heat cap using ordered products.

`Max.Heat.BranchHeatPhysicalCut` uses steady finite circuits with zero motional
voltage and zero ideal-port inflow. Clipping the steady potential to
`[0, V]` preserves every replay current when all electrode potentials
lie in that interval, including on floating components. With all
electrode potentials in `{0, V}` and `V > 0`, clipping between the
marked endpoint levels gives the test for the cut inequality. The cut
uses the same unit-face response as both probe laws.

`Experiment.projected_heat_fits_words` assembles the necessary
constraints from a matched experiment and its certified total-power words
under these two-level, zero-motion and zero-port assumptions. The marked
face must have distinct endpoints with at least one free cell, which gives
strictly positive compliance. The response-only model permits zero
compliance. For a single face directly joining electrodes at `0` and
`1` volt, its heat equals its conductance and is the entire total.
Additional faces can contribute to the total heat.
`Circuit::new` in Rust requires a free endpoint and distinct endpoints on
every represented face. The word adapter gives inclusive intervals.

`Max.Heat.BranchHeatProbeDesign` bounds the heat diameter of a common transcript
by interpolating the difference after clearing the two positive response
denominators. For equal widths and a fixed largest edit `L`, the continuous
optimum of this bound uses the smaller edit `L / (2 + A L)`, with `A` the
compliance cap. A planner still needs to bind the chosen edit to its exact
menu and safety evidence.

```sh
lake build Max.Heat.BranchHeatProjectionCircuit Max.Heat.BranchHeatProjectionRegressions Max.Heat.BranchHeatProbeDesign
```

`Circuit::decide_marked_branch_heat` shares the matched passive runs with
interval inference. On the cutoff path it passes the three stored marked
conductances, the weaker total's lower endpoint, the stronger total's upper
endpoint, the positive drive level, the watt limit, and the rational cutoff.
The captured `check_cutoff` kernel admits finite nonnegative binary64 words
and compares the two cleared inequalities inclusively. It uses bounded
128-bit significands with exact binary exponents. The kernel validates word
order and checks the two inequalities independently. Only the power-gap
check subtracts conductances or heat endpoints. Either false comparison
rejects the cutoff. Acceptance requires both comparisons to pass.
Arithmetic exhaustion yields a refusal when the cutoff remains undecided.

`Max.Heat.BranchHeatCutoffArithmetic` proves integer-unit decoding, alignment,
operations, and ordering for the extracted kernel. `Max.Heat.BranchHeatCutoffReplay`
connects its successful decision to the original steady marked heat under
the matched-experiment and captured-bound premises. The Rust controls use
production solves with identical probe bands and a separate exact heat tie.
`Max.Heat.BranchHeatCutoffAudit` checks the coincident-band circuit and the
smaller, unsound bound that would result from using the physical arm alone.

```sh
merci capture check heat-cutoff --repo-root ..
lake build Max.Heat.BranchHeatCutoffReplay Max.Heat.BranchHeatCutoffAudit
```

### Exact real branch-heat feasibility

`Max.Heat.BranchHeatRealProjection` reuses the finite comparison of shifted
baseline bounds over the reals and keeps separate endpoint tags. Row zero
is the sole zero conductance change. The original rational projection uses
the same order argument. A checked
positive combination can exclude an impossible conjunction when its
weighted atoms cancel and one strict atom has positive weight.

`Max.Heat.BranchHeatRealDecision` reconstructs the atoms from the transcript
and query. `Max.Heat.BranchHeatVirtualSubstitution` proves fibre feasibility
using root points, immediate right intervals, and the left tail. The
sign program uses rational columns of degree at most four, retaining
strictness and the zero branch at radical cancellation. A separate
control shows that cubic sign columns cannot handle the enlarged
quadratic fragment.

`Max.Heat.BranchHeatRootCover` uses exact distinct-root counts, total coverage,
and gcd coincidence to check every section and open sector. A cover
exists for every finite list of nonzero rational columns. Repeated-root
equality is accepted on the root section in its regression. The proof
assumes semantic root counts for a proposed table. `Max.Heat.BranchHeatCoveredDecision`
binds the cover to the transcript and query, proves the real decision
equivalence, and lifts an existing rational fit to the real model.
Native coefficient normalization, bounded arithmetic, and executable
Sturm count correspondence remain verifier obligations.

`Max.Heat.BranchHeatRealControls` checks the strict zero-compliance refusal,
independently tagged point contact, and a real fit with no rational drop.
`Max.Heat.BranchHeatPhysicalQuartic` checks a two-band real scalar transcript
whose above-limit fibre decision on $[1/2,3/5]$ requires degree four for
any finite set of rational sign columns in compliance. The boundary
attains the threshold. Changing the elimination order or narrowing the
acquisition contract changes the scope of that lower bound.

```sh
lake build Max.Heat.BranchHeatCoveredDecision Max.Heat.BranchHeatRealControls Max.Heat.BranchHeatPhysicalQuartic
```

#### Bounded equality-complete replay

`Max.Heat.BranchHeatZeroUpper` proves that a nonpositive upper endpoint
forces zero drop and baseline in every fit. One indexed pass checks
the original tagged bands and stops as soon as that upper endpoint
and an excluded zero settle the query. The experiment binding and
calibration are premises.

`Max.Heat.BranchHeatSparseCover` constructs the existing exact root cover
from ordered disjoint seed isolators, verified coincidences, and exact
distinct-root totals. The totals account for unlisted incidences and
endpoint safety, with repeated roots counted once.

`Max.Heat.BranchHeatBoundedReplay` checks a dense cover of singleton sections
and open sectors. Edit and row counts must fit 32 bits before compiler
reconstruction. The compiled column count must fit before arena sizing.
Exact width headers support preflight, including the GCDs and divisions
in normalized slope multiplication. A caller-supplied metered compiler
resolves selectors to sign constants or column indices within its
declared 64-bit output capacity. `Compilation.exact` is the noncomputable
reference. The dense arena covers replay-owned tables and live signs.
Standalone input columns stay caller-owned. Heat replay charges for its
compiled columns and indexed code while the dense arena is live.
Kernel and predicate evaluation have their own scratch charges.
Completion proves fit or exclusion for the exact transcript and query.
Admission identifies the oversized dimension. Width, storage, and
work refusals retain their stage and budget requirement. The exact
transcript control checks a closed zero-power fit and refusal when the
dense arena and retained code cannot coexist. Native decoding, root
arithmetic, and allocation correspondence remain open.

```sh
lake build Max.Heat.BranchHeatZeroUpper Max.Heat.BranchHeatSparseCover \
    Max.Heat.BranchHeatBoundedReplayRegressions Max.Heat.BranchHeatBoundedReplayTranscriptRegressions
```

#### Quadratic heat sections

`Max.Heat.BranchHeatFiberEvidence` checks local evidence for a fixed real
argument. With the positive-compliance atom present, the enabled
point and right-germ inventory covers every possible fit. A fit
checks all atoms of its candidate. An exclusion checks a constant
refutation or one blocker for every enabled candidate. Evidence
rejection carries no feasibility claim.

`Max.Heat.BranchHeatQuadraticOracle` evaluates sign columns of degree at most four
using five rational coefficients and one selected square-root
embedding. It forms a norm only in the opposite-sign branch that can
cancel. The section check verifies the defining equation and both
open interval bounds. With uniqueness from the outer cover, the
local evidence verdict is about that same section. The Pell control
derives the physical baseline floor comparison from the recurrence
and parity. The recurrence endpoints at indices 1649 and 1650 have
widths 2096 and 2098 bits. Direct norm products reach 4192 and 4195
bits. Native arithmetic and resource accounting are separate refinement
obligations.

`Max.Heat.BranchHeatDropFiber` compiles the physical constraints with drop
held fixed. Positive upper endpoints ensure a specialized floor row
has a constant linear coefficient when its quadratic term vanishes.
The compiler preserves the endpoint and query tags. A verified
bracket verdict proves fit or exclusion for the original transcript
at that selected drop. The original closed singleton control accepts
the quadratic point for `atMost 1/8` and a constant refutation for
`above 1/8` at the same algebraic section.

`Max.Heat.BranchHeatWeakEvents` proves that for distinct surviving edit
values, every interior frontier of the tagged drop set is a root of
an emitted nonconstant column of degree at most two. The five event
classes handle weak cap, tangency, floor, and triple contacts. On a
preconnected subset of `(0, 1)` avoiding those roots and the heat
threshold, the original tagged query has constant feasibility.
The controls retain the excluded frontier at `2/5` and the affine
zero-divisor floor contact at `15/32`. Native enumeration and
outer root-cover checking remain further integrations.

```sh
lake build Max.Heat.BranchHeatFiberEvidenceRegressions Max.Heat.BranchHeatQuadraticOracle \
    Max.Heat.BranchHeatDropFiberRegressions Max.Heat.BranchHeatWeakEventsRegressions
```

#### Frozen parallel-patch observations

`Max.Fracture.FrozenPatchReachableSummary` derives the three exact moments for
current, heat, and scalar mechanical power at all terminal drops.
Matched parallel bundles balance a free cell between electrodes at
opposite potentials and see the same signed drop. Native binary64
evaluation requires a separate rounding proof.

Under the fixed-drive update $g^+=g(1-e^2/2)$, equality of all three
readings through step $h$ is equivalent to equality of signed moments
through order $2h+2$. The circuit realization with positive conductances
requires $e_i^2<2$ to preserve positivity through updates.
For a fixed known set of $m$ distinct drives, that
receipt determines all future readings for every positive conductance
assignment exactly when $m\le 2h+3$. A linear capture through step $h$
needs at least $\min(m,2h+3)$ rational coordinates, and the bound is
attained. The guarded-path theorem also requires uniform availability
along a committed fiber and agreement of the read over its permitted
history differences.

`Max.Fracture.FrozenPatchReachableSummaryRegressions` gives an exact open
next-step heat interval $(589/256,639/256)$ at zero drop for one
four-face frozen summary. Its endpoints are feasible in the relaxed
problem that permits zero conductance. The regressions also exercise a
threshold-gated constant output and two unbound supports.

```sh
lake build Max.Fracture.FrozenPatchReachableSummary Max.Fracture.FrozenPatchReachableSummaryRegressions
```

#### Strict future heat from captured moments

`Max.Fracture.FrozenPatchMomentCertificates` binds the polynomial
$(1-x^2/2)^h(v+x)^2$ to the exact frozen-patch read at update $h$ and
terminal voltage $v$. A measured majorant and nonnegative guard
multipliers give a bound with a contact condition. At equality every
positive weight lies on a slack zero and every guard with a positive
multiplier is tight. A positive multiplier on a strict guard gives
a strict bound, including when the polynomial slack vanishes.
The controls cover optional zero-weight rows and a moment capture
whose true optimum has no tight majorant in the measured span.

`Max.Fracture.FrozenPatchLinearRefutation` checks nonnegative rational row
multipliers, exact cancellation and the combined upper value. A
negative combined upper value refutes real feasibility. A zero value
also refutes it when a strict row has a positive multiplier.

`Max.Fracture.FrozenPatchUnknownSupport` proves sharp next-step zero-drop heat
bounds $[20939/9216,2871/1024]$ for the capture $(8,5,29/8)$ on
$[-1,1]$. Exactly two distinct positive real atoms realize the full
interval. Open support removes the lower contact. Rational drive
locations exclude the upper contact. More than two distinct positive
atoms exclude both contacts.

`Max.Fracture.FrozenPatchUnknownDriveRank` proves that the first $2m$ signed
moments identify aggregate conductance when each candidate has at most
$m$ unknown drives. Positive rational candidates show the cutoff is
sharp. On the signed unit interval, all-voltage capture through update
$r$ determines the next zero-drop heat uniformly exactly when
$m\le r+1$. For larger caps, two disjoint positive rational supports
match the full captured history and disagree at that heat probe.

```sh
lake build Max.Fracture.FrozenPatchLinearRefutation Max.Fracture.FrozenPatchMomentCertificatesRegressions \
    Max.Fracture.FrozenPatchUnknownDriveRankRegressions Max.Fracture.FrozenPatchUnknownSupport
```

#### Exact heat with rational drives

`Max.Fracture.FrozenPatchRationalHeatWitness` checks strict ordering, the
closed support, positive weights, and moments of degree zero, one,
two and four. The index fixes the number of rows. Accepted rows
agree with the captured current, heat and work at every initial
terminal voltage and attain the exact next zero-drop heat.
`Max.Fracture.FrozenPatchRationalHeatWords` clears the two common positive
denominators and proves the integer check equivalent to the
rational replay. This states the target for a bounded Rust extraction.

`Max.Fracture.FrozenPatchTwoAnchorHeat` decides the fragment with anchor
drives $1/4$ and $1$ using one rational square test. Inside the
physical heat interval, `Max.Fracture.FrozenPatchMeanAnchor` classifies
mean-anchored fits by even signed valuations at every prime congruent
to two modulo three, including primes dividing denominators.
At $599/256$, two atoms and the fixed two-anchor family fail. At
$7525/3072$, the mean-anchored family fails. Both targets have
accepted three-row witnesses.

Write $L=20939/9216$ and $U=2871/1024$.
`Max.Fracture.FrozenPatchRationalFourAtoms` constructs a checked four-row fit
at every rational heat in $(L,U)$ by sign bisection and mixing. The
reduced target denominator bounds the required depth. Allowing up
to four rows gives $[L,U)$. Exactly-three attainment throughout
$(L,U)$ remains unresolved.

`Max.Fracture.FrozenPatchRationalHeatEncoding` proves that a drive denominator
cap $D$ gives $U-H \ge 1/(1024D^4)$. For exactly three rows,
`Max.Fracture.FrozenPatchRationalLowerContact` gives $H-L \ge 29/(18432D^2)$
with the same drive-only cap. Splitting the interior contact matches
the quadratic rate at $D=24n$. Four fixed nodes with denominators at
most 24 can approach the lower contact by changing their weights.

```sh
lake build Max.Fracture.FrozenPatchRationalHeatRegressions Max.Fracture.FrozenPatchRationalHeatEncoding \
    Max.Fracture.FrozenPatchRationalLowerContact Max.Fracture.FrozenPatchRationalHeatWords
```

#### Exact three-drive families

`Max.Fracture.FrozenPatchThreeDrive` proves that the first three moments uniquely
determine the masses on three ordered nodes. With positive interpolated
masses and closed support, the remaining quartic identity is equivalent
to the original exact heat witness check.

`Max.Fracture.FrozenPatchThreeDriveFamilies` constructs checked nodal rows for every
rational parameter in `[7/10, 5/7]` and symmetric rows on `(-t, 0, t)`
under the stated square and positivity guards. Both families include
small exact examples. `Max.Fracture.FrozenPatchThreeDriveNodalDecision` gives a
reference membership test for the selected nodal interval. The endpoint
heats reject out-of-range targets before search. A denominator divisibility
proof puts every candidate on one rational grid. Exact bisection tests
at most the bit length of its grid size. The module also excludes every
rational nodal parameter at
`23271/10240` and `25838951/9216000` using residues modulo 23 and 13.

`Max.Fracture.FrozenPatchThreeDriveNearContactRegressions` reconstructs the two near-contact
triples from small rational seeds. The existing division-free integer
check verifies their common-denominator rows. The resulting positive
three-drive witnesses lie strictly inside the support and attain those
same targets. General three-drive attainment remains open.

`Max.Fracture.FrozenPatchThreeDriveCrossTrace` recognizes the cross-trace parameter
image by exact rational square checks on both branches. The lower branch
returns `5/6` at heat `118891/46080`. Only the upper branch passes at
`27549/11264`, returning `3/2`. The direct endpoint formula gives accepted
rows for every rational parameter in `[3/4, 1]`. At heat `8249/3072`, a
guarded doubling recovers the archived nodes and the integer row check
accepts their encoding. All input fields fit `i128`, and the direct
scaled fourth-moment term has a 202-bit magnitude.

`Max.Fracture.FrozenPatchThreeDriveDirectSeeds` decides fits of the prescribed
node shapes `(-s, s, 1)` and `(1/20 - s, -1/20, 1/20 + s)` and returns
interpolated rows with exact fit evidence. The samples at `13/5` and
`400991/144000` pass the integer moment check. In the second shape the
discarded auxiliary root equals the middle drive `-1/20`, with three
distinct supported nodes. The checked triple at heat `11339/4096` has
middle drive zero and a repeated auxiliary root. Its heat fails the
fixed `-1/20` shape test.

`Max.Fracture.FrozenPatchThreeDriveOuterPair` returns every rational middle root
for a supplied outer pair, with a single entry for a double root. The
original check filters the solved middle nodes. Controls cover two
physical roots, one physical double root, a zero-mass root paired with a
physical root, and a positive nonsquare discriminant with no rational
root. A caller can exhaust a finite list of outer pairs using this test,
with no height cap on the inferred middle node.

```sh
lake build Max.Fracture.FrozenPatchThreeDriveNodalDecision Max.Fracture.FrozenPatchThreeDriveNearContactRegressions
lake build Max.Fracture.FrozenPatchThreeDriveCrossTrace Max.Fracture.FrozenPatchThreeDriveDirectSeeds \
    Max.Fracture.FrozenPatchThreeDriveOuterPair
```

#### Remaining zero-drop heat

`Max.Fracture.FrozenPatchLifetimeHeat` identifies the sum of zero-drop heat
reads from update $t$ onward with twice the surviving conductance on
nonzero drives, for squared drives at most two. Its finite balance
accounts for heat already read and the remaining budget separately.
With nonnegative conductances and a positive decrement
$\Delta=H_t-H_{t+1}$, two exact readings give the lower bound
$H_t^2/\Delta$. With positive initial conductances and squared drives
below two, equality holds exactly when the nonzero drives have one
common squared value.

The exact readings $H_0=1$ and $H_1=1-a/2$ with $0<a<1$ permit
arbitrarily large lifetime heat on two positive rational drives when
the capture omits total mass. On the signed unit interval with
positive rational weights and rational drives, every rational budget
above $2/a$ is attainable on three distinct positive drives. Equality
is attainable exactly when $a$ is a rational square. `checkBudget`
decides whether a proposed lifetime is attainable and returns `none`
outside the admitted calibration family.

A certified lower bound on nonzero squared drives gives a finite
upper bound from the present heat. Three exact heats at voltages
$-1,0,1$ on one state give the exact lifetime budget when the inert
mass is also known and every squared drive is at most two. At drive
two the algebraic remainder still exists and the heat series diverges.

For every positive deadband, two rational one-face states with the
same unit initial mass produce the same zero-drop sensor trace at all
updates and have lifetime heats zero and two. The proof applies to the
declared deadband, which reports zero at or below its threshold.

```sh
lake build Max.Fracture.FrozenPatchLifetimeHeatRegressions
```

#### Lifetime heat from noisy probes

`Max.Arithmetic.FiniteProbeRecovery` proves that the greatest target gap at a
shared noisy transcript is twice the unrestricted minimax radius
for a nonempty compact convex outcome set. The raw affine envelope charges
each original error independently. For a derived read `T y`, the
debit uses the pulled-back row `Tᵀ c`. The controls exhibit error
cancellation between cumulative masses and a marginal error vector
that has no common raw source. One unpaired signed voltage can hide
a lifetime difference that reflecting and averaging the states exposes.

`Max.Arithmetic.FiniteProbeAffineAttainment` attains the global minimax radius
with an affine estimator, including dependent reads and zero read rank.
`Max.Fracture.FrozenPatchNoisyDesign` applies the result to the compact convex
image of finite frozen-patch outcomes at fixed mass and positive floor.

`Max.Fracture.FrozenPatchNoisyProbeCertificates` replays exact rational
polynomial identities on nondegenerate active intervals and evaluates
singleton support directly. A coefficient vector indexes the original
raw reads. Indexed reads and witness atoms use arrays.
Caller-supplied limits preflight counts, input widths, scalar epochs,
expanded degrees and conservative intermediate integer widths.
Zero multipliers and zero endpoint terms skip their expansion.
Resource refusal names the limit and has a distinct result from
rejected evidence.

The checker proves upper and lower bounds and strict incompatibility.
A separate checked rational patch witnesses compatibility. Both lanes
validate nondecreasing epochs. The controls attain both ends of
$[21/200,29/50]$, check cutoff equality, and distinguish conflicting
raw repeats from repeats that meet at an endpoint. Native replay also
requires checked bounds on arithmetic intermediates.

`Max.Fracture.FrozenPatchNoisyDualContact` gives two exact raw heat readings
that force lifetime one. A measured nonnegative slack restricts the
positive-weight drives to zero and one half. Every affine majorant or
minorant tight at both contacts would have to meet an impossible
derivative condition. The proof constructs measured bounds
$1-epsilon$ and $1+epsilon$ for every positive $epsilon$.

```sh
lake build Max.Arithmetic.FiniteProbeRecoveryRegressions Max.Arithmetic.FiniteProbeAffineAttainment \
    Max.Fracture.FrozenPatchNoisyDesign Max.Fracture.FrozenPatchNoisyProbeCertificatesRegressions \
    Max.Fracture.FrozenPatchNoisyDualContact
```

#### Replay on exposed noisy support

`Max.FrozenPatchNoisyProbeCertificates.checkExposure` checks nonnegativity
on the original support and an exact zero upper value within the same
rational replay budget. Success is a unit result. The strict separator
continues to require a negative value.

`Max.Fracture.FrozenPatchNoisyEndpoint` proves that an original-record zero exposure
restricts every positive atom to an admissible zero. Each nonzero multiplier
also forces its original raw prediction to the upper or lower facet selected
by its sign. The restricted upper and lower rules require complete coverage
of all admissible zeros and retain the original error debit. Cutoff verdicts
require independent compatibility evidence. Complete contact coverage is a
Lean premise of the general rules.

`Max.Fracture.FrozenPatchNoisyEndpointRegressions` checks an attained lifetime one
with half the mass at zero and half at one half. Its coverage proof uses
the exact repeated-root factorization, and a smaller degree budget
exercises resource refusal on that fixture. Repeated noisy reads
exercise a touching pair of facets and strict separation.

`Max.Fracture.FrozenPatchNoisyQuadraticContact` checks a three-read record with all
radii `1/1000`. An exposure in the positive square-root embedding of six
forces the two contacts zero and `1 - sqrt(6)/6`. Restricted rational
rows give equal endpoint values of one. Every compatible state uses the
irrational contact. The rational value and derivative equations make each
rational first exposure trivial, even with separate raw-facet
multipliers. Every rational original-support majorant strictly exceeds
the endpoint.

```sh
lake build Max.Fracture.FrozenPatchNoisyEndpointRegressions Max.Fracture.FrozenPatchNoisyQuadraticContact
```

#### Optimal noisy design at one update

`Max.Arithmetic.FiniteCausalProbeRecovery` indexes a deterministic policy by its remaining
scalar-read budget and earliest legal epoch. Every feasible run uses one
state and the full raw error box. A pair whose predictions differ by at most
twice the allowance at every legal query generates a common midpoint run,
including policies that stop early. The exact two-read criterion chooses
one legal second query for each feasible first response and bounds the
target gap of every pair that can share both reads.

`Max.Fracture.FrozenPatchOneUpdatePhases` checks the six one-update noise regimes
for a drive floor strictly between zero and one and squared voltage cap at
least one minus the squared floor. It compares the affine bound to half
the lifetime gap of a normalized radial pair and checks the regime ties.
`Max.Fracture.FrozenPatchOneUpdateModel` lifts those witnesses to finite signed
patches. `Max.FrozenPatchOneUpdateDesign.minimax` gives the same physical
radius for fixed and causal design at every budget of at least two reads.
It supplies a fixed schedule of at most two raw reads. The hard-pair lower
bound applies at every finite budget. Exact square roots set the signed
voltages in the mathematical experiment.

`Max.Fracture.FrozenPatchOneUpdateRegressions` exhibits a pair attaining the
radius `89/289` at unit mass, floor `3/5`, cap `4/5`, and raw error
`1/100`. Its epoch-two zero-voltage disagreement of `817/21250`
exceeds twice that allowance. Two opposite raw reads at epoch two
attain a smaller upper radius of `8493534316/34680581191` for the
longer deadline.

```sh
lake build Max.Fracture.FrozenPatchOneUpdateDesign Max.Fracture.FrozenPatchOneUpdateRegressions
```

#### Sharp noiseless lifetime width

`Max.Fracture.FrozenPatchNoiselessProbeWidth` proves the sharp width
$4M/(1+T_n((1+d^2)/(1-d^2)))$ for finite real patches with positive
conductances and known total mass $M\ge 0$. Each drive is zero or
has magnitude in $[d,1]$, where $0<d<1$.
The $n$-read zero-voltage sequence uses epochs zero through $n-1$.
The finite extremal pair matches every voltage through those epochs.
The lifetime target sums the physical zero-drop heats. The
horizon-one controls distinguish the sharp algebraic pair with gap
$18/25$ from a rational-drive pair with gap $70/99$. Without the unit
drive cap, the squared-drive-two domain admits a larger one-read gap.

```sh
lake build Max.Fracture.FrozenPatchNoiselessProbeWidthRegressions
```

## Registered Cartesian-box transfer

`Max/Arithmetic/RegisteredBoxTransfer.lean` proves the captured tensor lookup and its two contractions. The lookup uses the registered x, y and z knot indices and bounds-checks each flattened table offset. The lookup theorem takes the per-coordinate bounds as its `Indexed` premise. It reads the conductor-normal hat average on the field segment and the two field transverse hat averages on the conduction patch. Orthogonal axes contribute zero. The same coefficient numerators appear in the voltage and transpose weak-load sums. Their work identity holds for signed inputs and a common denominator, including when the contracted sums change sign.

`Max/Arithmetic/BoxTransferGeometry.lean` connects the captured clipped affine-wing and two-wing averages to exact integrals. `Max/Arithmetic/BoxTransferAssembly.lean` proves that successful native population stores those averages in each slot at the actual knot and interval bounds. The proof derives the table size, the normal and transverse layouts, and the necessary lookup conditions from the admitted grids, width multiples, and oriented face and edge index domains. The positive per-axis scales and checked common denominator bound the tensor products.

`Max/Arithmetic/BoxTransferAdmission.lean` follows the native knot scan. On each axis the constructor checks the conductor grid, then the field grid, then both outer endpoints. Each grid must have 2 through 64 strictly increasing knots. `Max/Arithmetic/BoxTransferWidth.lean` proves that Euclid's loop and the checked width fold return the least common multiple of the adjacent widths of a valid grid exactly when it fits in a `u64`.

`Max/Arithmetic/BoxTransferEntities.lean` proves the native count for each orientation. A face uses knots in its normal direction and intervals in both transverse directions. An edge uses intervals along its axis and knots in both transverse directions. The total is the sum of the three products of those extents. `Max/Arithmetic/BoxTransferRegistrations.lean` follows the native vector fills in X, Y, Z order. Within each orientation, z varies fastest, then y, then x. Every in-bounds index occurs exactly once. The count fits a 32-bit or 64-bit index, and every push fits the requested reservation.

`Max/Arithmetic/BoxTransferConstructor.lean` proves that the width-based constructor
returns the first axis admission error in x, y, z order. For valid grids,
per-axis scale registration reports `Denominator` exactly when twice the
product of the two width LCMs exceeds `u64::MAX`. After support and pair
count admission, an oversized combined scale also reports `Denominator`
before allocation. On a successful width-based replay, the proof recovers
the original scale, assembled tables, and ordered face and edge vectors.

`Max.Arithmetic.BoxTransferConstructorSuccess` proves that the public constructor
forwards every successful width-based result, including its exact scale.
After a scale refusal it checks equality of all three corresponding knot
lists. Matching grids use unit-spaced axes of the same lengths and
denominator 8. `Max.Arithmetic.BoxTransferMatchingGeometry` proves that physical
coefficients on matching grids depend only on orientation and endpoint
incidence. An aligned pair with all three incidences has coefficient `1/8`.
Every other pair has coefficient zero. `Max.Arithmetic.BoxTransferMatchingRegressions`
checks `[0, 100, 201]` at denominator 8 and `[0, 2, 5]` at 373,248. Changing
only the last axis's interior knot from 100 to 101 still gives the scale
refusal. The native coprime-grid regression checks all
1,944 coefficients and both signed actions against independent volume
integrals.

`Max/Arithmetic/BoxTransferActions.lean` follows the public voltage and weak-load methods through their shape checks, output allocation, and every contraction. For any successful constructor, `actions_of_new` gives a voltage row per face for an edge input of the registered length, and a transpose column per edge for a face input of the registered length, when the output reservation succeeds. The constructor supplies the coordinate bounds used for same-axis lookups. Orthogonal pairs return zero before table lookup.

`Max.Arithmetic.BoxTransferPhysical` proves that both constructor paths preserve the
original face and edge orders. Dividing the public coefficient numerator
by the returned denominator gives the volume coefficient of the original
grids. The same normalization gives the physical row and transpose column
sums for the two public actions.

The face-flux basis uses the same positive-coordinate interpolation as `Max/Arithmetic/BoxFluxHeat.lean`. Comparing circuit heat additionally requires physical face coincidence. Each represented face's conductance must equal the reciprocal of the sum of the geometric half-link resistances on its occupied sides.

The exact native control in `tests/box_transfer.rs` uses the 2×2×2 conduction mesh and the shifted 3×3×3 field mesh. An independent quadratic-primitive calculation checks every assembled coefficient and the common denominator. Independent integration of the constant current checks all 144 deposited edge loads. The manufactured $(1,2,-1)$ field gives side supplies $(+1,-1,+2,-2,-1,+1)$ A and 6 W in both actions. A line-path control gives the same axis totals and work with different individual weak loads. A second pair has different knot counts in all three axes of each mesh and independently checks ordered registration and both actions. A large-denominator control exercises the wider arithmetic needed for scaled fractions and exact work.

From `proofs/`, replay the capture and build the box-transfer proofs with the pinned tools.

```sh
max-proof-extract check box-transfer --repo-root ..
lake build Max.Arithmetic.BoxTransferMatchingRegressions Max.Arithmetic.BoxTransferPhysical Max.Arithmetic.BoxTransferWidthRegressions
```

The replay includes the two standard-library `Option` methods used by `?` in the width fold. On overflow the residual is `None`. Its zero discriminant satisfies the compiler intrinsic's guard. The replay checks knot admission, width arithmetic, entity counts, registration order, table population, the public coefficient lookup, and both public actions together. Allocation success or refusal is an external input.

## Orientation during affine tetrahedron motion

`Max.Remeshing.AffineTetrahedralMotion` pairs material vertices by their original
indices. Evaluating the mixed determinant at equal edge times gives the
cell's signed determinant at that time. Strict signs at the eight corner
choices imply the same sign on the whole closed time interval. Every
strictly oriented affine motion admits a finite uniform rational grid
of such checks. This existence result allows arbitrary subdivision counts.

`Max.Remeshing.TetrahedronMotionNativeArithmetic` checks the captured edge differences,
interpolation numerators, determinant intermediates, and six mixed signs.
`Max.Remeshing.TetrahedronMotionNative` links the captured endpoint and time-ordered
grid scan to the original real motion. For a nonzero `u16` subdivision
count, the check returns a verdict and accepts exactly the supplied grid
certificate. A definite refusal exhibits a zero or reversed determinant
at the reported time. An uncertified interval refutes its mixed sign
test and can occur on a strictly oriented path.

The public Rust controls include a quarter turn that needs subdivision,
a touch without sign change, an inversion between positive start,
midpoint and end determinants, and an inversion caught only by the final
mixed sign on a one-interval grid. A constant-volume shear fails the first
mixed sign at every subdivision count in the native profile, as checked
in Lean. The result concerns one cell and assumes its material vertex
correspondence. Mesh collision certificates would need to relate the
motions of different cells.

```sh
merci capture check tetrahedral-motion --repo-root ..
lake build Max.Remeshing.TetrahedronMotionNative
```

## Whitney seam verdicts

The chain, tree and seam-graph checkers share the primal and adjoint verdict
kernels in `src/patch_curl/chain/verdict.rs` and the witness wrapper in
`src/patch_curl/chain/witness.rs`. The capture includes the field, multiplier
and reaction decoders, the primal trace and work scans, the adjoint's two
ordered incident reaction sums, the equilibrium scan and the budget tests.
Both paths carry one energy accumulator across patches.

From `proofs/`, check the capture with the pinned Charon and Aeneas binaries,
then build the refinement and refusal regressions.

```sh
max-proof-extract check frozen-work ellipsoid-curl whitney-verdict --repo-root ..
lake build Max.Whitney.WhitneyIncidence Max.Whitney.WhitneyIncidenceRegressions \
    Max.Whitney.WhitneyWitness Max.Arithmetic.CheckedRefinementRefusal
```

The verdict capture reuses the checked rational and matrix kernels from
`Max.Generated.EllipsoidCurlSource`. The native extractor compares the shared
declarations before linking them and checks the resulting Lean file byte
for byte.

The capture also runs the incidence builder after its two reservations.
On registered endpoints, `Max.Whitney.WhitneyIncidence` proves that each seam appears
once per side, the vectors fit those reservations, and each offset segment
contains exactly the patch's seams in declaration order. The two returned
layouts give the incidence arrays used by the verdict proof. A regression
keeps the offsets and all seam IDs while moving IDs to the wrong patches.

`Max.Whitney.WhitneyWitnessDecode` proves that each successful decode preserves the
registered widths and returns the normalized rational words. Its decoder
equations also keep the exact shape tags, indices and expected and actual
lengths. The capture binds each nonzero denominator read to a width-specific
subtype projection after checking the pinned getter and the inner niche layout.
It reads `rust-src` from the pinned nightly sysroot to check the transparent
outer `NonZero` declaration.
A reserve step supplies the outcome of each reached heap reservation. The
equations retain the element type, capacity and order of those requests.
Each shape test precedes the corresponding reservation.
The source check follows the production heap adapter through
`Vec::try_reserve_exact`, including the requested capacity, returned vector
and allocation error.

`Max.Whitney.WhitneyWitness` composes decoding with the typed verdict schedules.
Under registered full or reduced tables and the original receipt encoding,
the checker returns the first error with its payload, or succeeds. The graph
and tree projections wrap the same chain error in `Patches`. The payloads
retain the mismatching seam and edge, work row, or patch and column. The
underlying verdict decides `Admits` or `Excludes` when arithmetic completes.
Arithmetic refusal leaves the exact decision open. Geometry registration,
chart checking and the system allocator supply the inputs to this replay.
The extraction also checks the Charon bodies of the production forwarding
methods for the selected topology, receipt, chart blocks and witness order,
and for the final tree and graph error mapping.

## Passive ports and staggered wave defects

`Max.BackwardEuler.PassiveFeedback` models a contractive child in a positive block metric
and a return map preserving the interior metric. A certified lift of the
feedback equation gives the whole exterior response and pulls back the
child's slack. Finite interior dimension guarantees a lift over the original
ordered field, even when the feedback equation is singular. An internal
source must be orthogonal to every hidden mode, and a linear internal
observable must vanish on those modes to be unambiguous. The rational
regressions include a lossless family with no uniform residual-only error
bound. The infinite-dimensional example shows why the existence theorem
needs a dimension or range hypothesis.

`Max.Contact.ResidualTarget` checks the algebra behind a factor `T = W D` from the
original feedback residual to a requested target. A compatible load has
one exact target value. A separately reported output retains its own
discrepancy in the signed error identity. A checked metric adjoint and a
quadratic bound in the target space give the same gain bound on the
residual space. The original-system quadratic bound also certifies
target descent when the target metric is positive definite.

`certificate-replay` captures the two crate-private checkers in
`src/certificate_replay.rs` and compares the generated Lean after
stripping trailing blanks. The checkers borrow exact
row-major words with one positive unsigned 32-bit denominator and a width
from 1 to 64. Signed 32-bit entries and unsigned 32-bit weights fit the
proved `i128` bounds. `Max.Frontiers.CertificateReplayArithmetic` bounds every
prefix by `2^68` for a bare dot and `2^100` for a weighted dot.

`Max.Frontiers.CertificateReplayDense` proves the captured inverse-defect verdict
from the cleared integer identities. The decoded mass has a positive
Gram floor, and the submitted left preconditioner gives a positive squared
lower margin on the mass-represented operator. `Max.Frontiers.CertificateReplayFeedback`
proves the captured compatibility, factor and tolerance checks. A passing
witness gives a particular solution and places the reported scalar within
the submitted closed tolerance of the same target for every solution of
the original equation, including a singular one. The controls exercise
a nonsymmetric operator with a noncommuting preconditioner and a
rank-deficient feedback matrix.
The inputs supply the operator, mass, feedback equation and target directly.
Run `lake build Max.Frontiers.CertificateReplayControls` in this directory and
`merci capture check certificate-replay` from the repository root.

`Max.Whitney.ProjectedCoarseCorrection` transfers two-sided primal inverse bounds
through the supplied matrix. For a physical pressure comparison the caller
must establish that it represents the intended observation in the registered
compatible quotient coordinates. A strictly deficient compression gives
a missed pressure direction when the actual correction image is too small.
Given an invertible simultaneous diagonal congruence, count the entries
`s i < η * p i` in the baseline and metric. This count is a lower bound on the
rank of every additive correction meeting the lower factor `η`.
When the pressure metric is positive definite, the endpoints are ordered,
and the baseline already meets the upper endpoint, a positive addition of
exactly that rank meets both endpoints. A positive tail bounded in the same
pressure metric spends its proved bound from the lower margin and preserves
the upper endpoint. A reference tail needs a comparison to the pressure metric.

`Max.Whitney.ProjectedCoarseCondensation` uses a verified cross solve with a
symmetric hidden pivot. For a load with zero hidden component the Schur
solve preserves every visible response, including when the pivot has a
kernel. The rational controls include a full but weak pressure image,
an invisible column coupled through the energy, and a singular pivot
with a nonzero cross block.
Run `lake build Max.Whitney.ProjectedCoarseCorrectionControls Max.Whitney.ProjectedCoarseCondensation`.

`Max.Contact.SingularLowRankInertia` gives an exact reduction for an update with
an invertible symmetric border. The supplied old coordinate split separates
a nonsingular pivot from its kernel. A supplied coupling split exhibits the
range rank and the kernel of the coupling on the border. Each coupled
direction contributes a hyperbolic pair to the bordered form. The
remaining form is restricted to the border kernel. Subtracting the indices
of the negative inverse border gives both sign counts of the edited form. The
reduction also gives its radical dimension, including exact ties. The
rational controls keep both diagonal restrictions fixed while changing
the complete verdict among strict positivity, a tie, and a negative
direction. They use the update theorem itself to admit the exact tie.
Run `lake build Max.Contact.SingularLowRankInertiaControls`.

`Max.Contact.GuardedLinearCertificate` checks exact rational combinations of
registered affine rows over real variables. Both sides of a split are
required, and conditional rows need their registered guard in the true
branch. A strictly positive weight on a strict row can make a zero
constant contradictory. `Max.Contact.GuardedLinearCertificateControls` checks
guard ties, forged row references, and the terminal
inequalities after occupation eligibility. Run
`lake build Max.Contact.GuardedLinearCertificateControls` in this directory.

`Max.Contact.SingularElimination` takes an inner inverse of the removed pivot
with its product identity. The reduced equation carries a compatibility
row and a variable in the pivot kernel. Reconstruction and reduction
preserve solution sets. The residual transport keeps the removed row's
contribution to the remaining seam, and a reduced target factor pulls
back to the original equation. A gain bound on the pulled-back factor
uses the original residual metric.

`Max.BackwardEuler.PassivePrincipalElimination` proves a special case for an aligned
principal pivot in an orthogonal port split. A joint energy bound on the
feedback and output makes the homogeneous retained drive compatible in
finite removed dimension. Hidden pivot modes are invisible in the
retained feedback and the physical output. Every exact principal lift
preserves the joint energy bound on the retained space.

`Max.Contact.SingularEliminationRegressions` exhibits a missed compatibility row,
a hidden mode fixed by the remaining seam, and a fixed original residual
with arbitrarily large transported effect. A joint-energy-preserving
two-channel cycle has identity diagonal blocks and requires squared
gain at least `1/t²`. The controls also check the reporting discrepancy
and a sharp gain in unequal metrics. Run
`lake build Max.Contact.SingularEliminationRegressions Max.BackwardEuler.PassivePrincipalElimination`.

### Supported feedback targets

`Max.Contact.LocalResidualTarget` checks a factor that uses only the retained
original residual coordinates. A tail uses independently validated
positive-definite metrics. Direct positivity of the original state
slack and a target-sized Gram bound with a checked adjoint identity
give the same acceptance claim. The dual bound allows witnesses
outside the compatible residual range. A tail bound and a separate
compatibility proof give a unique exact target. The correction theorem
adds a separate allowance for the submitted output discrepancy.

An original residual invisible to the retention map can rule out every
factor with `W.comp P = W` at the proposed gain. The converse assumes
an idempotent retention map and a supplied residual-metric orthogonal
projection from the compatible residual range onto its invisible
subspace. The replay checks a proposed factor directly.

`Max.Contact.WeakBlockTarget` cancels the target dependence on the weak Schur
block using a checked strong solve and a block identity. The factor
acts on both blocks of the original residual. A geometric truncation
charges the norm of selecting the strong block in the original metric.
A boundary variant checks a strict return margin and the gain from
original forcing into the boundary trace.

`Max.Contact.WeakBlockTargetRegressions` proves a uniform ten-hop radius at
tolerance `1/1000` on the coupled path with unit metrics. At the zero
Schur parameter one original coordinate suffices. The two-vertex
instance exercises the general factor and tail theorems at this
singular endpoint, with an exact one-term truncation error of `3/4`.
A fixed target perturbation creates a hidden-mode obstruction at zero.
On the shrinking positive parameters, an exact unit residual at the
last vertex defeats every proper prefix for tolerances at most `1/4`.

```sh
lake build Max.Contact.LocalResidualTargetRegressions Max.Contact.WeakBlockTargetRegressions
```

### Boundary certificates through rank loss

`Max.BackwardEuler.LocalFeedbackBoundary` lifts a geometric solve on an invariant
observed channel to the original residual norm. It checks separate
state and residual transports and charges the residual transport's
gain. A quotient of a boundary return checks intertwining, target
invisibility, and injection from the original residual. A finite-step
alternative bounds the forcing by the block length when the individual
steps are nonexpansive and the checked block is strictly contractive.
The norm bound and physical support give the existing `HasTail`
contract in the registered inner product metrics.

`Max.BackwardEuler.PassiveBoundaryPath` proves the mixed four-coordinate path's
driven child contraction, seam isometry, and observed quotient. For
uniform hidden attenuation `1 − δ`, the defect has least norm gain `δ`
for `0 < δ ≤ 1/2`. At zero the hidden cycle has a kernel that the target
annihilates. Ten terms give a tail gain at most `1/1024` in the full
original residual norm uniformly over the hidden parameters. With at
least eleven vertices the retained window contains forty original slots
at radius nine. The factor has twenty nonzero coefficients, and the
scalar trace uses two slots in the radius-ten replay collar. Short paths
use the same polynomial with the whole graph retained. Local replay
relies on admission of the component and seam rules throughout the path.

`Max.BackwardEuler.BoundaryWitnessBudget` checks original-row and seam coverage. The
reference packet requires each serialized field to fit its declared
width, including the signed 64-bit numerator and unsigned 64-bit
denominator of each reduced rational. Under that encoding requirement,
the checked counts give 576 witness bytes and a 3524-byte cap including
the forty original rows and collar metadata. A hidden amplitude `a/b`
with `0 ≤ a ≤ b < 2^32` and `b > 0` gives original-row coefficients that
fit. The passive amplitude `2^(-80)` gives a retained coefficient with
denominator `25 · 2^76` and exceeds the reference width. Forming the row
product uses at most sixty rational multiplications. The separate
whole-residual squared-norm reduction is bounded by `2^84` for signed
32-bit words and at most `2^20` vertices. The signed minimum word attains
the bound at maximum size.

`Max.BackwardEuler.BoundarySignedCompletions` proves that a remote seam sign can
preserve the recorded rows and seams while changing the target from
`(m−1)/m` to `−(m−1)/m` on the same complete unit residual. Both passive
completions have exact full squared gain `5/4`. For `k` retained vertices
in either completion, the optimal squared prefix error is
`(m²−k)/m²` when `1 ≤ k ≤ m²`. The ordinary drive has the same target
in the two completions.

`Max.BackwardEuler.BoundaryReturnRegressions` checks a passive nilpotent return with
target `7/5` on a unit residual. Its induced gain is one, its two-step
return is zero, and its instantaneous visible coordinate fails the
intertwining check. A separate control has target gain one and an
unbounded full trace. The weighted selector has sharp norm `5/4`. The
mixed passive family with a closing observed margin has full target gain
at most one. For every fixed prefix it admits a compatible unit residual
outside the prefix with target greater than `1/8`.

```sh
lake build Max.BackwardEuler.LocalFeedbackBoundary Max.BackwardEuler.PassiveBoundaryPath Max.BackwardEuler.BoundaryWitnessBudget
lake build Max.BackwardEuler.BoundarySignedCompletions Max.BackwardEuler.BoundaryReturnRegressions
```

`Max.BackwardEuler.LeapfrogDefect` derives the effective-mass equation for the coupled
Faraday and Ampère defects and the loss identity for centered conductivity.
`Max.Whitney.WhitneyLeapfrogHeight` exhibits an unforced reference tetrahedron orbit
at step size `1/16` with bounded electric mass and an edge denominator of
`4^n` at step `n`. These statements concern exact finite models.

```sh
lake build Max.BackwardEuler.PassiveFeedbackInfinite Max.BackwardEuler.PassiveFeedbackRegressions \
    Max.Whitney.WhitneyLeapfrogHeight
```

### Exact scalar samples under a two-state cap

`Max.BackwardEuler.ScalarPassiveStateReplay` gives a unique interior sample state over
the ordered coefficient field of a finite passive update with positive
definite storage. The sample equations are enough to replay a supplied
read. Zero storage can leave every state compatible at delay `1/2`. For a
real two-state update, the equations imply transfer equations of degree at
most two. The cleared boundary inequality follows on the whole unit circle,
including at zeros of the denominator of a nonminimal update.

`Max.BackwardEuler.ScalarPassiveTwoStateStorage` derives a Gram from a quadratic
nonnegative on `[-1,1]`. The construction stays over the same ordered
field and its pullback gives the companion update's exact bilinear slack.
Two strict leading-minor tests give a positive storage metric. The
rational controls include endpoint and interior contact.

`Max.BackwardEuler.ScalarPassiveTwoStateControls` checks the complete real pencils
for two four-row records with a free direct term. The first has exactly
one passive transfer under the cap and reaches unit gain at `i`.
The second excludes every normalized degree-at-most-two passive
transfer pair and has an explicit rational passive three-state update.
`Max.BackwardEuler.ScalarPassiveStateReplay` applies the same exclusion directly to
arbitrary positive-storage two-state updates. Both records exclude
zero and one state by interpolation alone. The sample and Gram theorems
provide the specifications for a future bounded word replay.

From `proofs/`, run `lake build Max.BackwardEuler.ScalarPassiveStateReplay Max.BackwardEuler.ScalarPassiveTwoStateStorage`.

## Asynchronous passive port coupling

`Max.Heat.AsynchronousPassivePort` formalizes the rational delayed-mean ledger for
two independent ports. Admission requires each prehistory to tile
`[-delay, 0)`, each fragment to be published by time zero, and both initial
component energies to be nonnegative. An open starts an empty assembly.
Deliveries move committed fragments from the source queue to that
assembly. Freeze checks full translated coverage, reserves the
duration-weighted signed mean, and books the exact variance as interface
loss. The mean preserves the first moment. Each close checks the
component receipt against the reserved cell, frozen input, and committed
starting state. It debits the reservation and publishes the signed outgoing
wave. The prefix theorem includes queue, assembly, and reservation credit.
The terminal event requires both clocks at the horizon, no assembly, and
no reservations. It preserves transit still in the queues.

`Max.Heat.AsynchronousPassivePortRegressions` checks a nonnested transcript,
publication at a tied close and open, and missing initial history.
The duration-adjoint mortar counterexample uses exact midpoint steps of
two passive oscillators. Net slab port work is zero. The first completed
prefix raises committed component energy by `1/3`. With zero initial
interface credit this rules out a prefix balance with nonnegative storage
and loss. The checked reserve-at-open script needs `13/24` of initial
free credit. Native replay must match the trace steps to their declared
grids and validate each receipt against its component equations.
Incremental return and consistency estimates for strong wave convergence
remain separate proof obligations.

```sh
lake build Max.Heat.AsynchronousPassivePortRegressions
```

### LC startup and changing clock motifs

`Max.Heat.AsynchronousPortComparison` instantiates the existing receipt contract
for the unit LC pair. The signed constant histories are determined by the
initial capacitor and inductor states. The file checks exact integer scaling
of the midpoint state equation, the signed close error identity, and the
endpoint bound from a prefix sum. A family of abstract capped packets shows
how counting every publication can lose a power of $h$ in the squared norm.

`Max.Heat.AsynchronousPortMotif` derives the frozen period-three return and its
first-order coefficients by symbolic midpoint replay over exact causal
overlaps. It checks the five retained coordinates, the duration-weighted
norm, $\det(I-M_0)=187/128$, and the corrector equation. Two repeats
contract the squared norm by $255/256$.

`Max.Heat.AsynchronousPortSwitching` checks a finite-window contraction for a
larger family. The first capacitor cell in each macro period may be
subdivided differently. Its duration means reduce to a scalar mixing
parameter, and five frozen returns contract the maximum norm by at most
$7967/8192$. The proof derives the squared packet-sum bound from explicit
macro innovation and packet readout estimates. A switched rational
counterexample rules out using individual correctors and nonexpansion
alone, even with bounded sampled credit in the abstract model.

Uniform finite-step innovation and readout estimates for the physical
subdivision family, and native replay of the registered clock word,
remain proof obligations.

```sh
lake build Max.Heat.AsynchronousPortComparison Max.Heat.AsynchronousPortMotif Max.Heat.AsynchronousPortSwitching
```

## Variable-step leapfrog stability

`Max.BackwardEuler.VariableStepLeapfrog` uses one spatial discretization and stores the
electric and magnetic fields at the same time node. Each interval uses
two magnetic half kicks around the electric update. For masses `M` and `N`
and curl `C`, write `K(e,e) = N(Ce,Ce)` and `qₙ = (τₙ/2)²`. The physical
energy in this normalization is `Pₙ = M(eₙ,eₙ) + N(bₙ,bₙ)`, and the modified
energy is `Hₙ = Pₙ − qₙ K(eₙ,eₙ)`. Over a field with `2 ≠ 0`, symmetric masses
and an exact step give `Hₙ₊₁ − Hₙ` as the signed impulse pairing
`jₙ(eₙ₊₁ + eₙ)` plus `(qₙ − qₙ₊₁) K(eₙ₊₁,eₙ₊₁)`. The sum gives the cross-step
ledger. At the end of a nonempty finite run, reusing the last step size
for the final energy comparison makes the final switch term zero.

`Max.BackwardEuler.VariableStepStability` assumes positive semidefinite masses and a CFL
margin `0 < η ≤ 1`. With a mass-relative stiffness upper bound `K ≤ κ M`
for `κ ≥ 0`, the scalar cap `qₙ κ ≤ 1 − η` suffices for that margin. With
CFL through the endpoint, the finite bound on `η Pₙ` uses the product of
`1 + (κ/η) max(0, qₙ − qₙ₊₁)` through the horizon, multiplied by the
initial modified energy plus the sum of absolute impulse work. Over the
reals, uniform prefix bounds `V` on total downward variation of `q` and
`W` on absolute work give the uniform bound `exp((κ/η)V) (H₀ + W)`.
For nondecreasing `q`, the ledger gives the stronger signed-work bound
using just the endpoint CFL margin and no stiffness upper bound.

`Max.BackwardEuler.VariableStepLeapfrogRegressions` proves that alternating rational
steps `1` and `7/4` preserve the modified energy of the current interval
and share a CFL margin of `15/64`. The electric magnitude after `2n` steps
is at least `(101/64)ⁿ` from initial state `(1,0)`, so physical energy is
unbounded. The downward variation through `2n` ledger terms is `33n/64`.
A loaded step separately checks the signed impulse and switch debits. Run
`lake build Max.BackwardEuler.VariableStepLeapfrogRegressions` from `proofs/`.

### Recurrent phase metrics

`Max.BackwardEuler.RecurrentStepCertificate` indexes legal paths by their endpoints. A
uniform vertex energy comparison and a nonincreasing energy check on every
edge give a norm gain for every finite path. The exact defect sum propagates
each arrival defect along its typed suffix, including the empty suffix at
the final vertex. The norm budget sums defect norms. The stationary-mode
control shows that a fixed sum of squared defect norms permits unbounded
accumulation.

`Max.BackwardEuler.RecurrentStepCertificateRegressions` checks alternating labels
`1` and `1/2` at any fixed frequency in `[0, 1]` using the unit-interval
theorems. Both phases have norm gain `8/7` on every path and suffix.
`Max.BackwardEuler.LeapfrogModalStep` relates the shared modal operator to the
synchronized leapfrog equations and converts the coupled residuals to
an arrival defect.

`Max.Contact.SpatialSpectralLift` applies the spectral theorem for `C.adjoint ∘ C`
to the lossless leapfrog update. It assumes a fixed curl, finite-dimensional
real spaces, and positive-definite mass forms. If a band covers every
positive singular frequency and gives a uniform gain `L ≥ 1` for every
legal modal path, the same gain bounds every physical path and arrival
suffix in the original norm $\sqrt{M(e,e)+N(b,b)}$. The electric kernel of `C` and the
magnetic kernel of `C.adjoint` are stationary, and empty paths act as the
identity. A stiffness bound `K ≤ S² M` with `S ≥ 0` gives coverage by
`[0, S]`. The perturbation bound multiplies the sum of the initial error
norm and the coupled state defect norms by `L`.

`Max.Contact.SpatialSpectralLiftRegressions` checks the assembled two-cell Whitney
masses and curl, whose squared frequencies are `16/3`, `16`, and `48`.
The recurrent fixture uses steps `1/8` and `1/16` and inherits gain `8/7`,
with the same constant for the accumulated defect bound. Submitted fields
with zero raw Ampère residual and canceling kicks give a nonzero coupled
defect that takes the remaining `1/16` step under this bound. The `1/4`
step in the replay below puts the highest mode outside this modal band.

The `Max.Contact.SpatialSpectralLiftUncovered` control has curl `diag(1, 7/4)` with
identity masses. Both unit and half steps meet the whole-field CFL
condition with margin `15/64`. The omitted mode gives a two-step trace
of `-18455/8192` and physical norm at least `(12829/8192)^n` after `n`
cycles from a fixed unit state.

`Max.BackwardEuler.LeapfrogNeutralContact` proves that a word of nonnegative labels
with at least one positive label has a positive definite right-logarithmic
Hamiltonian. At a scalar return the centered derivative has positive
determinant, and the trace gap has a strictly positive quadratic leading
term. `Max.BackwardEuler.PeriodicStepMetricContact` gives an existential squared gain
for all powers on a compact band of elliptic or scalar returns. It also
proves that a supplied differentiable deflation with exact scalar-contact
coverage preserves transport and has positive determinant.
`Max.BackwardEuler.PeriodicStepMetricRegressions` applies both theorems to three unit
steps on `[1/2, 3/2]`, through the interior return `-I` at frequency
one. The same module gives a determinant-one counterexample. Each
parameter has bounded powers, yet at `1/(2m)` a unit magnetic input has
electric component at least `m/4` after `m²` steps.

```sh
lake build Max.BackwardEuler.RecurrentStepCertificateRegressions Max.Contact.SpatialSpectralLiftRegressions \
    Max.Contact.SpatialSpectralLiftUncovered Max.BackwardEuler.PeriodicStepMetricContact Max.BackwardEuler.PeriodicStepMetricRegressions
```

### Physical energy through remeshing

`Max.Remeshing.RemeshingPhaseCertificate` reuses the endpoint-indexed legal paths
with a different coefficient space at each vertex. Every edge checks
the phase energy of the combined step and transfer. Source and destination
comparisons with the physical mass form give squared path gain
`beta(source) / alpha(destination)`. The exact forced sum puts every
defect in its own arrival space, with an identity suffix and gain one
at the final arrival. It sums physical defect norms propagated along
the same recorded history. The stationary squared-budget control in
`Max.BackwardEuler.RecurrentStepCertificateRegressions` also applies to this general
contract.

`Max.Remeshing.RemeshingJumpEnergy` proves the common-step transfer law under
primal curl commutation. The magnetic deficit is `A_B` and the electric
deficit must pay the correction `(τ/2)^2 Cᵀ A_B C`. An onto step that
preserves its modified energy makes this jump criterion equivalent to
the combined-edge criterion in those forms. The module also derives
the signed destination defect `t + J u` and full-step intertwining under
both primal and authenticated mass-adjoint commutation.

`Max.Remeshing.RemeshingWhitneyControls` checks the supplied rational matrices of
a Whitney bisection with four coarse and seven fine coordinates. At
common step `1/5`, the unstable transfers commute with primal curl,
preserve a common observation, and contract the physical mass norm.
The reverse modified-energy slack is `-217/625` on an exact direction
reachable after a fine step. The repeated chronological return grows
from one fixed rational state and keeps both arrival observations at
six. The safe transfers on the same matrices and step give real phase
comparisons on all four edges, including zero coarsening slacks along
retained directions.

`Max.Remeshing.RemeshingWhitneyCertificate` instantiates the typed path theorem for
those edges. The safe norm upper bounds are `5/4` at a coarse endpoint
and `5/√7` at a fine endpoint. The unstable return refutes any phase
certificate on the registered physical forms. A fine-only error just
after refinement has squared gain `1921/625` on the following fine
dwell, exceeding the coarse bound even on a path started coarse. A
single stale face orientation breaks the exact primal identity. These
theorems begin at the supplied coefficient matrices. Geometry-to-matrix
binding and the captured Rust execution and admission checks are
separate obligations for an implementation.

```sh
lake build Max.Remeshing.RemeshingJumpEnergy Max.Remeshing.RemeshingWhitneyCertificate
```

### Magnetic helicity through coarsening

`Max.Whitney.MagneticHelicityCoarsening` checks preservation of scalar helicity
under a linear transfer on the rational span of registered modes. Comparing
helicity on each mode and each distinct pair sum characterizes preservation
throughout the span, including when the registered modes are dependent.

`Max.Whitney.MagneticHelicityCoarseningControls` uses the periodic shear
$A=(u(z),v(z),0)$ with signed curl $(-v',u',0)$. On a segment with affine
potential, the integral of $A\cdot\operatorname{curl}A$ per unit transverse
area is the oriented endpoint pairing. The periodic sum is invariant under
every zero-curl gauge on the registered loops. The first unit interval
splits into quarters, and coarsening preserves the signed integrated curl
by summing its four child values. The fine integral of
$\lvert\operatorname{curl}A\rvert^2$ exceeds the coarse integral by
$16s^2+24t^2$.

Either discarded detail alone preserves helicity for arbitrary coarse
endpoint values. Together the details contribute $-2st$ to fine minus
coarse helicity. The closed periodic control has coarse helicity $-1$
and fine helicity $-3$ at $s=t=1$. Equal-read controls prove that a single
fixed rational linear read cannot recover the mixed term, even with an
arbitrary decoder that also receives the retained samples.

After the first transfer passes on its declared source modes, its target
helicity form serves as the source form of the second check. With that
shared intermediate form, checking the actual image modes gives the exact
verdict for the composition on the declared source span. Reuse an accepted
check for the same second transfer and forms when its span contains every
image mode. The two-transfer control lifts a source mode into the joint
detail span, where the composition fails even though the second transfer
passes on its registered individual detail.

```sh
lake build Max.Whitney.MagneticHelicityCoarseningControls
```

### Finite hysteretic restart state

`Max.BackwardEuler.RelayMemory` models a finite grid of binary relays with increasing
up thresholds, decreasing down thresholds, and complete excursions from
and back to neutral input. Replay from all-off is exactly a staircase of
active row suffixes. Every staircase is reachable. With strictly positive
weights, the difference of two consecutive positive-peak readings
identifies the missing weight in their newly filled row.

The reachable state count is $\binom{m+n}{m}$ for an $m$ by $n$ grid.
Any deterministic exact restart encoding for all future excursions needs
at least that many distinct codes. The staircase attains the count.
`matchesHistory` checks equality with the replay of the supplied
excursion log on the fixed threshold grid. The caller binds the physical
thresholds and weights to that grid and supplies the log's provenance.

In `Max.BackwardEuler.RelayMemoryControls`, two $3$ by $3$ histories share their
extrema and their current magnetization 4. The next rise to 2 gives 6
and 7. The checker rejects the second reachable staircase when supplied
for the first history.

From `proofs/`, run `lake build Max.BackwardEuler.RelayMemoryControls`.

### Moving interfaces and ordered interval projections

`Max.Remeshing.RemeshingMovingInterface` checks a full nine-edge square Whitney
target. Moving the vertical jump interface from $x=1/2$ to $x=1/2+\delta$
also moves both adjacent diagonals. For $0<\delta<1/4$, a fixed source
field has best squared residual between $\delta(1-96\delta)$ and $\delta$.
A global constant field transfers at zero physical loss. On closed routes
of partitions of the unit interval, ordered overlap matrices bound the
squared signed return error on a fixed cell of width $\mu$ by squared-norm
loss divided by $(\mu/5)^3$. Intermediate cell widths and counts are
unrestricted. Arbitrary planar Whitney cycles and periodic nonuniform
scalar cycles need additional bounds.

```sh
lake build Max.Remeshing.RemeshingMovingInterface
```

### Neutral fields and kernels of remeshing paths

`Max.BackwardEuler.NeutralPhaseObstruction` gives the outgoing-kernel obstruction to
quadratic phase certificates. Its exact coordinate-copy example has
sharp squared gain two, even though no finite causal memory that keeps
both choices admits descending quadratic forms positive on the common
stationary state. The maximum of the two coordinate squares certifies
the same gain. A declared next action also admits quadratic forms and
covers every finite word.

`Max.Remeshing.RemeshingNeutralPhase` identifies a physical condition excluding
that obstruction. A legal nonzero identity-transfer dwell at each
vertex forces every common fixed section into the curl and mass-adjoint
curl kernels of its registered source step. The step preserves the
physical pairing against that section, and physically contractive
transfers can only decrease the section's energy. A legal return forces
equality and transports the pairing on the entire chronological path.
On a finite menu, a fixed section nonzero at every vertex lies outside
the span of kernels of all legal future products at a minimum-energy
vertex. When every reachable phase can return to the queried vertex,
the exclusion holds there and only needs the section to be nonzero
at that vertex. A retained magnetic flux row annihilating source curls
also excludes any field it detects from the outgoing kernel span.

`Max.Remeshing.RemeshingWhitneyPhysicalMenu` checks those hypotheses against
both exact bisection menus. Packing the electric and magnetic blocks
recovers the registered coefficient matrices and their actual
kick-drift-kick followed by transfer. `Max.Remeshing.RemeshingWhitneyNeutralControls`
checks the common unit stationary field, its mass pairing equal to the
observed row divided by six, and a distinct unit fine field deleted by
both coarsenings. The adverse reverse edge still increases phase energy
on a direction with zero pairing.

`Max.Remeshing.RemeshingPrimalNeutralControl` checks the role of the dwell with
an exact algebraic product. It has strict CFL margin `1/8`, primal curl
commutation, and squared transfer contraction factors `33/50` and
`531/560`. Without a legal identity dwell, two choices fix a common
field through the combined action, move it under the source step alone,
and kill two directions that sum to that field. Every word of length
at least two agrees with its first two actions and every word has
bounded squared physical gain. The same module checks a two-vertex menu with
identity dwells and a one-way erasure. Its section is nonzero at the
source and zero at the destination, and belongs to the future-product
kernel span at both vertices.

```sh
lake build Max.Remeshing.RemeshingWhitneyPhysicalMenu Max.Remeshing.RemeshingWhitneyNeutralControls \
    Max.Remeshing.RemeshingPrimalNeutralControl
```

### No-dwell obstruction on changing Whitney meshes

`Max.Remeshing.RemeshingWhitneyNoDwellGeometry` uses three disjoint translates of
the unit right triangle. Only the first component is bisected at the
midpoint of its hypotenuse. The child interiors are disjoint, the children
cover the original triangle, and the other components keep their original
cells. The native electric and magnetic dimensions change from `(9, 3)`
to `(11, 4)`. Each face uses its oriented Whitney edge forms and
unit-integral constant top form. The affine-chart integrals give the
assembled mass entries, and the coefficient curl uses the signed face
boundary.

`Max.Remeshing.RemeshingWhitneyNoDwellLocal` takes the electric mass as eighteen
times the Whitney mass and the magnetic mass as half the component weight
times the Whitney top-form mass. The weights `(1, 7/2, 2)` stay attached
to their components on both meshes. The synchronized unit interval uses
the mass adjoint of the assembled curl. Its strict CFL margin is `1/8`
over the full spaces, including the extra fine modes.

`Max.Remeshing.RemeshingWhitneyNoDwell` reads total oriented circulation and flux
on each component, applies one of two signed mixing rows, and lifts the
result to the destination mesh. The rows deliberately mix across
components. The lifts use the directed edge integrals of unit-circulation
affine rotation about each component centroid and the face integrals of
a normalized constant top form. The registered remaps commute with
primal curl and contract the two mass energies by squared factors at
most `33/50` and `531/560`, respectively.

Every registered edge applies that source interval and changes the
mesh. Both labels remain available in both directions. Every legal
path has squared gain at most `7375/896` in physical energy. A common
fixed section has physical energy `25/8`. The timed step moves it.
It decomposes into two parts of energy `1225/32` that are killed by
different outgoing edges. Each part maps to the full section under
the other label. The obstruction excludes descending quadratic forms
positive on the section for any finite causal memory that keeps both
labels legal. With uniform comparisons `a H ≤ P ≤ b H` to the physical
energy `H` for strictly positive constants `a` and `b`, it also covers
infinite causal memory. When
`b - k a²/(49 b) < a`, a legal prefix of length less than `k` reaches
the source vertex of an edge that violates descent on some native input.

`Max.Remeshing.RemeshingWhitneyNoDwellControls` checks the oriented edge traces,
Cartesian curl, rotation lifts and both signed child fluxes. The new
fine oscillator has opposite child curls. At its admitted material
weight one, the exact step turns it into opposite child fluxes, which
both coarsenings erase. The same bisection at material weight two
saturates the half-step bound and rules out every positive CFL margin.

```sh
lake build Max.Remeshing.RemeshingWhitneyNoDwell Max.Remeshing.RemeshingWhitneyNoDwellControls
```

### Recurrent physical observations

`Max.Remeshing.RemeshingRecurrentObservationsSaturation` proves that the dual Gram
form of a retained row family is nondecreasing across a contractive
transfer. A legal return path forces equality and transport of the
exact Riesz lifts. Injective evolution of a retained observation puts
the span of all future-product kernels inside its kernel.

`Max.Remeshing.RemeshingRecurrentObservations` requires a legal path from every
phase to every other phase and a complete magnetic observation at an
actual anchor. The witness binds the block transfer, primal curl
commutation, flux rows, mass adjoint, and Riesz lift to the same
`PhysicalMenu`. Under these hypotheses the synchronized step evolves
the observed flux and circulation by an invertible anchor-space shear
at the edge's registered step size. A fixed section invisible to
these observations is stationary and pure electric with zero curl.
Its physical mass pairing separates it from every future-kernel span.
This is an exclusion theorem independent of CFL. A full-space gain
needs a phase-energy comparison.

The exact controls include an alternating bisection with two labels
in each direction, no dwell, and an invisible stationary section of
physical energy 18. `Max.Remeshing.RemeshingRecurrentObservationsTriangle` binds
the modal coordinates to the assembled Whitney masses, signed curls,
and flux rows. `Max.Remeshing.RemeshingRecurrentObservationsNative` checks the
four exact transfer bindings and the chronological action. It
excludes the native section from the future kernel span at both
phases even though the native actions erase a nonzero gradient after
two edges. A complete-anchor passive one-way menu puts a nonzero fixed
section in its future-kernel span, testing the need for return
closure. `Max.Remeshing.RemeshingLocalRowObstruction` assembles a connected
two-triangle electric mass using oriented gathers and proves sharp
squared gain `36/35` for preserving only the unchanged exterior edge
`04` under coarsening. Even full access to the input cannot make that
copy physically contractive.

### Finite quadratic envelopes

`Max.Remeshing.RemeshingQuadraticEnvelope` converts a completed table of
nonnegative normalized convex rows with nonnegative slack into the
existing typed phase certificate. An admissible row may combine
multiple source pieces. Full-space comparisons cover states erased by
transfers, and the typed suffix theorem applies the gain in each
defect's actual arrival space.

`Max.Remeshing.RemeshingQuadraticEnvelopeStableFeed` checks eight rational closure
rows for a rotating neutral plane fed by a transverse scalar that halves
on every step. Four positive-definite pieces give squared Euclidean
gain at most `3/2`. No common invariant complement removes the feed.
One rotation closure row has an exact counterexample for each possible
single globally dominating source piece.

`Max.BackwardEuler.NeutralQuadraticEnvelopeDynamics` proves sharp squared gain
`17/16` for the exact rational rotation and reset menu and an exact
radical expression for the all-word physical supremum.
`Max.BackwardEuler.NeutralQuadraticEnvelope` excludes any continuous degree-two
homogeneous selection from finitely many real quadratic forms that is
positive at the axial unit and nonincreasing under both rotation and
reset. The obstruction transports to complete
finite causal refinements with exact linear intertwiners into the native
spaces and positivity on the lifted axis. Zero reset feed restores a
single positive-definite quadratic. The abstract obstruction and the sufficient convex rule
require separate registration proofs for a specific Rust remeshing menu.

```sh
lake build Max.Remeshing.RemeshingRecurrentObservationsNative Max.Remeshing.RemeshingLocalRowObstruction \
    Max.Remeshing.RemeshingQuadraticEnvelopeStableFeed Max.BackwardEuler.NeutralQuadraticEnvelope
```

### Gain witnesses near neutral rotation

`Max.BackwardEuler.AttenuatedRotationReset` shares the physical state, rotation and
reset row of the neutral model. Each word induces the same state map
as a rotation power or a rotation power followed by one reset.
The labels after the first reset fix its axial output. With
`|ρ| ≤ 1`, the sharp squared gain over all stopping words is `17/16`,
attained by the immediate reset. This includes the empty word and
arbitrarily late resets.

`Max.BackwardEuler.AttenuatedQuadraticTangent` extracts the convex hull of active
first-order rows at a minimum-axis memory phase from arbitrary finite
PSD quadratic lists under the physical comparison and all-input edge
descent. Every legal edge out of a minimum phase stays at the minimum.
The reset forces inclusion of the anchor. Rotation pulls the next
phase's active rows back into the current hull. At the sharp
comparison, the axis value is one and the hull is in the disk of
radius `1/4`. The orbit cap test then bounds the number of active
pieces at each minimum phase without a bound on the number of phases.
With `m` active pieces and `0 ≤ ρ ≤ 1`, the bound
`1 ≤ 2 m 5^m (1-ρ)` follows from Gaussian integer separation.
Exact projection recurrences give local active-piece lower bounds of
`61`, `393`, and `2690` at binary damping precisions 16, 24, and 32.

`Max.BackwardEuler.AttenuatedCertificateComplexity` connects the bound on total
piece occurrences to the least order of a real column-stochastic
matrix with the damped transpose rotation eigenvalue. The matrix
extracted from a causal certificate has one index per stored
occurrence. Conversely an eigenrow gives a finite invariant cloud
with the reset anchor and physical radius. Its one-phase quadratic
certificate needs one extra physical piece. This sandwich applies
at any comparison at least `17/16`, given a least-order matrix.

`Max.BackwardEuler.AttenuatedOrbitEnvelope` proves a sufficient stopping condition
for exact continuation. Including the next orbit row in the prefix hull
makes that hull invariant and the finite maximum the all-word energy
supremum. At `ρ = 1/2`, five reset rows and the physical quadratic
suffice. Each of these six pieces has a strict winning input.
`Max.Frontiers.ExactQuadraticMaximum` shows that any finite quadratic
representation of the same function must contain each strict winner.
The four-piece rational triangle is a sharp-gain majorant and
strictly exceeds the exact value at one rational input.

`Max.BackwardEuler.AttenuatedPolygonCertificate` gives a Boolean replay over
decoded integer fields. The external precision, raw widths, row
size, and index bounds are checked before normalized rational
geometry. The literal anchor, radius, and exact simplex and affine
equalities give comparison, descent, and the gain on every run.
The direct unreduced per-record expressions in
`Max.BackwardEuler.AttenuatedPolygonCertificateWidths` fit in
`16(ℓ+b+8)` magnitude bits at stored magnitude width `ℓ` and precision
`b`. This bound concerns the displayed arithmetic schedule.
The controls cover the triangle, the diamond, wrong precision and
anchor, bad indices and weights, and an undersized width budget.

`Max.Remeshing.RemeshingRadialCertificate` checks a different witness language.
The single radial expression compares to the original physical mass
with squared gain `1+a²` for contractive transverse actions and
axis resets with feed at most `a`. A full-space proof checks a
phase-wise mass split with common positive scale, every whole-edge
action identity, and residual descent. The typed phase certificate
then covers stopping words and defects in their arrival spaces. A
changing-dimensional control admits anisotropic contraction, fills a
new residual coordinate, and attains `17/16` on reset. Exact controls
exhibit vertical feed on rotation, transverse output on reset, and
unbounded residual growth despite a correct lifted sector.

The proof contracts distinguish semantic quadratic pieces, encoded
width, replay operations, and the continuation function. The broader
stochastic boundary and Diophantine estimates for the attenuated polygon concern
optimization of witness size. Exact sparse replay and the radial
rule establish gain from their own checked identities.

```sh
lake build Max.BackwardEuler.AttenuatedCertificateComplexity Max.BackwardEuler.AttenuatedQuadraticTangentArithmetic \
    Max.BackwardEuler.AttenuatedPolygonCertificateWidths Max.Remeshing.RemeshingRadialCertificateNative \
    Max.Remeshing.RemeshingRadialCertificateControls
```

#### Registered sparse polygon replay in Rust

`RotationResetPolygon::register` checks every entry of the original
rotation, reset, and energy matrices in `(x, y, t)` coordinates.
Equivalent rational matrix encodings give the same admission. The
witness must use the admitted binary damping precision. The profile
allows precision through 32 bits, at most 4096 vertices, up to four
32-bit limbs per vertex word, and up to ten limbs per weight word.
These limits bound decoded replay. Admission starts after decoding.

Each vertex uses a shared positive denominator for its two coordinates.
Each rotation row uses a shared positive denominator for its one to
three active entries. Their IDs index the original vertex order, with
one row per vertex. The checker visits every vertex and row, checking
the disk, literal anchor, nonnegative simplex weights, and both affine
equalities for the transposed damped rotation. It uses fixed scratch
space. Checked 896-bit unsigned intermediates hold each signed
coordinate sum as a difference of two magnitudes. The unmerged sides of
the affine identities have
at most five contributions, each less than `2^(320 + 4*128 + 35)`.

`Max.Generated.RotationPolygonSource` captures the two public calls. The proofs
in `Max.Geometry.RotationPolygonWords` establish exact arithmetic and overflow
refusal. `Max.RotationPolygonSound.accepted` ties the decoded polygon
and its resource profile to successful registration and replay.
`accepted_descent` gives descent for every finite word of the admitted
actions in the original model, including the empty word. The physical
squared gain is exactly `17/16`, attained by the immediate reset.

Exact Rust controls cover equivalent rescaling through the high limbs,
stale precision, incorrect original matrices, invalid decoded IDs and
weights, and independent failures of either affine coordinate. The
`replays_near_neutral_polygons_through_precision_32` test generates
dyadic vertices and exact sparse rows for the polygon sizes of 61, 393,
and 2690 at precisions 16, 24, and 32. It runs registration and replay
from a clean checkout. At precision 32 it exercises the second
transport-denominator limb and both maximum input widths together.

```sh
merci capture check rotation-polygon
cargo test --locked --lib replay::rotation_polygon::
cd proofs && lake build Max.Geometry.RotationPolygonSound Max.Geometry.RotationPolygonControls
```

#### Rational synthesis with radial slack

`Max.BackwardEuler.AttenuatedRationalSynthesis` starts with an anchored real invariant
cloud at radius `r > ρ_b` under the registered transpose rotation. A real
column-stochastic matrix with complex eigenvalue `r(3 − 4i)/5` supplies
such a cloud. The anchor and its second and fourth iterates give a
centered disk of radius `1/320`, since `r ≥ 1/2`. Rounding toward zero on
a grid of denominator `4N` preserves the physical disk and literal
anchor. It moves each vertex by at most `1/(2N)`. The condition
`(1 + ρ_b)/(2N) ≤ (1 − ρ_b/r)/320` makes the rounded hull invariant at
the registered radius `ρ_b`. A supporting index may change after rounding.

The result gives exact replay at the same stored vertex count, with one
to three rational weights per row and coordinate width bounded by
`Nat.size (4 * N)`. Affine independence of the chosen support keeps the
weights rational. Producing the larger-radius cloud and choosing the
mesh remain producer obligations. Exact controls cover a strict triangle
at precision one, a change of supporting index, equality at the
perturbation threshold, and zero inradius.

`Max.BackwardEuler.AttenuatedRationalContact` gives a necessary condition for the
signed Ito equation on the dyadic ray. For positive `b`, `q` and `d`, a
real parameter implies `d ∣ 2s`. A polynomial with rational coefficients
of degree at most two gives at most two real candidates for a specified
triple. Each candidate still needs the full equation. No real parameter
satisfies it for the precision-32 triple `(393, 2690, 6)`.
Applying these arithmetic tests to a stochastic boundary requires an
external identification of the relevant Farey pair and boundary branch.

`Max.Geometry.RotationPolygonHeight` proves a width floor on the captured Rust
acceptance path. In the actual anchor row, some used term has combined
vertex and row denominator 2-adic valuation at least `b + 2`. Independently,
some accepted row needs a shared weight denominator divisible by `2^b`.
The resulting condition `b < 32 * weight_words` rules out every
one-weight-limb witness at precision 32. Lean controls check signed
summation with cancellation and the limb boundary. The Rust integration
test above checks the wide precision-32 replay.

```sh
lake build Max.BackwardEuler.AttenuatedRationalSynthesisControls Max.BackwardEuler.AttenuatedRationalContactControls \
    Max.BackwardEuler.AttenuatedRationalMarginControls Max.Geometry.RotationPolygonHeightControls
```

#### Compiling sparse rows on a common grid

`RotationResetPolygon::compile_grid` takes signed integer coordinate
pairs over one positive `u64` denominator `D`. It checks the original
directory and builds an exact convex hull of its IDs. Equal coordinates
use the lowest original ID on the hull. Interior vertices and duplicates
stay in the encoded directory with their own source rows. For `m` entries,
sorting and binary fan lookup take `O(m log m)` fixed-width comparisons
and the compiler uses `O(m)` storage. The returned owned witness has
passed the registered `verify` call on the same buffers.

For `L = 5 * 2^b`, a triangular row has raw shared denominator
`E = L * det(p₁ - p₀, p₂ - p₀)`. Disk admission gives a coordinate edge
bound of `D/2`, so `2E ≤ L D²`. A proper edge uses the first nonzero
coordinate difference of its endpoints, with `2E ≤ L D`. A point has
`E = 1`. Numerators lie between zero and `E`. The compiler emits only
positive terms and preserves the unreduced representative for the selected
support. Each field fits `b + 2 * Nat.size D + 2` bits. Replay applies the
registered word limits to those raw fields. With the native grid and
precision limits this bound is at most 162 bits.

`Max.Geometry.RotationPolygonCompile` verifies the captured encoding, original
ID binding, successful row assembly and final check on the actual
returned witness. It applies to any proposed hull whose rows compile
and replay. `Max.Geometry.RotationPolygonCompileBounds` uses the original
physical disk and registered precision to bound every returned row.
The registered gain is exactly `17/16`.

Exact controls cover point, vertical and nonvertical edge, and interior
rows, duplicate coordinates and their original IDs, refusal after a
valid prefix, a 129-bit row denominator, and the 2690-vertex
precision-32 cloud.

```sh
merci capture check rotation-polygon
cargo test --locked --lib replay::rotation_polygon::
cd proofs && lake build Max.Geometry.RotationPolygonCompileBounds Max.Geometry.RotationPolygonControls
```

### Rotation and reset on changing Whitney meshes

`Max.Remeshing.RemeshingWhitneyRotationResetGeometry` assembles six disjoint
translated Whitney triangles. Each of three channels has material
weights `1` and `7/2`. Only the first weight-one triangle is bisected.
The native electric and magnetic dimensions change from `(18, 6)`
to `(20, 7)`, and the signed curl ranks are 6 and 7. Oriented integration
binds the coefficient masses and the circulation and flux read and
lift. The full synchronized unit step has strict CFL margin `1/8`.

Every registered edge steps the source and changes the mesh. Rotation
and reset are both legal from either phase. The remaps read total
circulation and flux on each triangle, mix their amplitudes across
components, and lift on the destination. On both native spaces the
maps commute with primal curl and have squared contraction factors
`17/25` and `1377/1400` in the electric and magnetic masses. The
registered reset attains each factor. For each remap, the two
mass-adjoint compositions give light-triangle circulation values
`-2/5` and `-7/5` on the same flux probe. The fine-only curl probe
undergoes the synchronized step before either coarsening erases it.
Two and four rotation steps return distinct states on the same coarse
mesh.

The chronological action factors through the native read, the exact
channel rotation or reset, the common four-coordinate action, and
the native lift. The retained three-dimensional subspace carries the
abstract obstruction with squared mass scale `25/8`. A finite maximum
of quadratic forms with a positive lower comparison to the physical
mass cannot descend on a finite causal refinement whose edges execute
the registered actions and keep both labels available at every
reachable phase. The remaps in this control mix different geometric
components.

`Max.Remeshing.RemeshingWhitneyRotationResetSharp` proves the optimal squared
physical gain from either starting mesh over all legal stopping paths,
including the empty path. The common four-coordinate action has
one-step gain `13507/11200 + sqrt(1550833)/2240` and its powers from
length two onward have gain at most `319/224`. The sharp native gain
is seventeen sixteenths times the one-step gain, strictly below two.
One registered reset attains it on the lift of a separable maximizing
input.

```sh
lake build Max.Remeshing.RemeshingWhitneyRotationResetObstruction \
    Max.Remeshing.RemeshingWhitneyRotationResetSharp Max.Remeshing.RemeshingWhitneyRotationResetControls
```

### Exact write halos for Whitney coarsening

`Max.Remeshing.RemeshingWriteHalo` starts with positive original masses and the
isometric nested injection `I`. For rows whose fine and coarse versions
agree on the injection, `L_f I = L_c`, any unit-gain remap that preserves
the row requires `L_c P = L_f` for the mass adjoint `P`. The necessity
holds for arbitrary remaps of the whole fine input. The same `P` realizes
every row that satisfies `L_c P = L_f` simultaneously. With complete old-edge and
detail coordinates `(A,D,F)`, the checked residual `M_c Q = Iᵀ M_f D`
gives the electric map `A + Q F`. Given the oriented Stokes identity
`C_c A = O_f C_f` and coarse flux reproduction `O_f I_B = Id`, global
preflight checks the magnetic sum against its
mass adjoint and checks every row of `C_c Q`. A proposed
write halo additionally checks every exterior row of `Q`, including
edges incident to any exterior cell. The full electric mass defect is
`Fᵀ S F` in the positive definite detail Schur form. Its small dual solve
gives an exact copied-row gap, and one nonzero orthogonal detail can
already rule a copy out.

`Max.Remeshing.RemeshingWhitneyWriteHaloStrip` uses one boundary midpoint split
and an explicit capped strip with a fixed finite electric tensor
catalogue. Its oriented native masses use affine Whitney moments on
the actual Cartesian triangles. The closed carrier is the same at both
levels, and the cell interiors are pairwise disjoint. Injectivity of
the vertices and unoriented edge keys identifies dual adjacency with
shared Cartesian endpoint pairs. The coarse residual pairs against
every global edge through cancellations at the cap and column seams.
The projected correction is a discrete gradient, and the two detail
coordinates account for the full fine electric space together with
the injection. The split magnetic defect is the square of the child
flux difference. The electric defect is
`(17/18)(η₁ + (13/17)η₂)² + (53/34)η₂²`. The mass adjoints attain
unit gain and preserve every coarse-cell flux and circulation.

For `N ≥ 1`, the far unchanged edge touches cells at exact dual
distances `2N+2` and `2N+3`, and its dual-Gram gap is
`13/(1696 · 4^N)`. The least write radius is therefore exactly
`2N+3`. A single orthogonal refusal witness has energy `9/2` and
nonzero far coefficient. Five source coordinates determine the
correction scalar, and each changed common row also reads its own fine
coefficient. Exact shape bounds and strict ellipticity estimates are
uniform. The polygon and material arrangement vary with `N`.

`Max.Whitney.WhitneyWriteHaloControls` checks a proper connected tensor patch.
Radius two passes and preserves an exterior at distance three. Smaller
radii require copying an edge with dual-Gram gap `2/15`. The attachment
seam has zero correction trace and moment. The negative two-triangle
control has a nonzero circulation Gram gap and excludes global norm-one
coarsening even before imposing copies.
The source controls compare both electric transfer matrices after a
fine-only vertex relabelling. Reversing one child gives the expected
signed magnetic entries and preserves both curl diagrams.

`Max.Remeshing.RemeshingRelaxedCopy` gives a separate gain contract. In physical
orthogonal coordinates, let `r` lift the coarse row on the allowed
correction space and let `w` lift its fine detail discrepancy. For
positive coarse lift energy, the sharp squared gain for one copy is
`1 + S(w,w)/M_c(r,r)`, attained by a reproducing rank-one correction.
The rational controls give `3/2` with no constraint on the correction,
`2` with curl held fixed, and infeasibility when the allowed corrections
cannot change the row. In a two-copy control, the individual thresholds
allow gain two, while their sum requires gain at least three. A
whole-halo gain claim needs a joint test.

For bounded detail dimension `d`, explicit replay stores `n d`
projected coordinates and checks a sparse mass residual, every curl
row, and the exterior zeros. The cell graph traversal is linear in the
graph size. Generation and rational bit growth have separate costs.
In the strip, the bit length of explicit rational denominators grows
linearly in the column index. A local formula for the evolving field
reads can still require global geometry and work to establish the witness.

These are Lean admission and physical assembly theorems. A captured
Rust path still needs to register a planar pair, bind exact row and
incident-cell IDs, replay the residuals, and establish that the apply
kernel performs the admitted writes. Timed histories also need the
separate phase-energy and chronology conditions. Scalar-only and
one-fixed-domain uniform-radius claims remain open.

```sh
lake build Max.Remeshing.RemeshingWhitneyWriteHaloStrip Max.Whitney.WhitneyWriteHaloControlsPatchGeometry \
    Max.Whitney.WhitneyWriteHaloControlsGap Max.Whitney.WhitneyWriteHaloControlsNegative Max.Remeshing.RemeshingRelaxedCopy
```

### Sharp gain under a bounded Whitney write halo

`Max.Remeshing.RemeshingJointCopy` minimizes the whole correction Gram form on a
prescribed row fiber, including dependent and empty rows. A checked
stationary lift attains the minimum. Equivalently, every row multiplier
must have detail Riesz energy at most the excess budget times its
restricted coarse Riesz energy. A strict violation gives an exact
refusal. The rational controls include two individually passing rows
whose joint squared gain is three, duplicate sum rows with gain `3/2`,
and incompatible values on duplicate rows.

`Max.Remeshing.RemeshingWriteHaloJoint` applies after checking `C_c Q = 0` for the
projected details in the original masses. The physical certificate
also requires oriented Stokes, `C_c A_E = O_f C_f`, and the prescribed
signed flux sum `O_f` must be the magnetic mass adjoint of the nested
injection. The two-triangle negative control fails the curl
preflight even with an empty exterior.

After preflight, the test uses the original orthogonal detail mass
`S` and the allowed correction space `ker C_c`. The correction relative
to the mass adjoint has discrepancy `-J_r Q` on all prescribed rows.
The best bound at a fixed mask is the same for arbitrary maps and
reproducing linear maps. The upper certificate checks the actual
writable correction `T` with `C_c T = 0`, `J_r T = 0`, and
`ε S - (T - Q)ᵀ M_c (T - Q)` positive semidefinite. Applying
`A_E + T F` and the prescribed signed flux sum then gives squared
physical gain at most `1 + ε`, coarse reproduction and primal curl
commutation.

The assembled strip has a rank-one exterior discrepancy. One least-mass
closed edge field with exterior trace `-p` attains the sharp excess at
each radius. The signed original cells outside radius `2k+1` give a
lower bound `13/(212 · 4^k)` for `k ≤ N`. The abrupt potential cutoff
gives an upper bound `143/(424 · 4^k)` for every strip. Optimizing over
equal top and bottom traces with zero midline and the matched right cap
improves that upper bound to `429/(53 · (32 · 4^k + 59))`. At radius
`2k+2` the remaining exterior cells give lower bound `13/(424 · 4^k)`
for `k ≤ N`. A logarithmic radius suffices uniformly for
positive budgets. Conversely, any common radius `r` requires excess
at least `13/(212 · 4^(r/2))` with integer division. The sharp excess is
`13/53` at radius zero and `33/371` at radius one. At radius one the
controls exercise budgets one step below, at and one step above that
threshold. The excess is zero exactly from radius `2N+3`.

`Max.Remeshing.RemeshingHaloExtensionObstruction` gives a rational path with uniform
coarse and fine mass bounds and a localized load. The discarded mass
tail has energy `4^(-(r+1))` for `r < n`. A single forced exterior row
fixes the entire weighted recurrence mode and costs unit excess, even
for nonlinear maps. At a full halo the sharp gain returns to one. The
weighted recurrence isolates the need for a stable extension estimate.
Uniform estimates for general signed Whitney incidence and for a fixed
polygon with a fixed material field remain open here.

`Max.Remeshing.RemeshingMassProjectionTail` uses a symmetric edge mass with
spectral bounds `a` and `b`, off-diagonal couplings only between edges of
a common face, and a load supported on the seed edges. For any set of
copied edges with an incident face outside radius `r` for each edge, the
sum of squared projected coefficients on that set is at most
`(1-a/b)^r` times the full squared coefficient energy. The face-dual
proof accounts for the extra incident face at a seam. The local
polynomial is an energy comparison, while
`Max.Remeshing.RemeshingHaloConnector` builds the exact closed lift by centering a
potential separately on each copied component's interface over a
characteristic-zero field. A connector can use a wider exterior if its
energy is charged to that tail with bounded overlap.

`Max.Remeshing.RemeshingWriteHaloConnector` binds the original copy mask to
unchanged edges with an incident face outside radius `r`. With an
exact projected potential and a buffered connector outside radius
`s`, it proves a gain budget for the actual writable map. The excess
bound is `(b/a) H₀ ((1-a/b)^r + 2 Δ P₂ μ (1-a/b)^s)`, where `H₀`
bounds the projected detail energy in its Schur mass, `Δ` counts
eligible edge ends at a vertex, `P₂` bounds interface variance by
connector energy, and `μ` bounds connector overlap.

`Max.Remeshing.RemeshingHaloLongReturn` gives a signed triangle-incidence control.
The rails and far rung of an `n`-square triangulated strip have copied
coefficient energy `1/(2n+1)`, while the near rung of every closed lift
has coefficient one. The unique lift's full coefficient energy is computed exactly.
The control uses a prescribed selector and a gradient trace. Uniform
stability for generated traces of native admitted pairs with their
radius-derived selectors remains open.

`Max.Remeshing.RemeshingWriteHaloResidual` verifies a particular writable map
using the mass pairing of its candidate detail columns `D - I_E T`.
A residual solve in the original mass gives an exact gain test for
that map. A checked lower mass gives a sufficient upper certificate,
including a division-free scalar comparison. Global unit-gain admission
and fixed-radius refusal have their own checks.

The native `PlanarWhitneyRemap` registers one boundary midpoint split
and assembles both original electric masses from the mesh and material.
Its replay checks `M_c Q = I_Eᵀ M_f D`, the original curl of `Q` and `T`,
the radius-derived copy mask, and the two-detail gain slack. Its
writer applies `A_E + T F` with the signed flux sum.

`Max.Remeshing.RemeshingWhitneyBoundarySplit` proves completeness of the two
signed detail coordinates, the split circulation identity and the
equal-area magnetic adjoint identity. The `whitney-remesh` extraction
profile captures the row admission, row application and two-by-two
PSD check from the native kernels. `Max.Geometry.PlanarWhitneyRemesh` proves
their exact rational behavior and derives the original-mass physical
gain given the assembled slack entries and original coordinate
identities. The geometry checks and full assembly and replay loops
still need a Rust-to-Lean refinement.

```sh
lake build Max.Remeshing.RemeshingWriteHaloJoint Max.Remeshing.RemeshingJointCopyControls \
    Max.Remeshing.RemeshingWhitneySharpHaloStripControls Max.Remeshing.RemeshingHaloExtensionObstruction \
    Max.Remeshing.RemeshingWriteHaloConnector Max.Remeshing.RemeshingHaloLongReturn Max.Remeshing.RemeshingWriteHaloResidual
lake build Max.Remeshing.RemeshingWhitneyBoundarySplit Max.Geometry.PlanarWhitneyRemesh
```

From the repository root, replay the capture with the pinned tools via
`merci capture check frozen-work ellipsoid-curl whitney-remesh`.

### Harmonic periods in a Whitney write halo

`Max.Remeshing.RemeshingWriteHaloPeriod` works in the closed coarse space with the
original mass. It splits a lift into a zero-period field and a normalized
harmonic field. A copied-row multiplier that annihilates zero-period traces
and detects the harmonic trace forces the period. Otherwise two minimum
zero-period lifts give the energy-minimizing harmonic coefficient. A signed
period guarantee on the writer uses the fine and coarse cycle rows. The
signed subedge identity binds their discrepancy on the details. That
discrepancy joins the copied rows in the sharp gain test, including when the
joint rows are dependent. The rational controls exercise a forced period
and a free period that strictly lowers the energy.

`Max.Remeshing.RemeshingWhitneyAnnulusPeriod` checks the square-and-diamond annulus in
the original Whitney masses. Its unit-gain mass adjoint preserves every
coarse face circulation. The fine midpoint hat gradient has zero old-edge
traces and coarse inner period `-3/8` after projection. The native control in
`src/replay/whitney_remesh_period.rs` checks registration, the zero-excess writer,
and the positive budgets at radii zero and one. At radius one Lean certifies a
copy-only lift at excess `99924/230603` and excludes every admissible rational
linear writer that preserves the signed period at that budget. The native
regression checks the signed period on both detail inputs for a candidate at
excess `2068/4187`.

```sh
lake build Max.Remeshing.RemeshingWriteHaloPeriodControls Max.Remeshing.RemeshingWhitneyAnnulusPeriod
```

#### Annulus vacuum time edge

`Max.Remeshing.RemeshingWhitneyAnnulusTimeEdge` uses the same signed incidence and
original electric and magnetic masses for one fine vacuum midpoint step
followed by coarsening. It checks the unit-circulation mass-orthogonal
harmonic fields, curl commutation, Gauss pairing against injected nodal
tests, and signed flux aggregation. The two return maps preserve different
rows. One preserves the literal inner loop and the other preserves
harmonic amplitude.

With an injected harmonic electric field and a fine magnetic wave on the
children, the midpoint produces nonzero fine curl, conserves energy and
keeps harmonic amplitude at `1`. The literal loop changes from `1` to
`44/53`. Its fine curls cancel upon aggregation, and the two readings
coincide on closed coarse fields. This rules out preserving both fine arrival
readings on a single coarse electric field with the required curl.
A duration-two replay also checks nonzero coarse curls and opposite signed
fluxes on the split parent and an unchanged face.

In the assembled masses, the composed squared gain for rational fields is
bounded by `1 + 3155771916/1134075733709` for the loop return and
`1 + 286888356/106988276765` for the harmonic return. The Rust integration
tests exercise registration and checked word replay. The `whitney-remesh`
extraction profile covers the scalar write kernels.

The `whitney-annulus` extraction profile captures both time-edge
admission methods and both typed `apply` methods. Its checked adapter
binds the pinned standard-library scalar operations and passes the
reservation outcome at the requested element type and capacity. The
fixture comprises the registered square-and-diamond tables. Its oriented
local mass, curl, magnetic weights, injection, and signed loop agree with
the assembled proof. Native tests independently exercise registration.

`Max.Remeshing.RemeshingWhitneyAnnulusUniqueness` proves the unique projected and
returned columns on this geometry, under the original-mass projection,
curl, coarse Gauss, and designated observation equations. A submitted
positive semidefinite slack bounds the corresponding sharp excess. The
theorem combines that bound with the midpoint energy and the signed curl,
flux, and inherited Gauss laws. The loop theorem preserves the arrival
cycle on return. The harmonic theorem also preserves the amplitude during
the midpoint step.

`Max.Whitney.WhitneyAnnulusReplay` composes the extracted admission, both midpoint
equations, and each typed return on the two exact trajectories. It binds
every decoded edge and face coordinate and all three readouts to the
assembled proof. It checks the distinct loop and amplitude readouts, the
signed duration-two return, and zero-duration refusal. Its source model
starts with the registered fixture and fixes the reservation outcome to
success for each reached request.

```sh
max-proof-extract check whitney-annulus --repo-root ..
lake build Max.Whitney.WhitneyAnnulusReplay
```

#### Collar relations and retained observations

`Max.Remeshing.RemeshingWhitneyCollarRelation` composes complete mean and conormal
relations by matching the entire intermediate state. An invertible
transition on a common state space requires both projections to be
injective and to have the same image. The abstract positive-stiffness
Jordan example has an affine inner source and a passive exterior cap.
Its squared first trace coordinate divided by `2⁻⁴ᴺ` is `N²/4`. A physical
quartic counterexample still requires an embedded collar and both
original-mass admission equations at every length.

`Max.Remeshing.RemeshingWhitneyCollarCutoff` assembles symmetric cell stiffness over
the global midpoint incidence. It derives the two Green identities using
all internal stiffness rows. For dilation `s > 1`, it proves
`s⁴ S_out ≤ S_in` when every cell passes its PSD test on the zero-mean
plane with a common cutoff that is zero at entry and one at exit. The
two-cell control has different section widths, a nonconstant shared
cutoff, and positive exit supply. `Max.Remeshing.RemeshingWhitneyCollarTransfer`
takes a successful captured Rust `slack_psd` result for each cell and
proofs that its three words decode to that cell's restricted form.
A supplied rational stiffness matrix and cutoff replay exactly.
Section-indexed paths compose the trace and conormal pairs. Physical
assembly must identify the same midpoint ordering on both sides.
For a pair in the composed relation, `gain_le_quartic` uses nonnegative
terminal supply `S_N`, initial supply at most `R`,
a terminal observation `period² ≤ C S_N`, an excess bound
`excess ≤ G period²`, and the size comparison
`1 / dilation ≤ B ρ`, with `C, G ≥ 0`. The signed readout lemma uses
positive areas and symmetric PSD cell forms. It gives the terminal
observation when its grouped row equals the physical period and its
cell energy equals the matched cap's terminal supply. A uniform rate
requires a uniform bound on `G C R B⁴`.

`Max.Remeshing.RemeshingWhitneyCollarObstructions` verifies the six-row left-null
identity for the supplied affine source equations. It also gives an exact
abstract switching chain with a fixed source and passive cap. Each
block's contracting real roots are strictly below `1/4`. The chain's
signed quartic ratio is unbounded. The mean-only test control exhibits
nonzero internal cutoff work. A physical application needs to bind incidence and
stiffness to the registered geometry and replay both original-mass
admission columns. The switching chain has no established embedded
realization.

~~~sh
lake build Max.Remeshing.RemeshingWhitneyCollarCutoff Max.Remeshing.RemeshingWhitneyCollarTransfer Max.Remeshing.RemeshingWhitneyCollarObstructions
~~~

`Max.Remeshing.RemeshingObservationMemory` proves that an original-history
transfer factors between the reachable source and target states exactly
when the source kernel lies in the target kernel. On a finite-dimensional
reference space, the rank of the declared future stack on the source kernel
is the minimum dimension among sufficient linear memory encoders over the
reference field. With a positive semidefinite original form, stationary
lifts attain the minimum quotient energy. Stationary sections for the
current encoder and the future rows restricted to its kernel give an
additive charge after residualization, with a checked readout of the
original rows. The rational
controls expose hidden future directions despite equal observation rows,
omitted cross energy, and the difference between telescoped projection
loss and original-history error.

```sh
lake build Max.Remeshing.RemeshingWhitneyCollarRelation Max.Remeshing.RemeshingObservationMemory
```

### Signed receipts for selectable continuations

`Max.BackwardEuler.SignedHistoryReceipt` uses linear event maps on one space of reachable
differences of the old state and new input. All retained linear coordinates
are available to the update. The next linear record has an exact updater
precisely when it vanishes on their zero fiber. Known affine offsets have
a separate replay equation. Checking the linear factorization on a
registered basis suffices. The controls distinguish an input that supplies
the old value from an independent input, and a maintained receipt from a
later read that ignores one of its coordinates.

`Max.Whitney.WhitneyReadoutBypass` assembles the rational planar incidence and
consistent Whitney masses and checks the projection adjoint. Opposite
admitted fine states share the public coarse state, energy, and initial
read. A fine midpoint step of length $1/10$ gives opposite fluxes on the
unchanged bottom face. The exact positive magnitude lower-bounds the
worst error of every rational-valued decoder of that public receipt.

`Max.BackwardEuler.SignedReadoutTransport` bounds signed capture error by a sum of
backward transport defects. With a common nested row space that each
skew half-step generator advances by one layer, a bounded sum of
half-step norms gives a finite-depth approximation for noncommuting
Cayley returns. Uniform memory also needs a dimension bound on the
selected layer. Exact layer-preserving contractive remeshes may be
interleaved with the returns. Approximate remeshes spend their summed
dual deviation. The switched LC control keeps one exposed voltage and
bounded generator norms while a selected coupling exposes any of
arbitrarily many hidden modes. Its fixed-time preparation uses parallel
input channels as the mode count grows. A fixed Whitney collar needs a
separate locality argument.

```sh
lake build Max.BackwardEuler.SignedHistoryReceipt Max.Whitney.WhitneyReadoutBypass Max.BackwardEuler.SignedReadoutTransport
```

### Signed readings on a closed projection cycle

`Max.Remeshing.RemeshingProjectionCycle` gives the physical loss ledger for a word
of orthogonal projections in one metric. Exact retraces, repetitions of
one retrace, and closed words on two effective targets have squared
endpoint displacement at most twice the loss. The word can omit an
inclusion proved to leave the field fixed. A control reorders the same
projectors and changes the resulting field.

`Max.Remeshing.RemeshingProjectionCatalog` extends the bound to every finite word
in a fixed catalog with certified subset intersections and positive gaps.
It computes recurrence coefficients from those gaps. A separate rational
table satisfies the recurrence inequalities for the rectangle catalog
with upper bound $115/2$. Geometric gap checking remains an input.

`Max.Remeshing.RemeshingProjectionRestriction` transfers a local squared gap to the
full physical projections using a contractive restriction, a stable
starting extension, and exact common membership. Each non-start target
requires a patch certificate identifying the same full common space, with
local squared gap $1/16$ and squared extension amplification at most $30$.
This lets the first departure give a signed-read multiplier of $44$ for
any closed order of the certified targets. `Max.Whitney.WhitneyTemplateAngleChecks`
starts from literal rational Gram matrices and checks the solves and both
$1/16$ margins for departure from diagonal $A$ to $B$ or the fixed fan.
It also checks the starting mass bound $M_A \succeq I/6$ and a strict
failure at $1/10$ for the fan. From the repository root, run
`python3 -E -S -B proofs/test-whitney-template-angles.py`. The checker
builds and exports the matrices from the Lean statements, reconstructs
them from the three local meshes, and compares the exact entries.
Applying the closed-word theorem requires binding those local projectors
to a common physical exterior and verifying its extension bound.

`Max.Remeshing.RemeshingProjectionPowers` pairs the signed defect with the actual
forward and adjoint energy drops. A bound for one block lifts to all its
powers at twice the coefficient. Any ordered orthogonal projection block
of length $m$ supplies a paired bound with coefficient $m$. Reusing that
block therefore gives a signed-read multiplier of $2m$ against the norm
of the common-compensated instrument and the square root of twice the
replayed loss, uniformly in repetition count and active gap. The rational
planar firm multipliers $z_n=(1-i/n)^{-1}$ have imaginary read tending to
$\sin(1)$ and loss tending to zero along $z_n^n$ on unit input. A linear
phase bound controlled by radial damping composes for scalar modes.

`Max.Remeshing.RemeshingProjectionReversal` gives a closed word of $2N$ rationally
generated line projections in one Euclidean plane. Loss is at most $4/N$
and the same first-coordinate read changes by an amount tending to $-2$.
This is an abstract counterexample to one uniform coefficient across
changing catalogs.

`Max.Whitney.WhitneyCycleRectangle` assembles the two diagonals of the same
rectangle and their common refinement. The mass projection preserves
both fixed Cartesian means. Its return changes the physical pairing
against $(x,0)$ by $-475/5808$. The two original-mass normal equations,
shared readout, and two energy drops are replayed exactly.

`Max.Remeshing.RemeshingSignedReturn` proves that the squared signed row defect is
bounded by a given multiple of twice the loss on every admitted direction
exactly when the slack is positive semidefinite for the symmetric loss
form. An exact range solve yields
the sharp nonnegative coefficient, even when the loss matrix is
singular. The solve equation can be checked by one replay of the
witness state and one backward mass-weighted row. Finite projection
words have a witness on finite-dimensional admitted directions.
`Max.Whitney.WhitneyCycleSignedCertificate` checks the rectangle's sharp
loss-normalized squared coefficient $2375/48807$ on its complete rational
mean-zero fiber. General mesh admission and bounded word replay remain
separate obligations for a native verifier.

`Max.Remeshing.RemeshingSignedCarry` retains one historical read through signed
increments and an accumulated dual budget. The running augmented energy
contracts. An exact two-axis control shows that using the final budget
in the metric at every step can increase the augmented energy.

```sh
lake build Max.Remeshing.RemeshingProjectionCatalog Max.Whitney.WhitneyCycleSignedCertificate \
    Max.Remeshing.RemeshingSignedCarry Max.Remeshing.RemeshingProjectionReversal
lake build Max.Remeshing.RemeshingProjectionRestriction Max.Whitney.WhitneyTemplateAngleChecks \
    Max.Remeshing.RemeshingProjectionPowers
```

#### Passive two-mode probe order

`Max.Whitney.ReciprocalProbeOrder` proves energy conservation for a pair of
reciprocal lossless reflectors followed by a reciprocal coupler.
The ordered composition can have unequal cross-channel responses.
Reversing the reflectors preserves the signed collocated return, outgoing energy,
and stored energy for every reset run along one fixed axis.
Switching axes during a single run can separate the orders. One
matched-load control gives `32/125` and `928/625` at the silent tick.

For a fixed schedule, pulse-pair tests use the oriented areas of the
actual suffix gains and the prescribed axes. They characterize equal
terminal heat for all amplitudes, including an uncoupled final load.
The controls cover a nonadjacent separating pair and exact cancellation
with opposite signed returns.

Two genuine orthogonal projections also agree on the collocated
signed read when their order reverses. If they fail to commute,
there are opposite energy witnesses in their respective fixed
source spaces. A physical probe needs access to those states.
`Max.Whitney.ReciprocalProbeOrderRegressions` gives a rational three-plane
cycle whose stage energies agree in either order. One common kick
exposes the sign in the next half-residual loss, `5/32` versus `13/32`.

```sh
lake build Max.Whitney.ReciprocalProbeOrder Max.Whitney.ReciprocalProbeOrderRegressions
```

#### Changing Whitney jump kernels

`Max.Remeshing.RemeshingProjectionWindow` composes each lower quadratic charge
with the preceding full projections. It bounds the resulting window form
by twice the physical loss. A positive mass-relative gap on the
complement of a common fixed space then bounds any fixed signed read.
`Max.Remeshing.RemeshingProjectionReadBudget` bounds that read using the sum of its
squared best-approximation errors on the actual targets. It also accepts
upper bounds obtained from admissible target approximants.

`Max.Whitney.WhitneyJumpKernelTransport` gives a displacement bound independent
of the number of switches under the radial excursion estimate and a
reachable angle bound. The signed version uses the loss of the full
projection word. A restriction to visible directions requires that the
read factor through a common projector that commutes with every target.
The finite handoff theorems distinguish feasibility on the surviving
fiber from a signed relation on the whole committed fiber.

`Max.Whitney.WhitneyJumpKernelTransportRegressions` checks the center-fan mass
projectors and the two Galerkin solves of a closed excursion using
supplied rational tables. The incident mode is orthogonal to both
diagonal jump kernels and starts with zero reading against $(x,0)$.
The replay returns a reading of $115/35712$. An independent exact
overlay replay checks the geometric assembly of those tables. Lean
assumes them for the excursion and checks the static coarse-pair
integrals directly. Geometric coercivity and coefficient-motion
constants remain premises for the family theorem.

`Max.Whitney.WhitneyPivotSweep` checks a four-triangle diamond fan with fixed
boundary. The center moves from `(0, 1/2)` to `(d, 1/2)` with
`0 < d ≤ 1/8`. The swept wedge and old anchor lie in one target
triangle. Their normal-jump variance gives a lower bound on the
squared physical error for every choice of conforming target field.
The center hat gradient gives a best squared error of at least
`16 d / 5`. A second conforming field has normal jump `y - 1/4` on
`[0, 1/2]`, with zero mean and zero midpoint value and positive squared error.
Applying the pivot lower bound at a transfer uses that transfer's
actual incoming normal jump.

```sh
lake build Max.Remeshing.RemeshingProjectionReadBudget Max.Remeshing.RemeshingProjectionWindow \
    Max.Whitney.WhitneyJumpKernelTransport Max.Whitney.WhitneyJumpKernelTransportRegressions \
    Max.Whitney.WhitneyPivotSweep
```

#### Fixed-read bounds across changing targets

`Max.Remeshing.RemeshingClosedInstrument` replaces the instrument with its
starting-space representative when both actual word endpoints lie in
that space. Subtracting a field fixed by every target gives a second
bound independent of word length on bounded inputs. For a fixed
input, the sum of squared target distances controls the actual doubled
loss and squared endpoint displacement. The centered active-cell
and displaced-hat constants take containment, orthogonality, and
local approximation estimates as premises. The displacement ledger
charges each actual target occurrence. The controls expose failure
of the endpoint identity on an open route and attain the closed
coefficient in an exact example.

`Max.Remeshing.RemeshingPulledRead` pulls symmetric lower charges through their
actual prefixes. If the charges are bounded on the reached states and
the exact dual fits the budget, the squared signed defect is at most
the certified coefficient times twice the physical loss. A unit control
has positive physical loss and a read-visible null direction for the
selected lower form.

`Max.BackwardEuler.UniformLowLossRead` works in supplied mass-orthonormal diagonal
coordinates, with read rows that vanish on the loss kernel. On full
norm balls of strictly positive radius and with uniformly bounded
read rows, vanishing read at vanishing loss is equivalent to uniform
decay of the aggregate low-spectrum read weight. A linear weight
envelope gives the logarithmic squared tolerance. In the growing
dimension control, every single-mode bound holds while the aggregate
violates the uniform criterion. Other controls exercise a divergent
square-root multiplier, selected inputs, and capped affine domains.
Realization by complete Whitney words remains a geometric premise.

```sh
lake build Max.Remeshing.RemeshingClosedInstrumentRegressions Max.Remeshing.RemeshingPulledRead \
    Max.BackwardEuler.UniformLowLossReadRegressions
```

#### Length-free read ledgers

`Max.Remeshing.RemeshingProjectionLedger` works with words of `Projection` targets
in a real inner product space. Suppose every target fixes every field in
the range of a common projector $C$. Then the word map $T$ satisfies
$C(Tx) = Cx$, and $\|x - Cx\|^2$ drops by the squared residual at each
step and by twice the loss over the word.

The step ledger with read $e$ and coefficient $c$ asks, at each incoming
state $y$ with target $p$, that
$|\langle e, y - py\rangle|\,\|y - Cy\| \le c\,\|y - py\|^2$. If every
target fixes the range of $C$ and every step meets the ledger,
`readVariation_le_of_ledger` bounds the sum of the absolute read
increments by $2c$ times the drop of $\|x - Cx\|$ from input to output.
If in addition $0 \le c$, `signed_read_le_of_ledger` bounds the absolute
signed read change $|\langle e, Tx - x\rangle|$ by $2c$ times that drop,
by $2c$ times the square root of twice the loss, and by
$2c\,\|x - Cx\|$. These bounds contain no word length and no closure
premise.

`PairCertificate` replaces the reached states by every field $y$ fixed
by a source projector with $Cy = 0$. For a target $p$ it asks that
$|\langle e, y - py\rangle|\,\|y\| \le c\,\|y - py\|^2$. Suppose a start
projector fixes the input and the range of $C$, every target fixes the
range of $C$, and each consecutive pair in the start followed by the
word has the certificate with read $e$ and coefficient $c$. Then
`ledger_of_pairs` gives the step ledger with coefficient $c$ at every
incoming state. On the same source fields, a gap
$s\,\|y\| \le \|y - py\|$ with $0 < s$ and a visibility bound
$|\langle e, y - py\rangle| \le b\,\|y - py\|$ with $b \le cs$ give the
certificate.

For `closed_read_le_of_ledger`, a projector `base` fixes the input and
the output, every target fixes a field $q$ and the range of $C$,
$0 \le c$, and every step meets the ledger with coefficient $c$ for the
read `base g - q`. Then the absolute signed read of $g$ is at most $2c$
times the square root of twice the loss. `closed_read_le_of_pairs`
assumes certificates with read `base g - q` and coefficient $c$ on
consecutive pairs of `base` followed by the word instead of the ledger,
and also assumes that `base` fixes the range of $C$. Let a linear map
send a direction space into the fields. If every target fixes the range
of $C$, $0 \le c$, every step from every image field meets the ledger
with read $e$ and coefficient $c$, and $y$ solves the witness equation
of `Max.Remeshing.RemeshingSignedReturn` for this map, this word, the inner
product, and the read by $e$, then `witness_le_of_ledger` bounds the defect of $y$ by
$4c^2$.

The budget bounds use no common projector. If each step $k$ has absolute
read increment at most $b_k$ times its residual norm at its incoming
state, `signed_read_le_of_budget` bounds the absolute signed read change
by $(\sum_k b_k^2)^{1/2}$ times the square root of twice the loss, with
$k$ ranging over the steps. If a projector $R_k$ fixes the residual of
each step $k$ at its incoming state and
$\sum_k \|R_k e\|^2 \le \Lambda\,\|e\|^2$,
`signed_read_le_of_residual_spaces` bounds the absolute signed read
change by $\sqrt{\Lambda}\,\|e\|$ times the square root of twice the
loss. By `displacement_sq_le`, the squared endpoint displacement of
every word of length $m$ is at most $m$ times twice the loss.

`Max.Remeshing.RemeshingProjectionLedgerControls` takes the rotating-line words of
`Max.Remeshing.RemeshingProjectionReversal` with input and read $u(0)$ and with
$C = 0$. For every coefficient $c$, `no_uniform_ledger` gives a word
with $n \ge 2$ on which not every step meets the ledger with coefficient
$c$ at its incoming state. In `start_containment_needed`, a planar start
projector fixes the input, a target fixes the range of $C$, and the
single pair has the certificate with coefficient zero, while the start
does not fix the range of $C$. Its first step fails the ledger with
coefficient zero and the read changes by $-1$, so `ledger_of_pairs`
fails without the start hypothesis on the range of $C$.

```sh
lake build Max.Remeshing.RemeshingProjectionLedger Max.Remeshing.RemeshingProjectionLedgerControls
```

#### Future and pairwise ledgers

`Max.Remeshing.RemeshingProjectionFutureLedger` replaces the common projector by a
family $C_k$ indexed by the step. For nonnegative $a_k$ with tails
$T_k = \sum_{k \le j < n} a_j$, `tail_sum_le` bounds the sum over
$k < n$ of $a_k/\sqrt{T_k}$ by $2\sqrt{T_0}$, where a term with
$T_k = 0$ is zero by the convention $x/0 = 0$.

At step $k$ of a word $w$ with incoming state $y$, write $T_k$ for the
remaining doubled loss `2 * loss (w.drop k) y`. If every step satisfies
$|\langle e, y - py\rangle|\,\sqrt{T_k} \le c\,\|y - py\|^2$ at its
incoming state, `readVariation_le_of_remaining` bounds the sum of the
absolute read increments, and `signed_read_le_of_remaining` the absolute
signed read change, by $2c$ times the square root of twice the loss.
This form uses no projector.

The projector-family form assumes, in index form, that the target `w[j]`
fixes the range of $C_k$ whenever $k \le j$ and $j$ is less than the
word length. Under that containment alone, `remaining_le_distance`
bounds $T_k$ by the squared distance from the incoming state of step $k$
to the range of $C_k$. If in addition every step $k$ meets the ledger
for $C_k$ with read $e$ and coefficient $c$ at its incoming state,
`readVariation_le_of_future_ledger` and
`signed_read_le_of_future_ledger` give the same $2c$ bounds. Neither the
remaining-loss form nor the projector-family form assumes $0 \le c$. If
every target fixes the range of one projector $C$ and every step meets
the ledger for $C$ with read $e$ and coefficient $c$,
`signed_read_le_of_constant_ledger` gives the square-root bound of
`signed_read_le_of_ledger` without assuming $0 \le c$.

In `EachPair`, step $k$ has the source `start` for $k = 0$ and the
target of step $k - 1$ otherwise. Suppose the start fixes the input, the
source and the target of every step $k$ fix the range of $C_k$, and
every step $k$ has the static pair certificate for $C_k$ with read $e$
and coefficient $c$. Then `future_ledger_of_pairs` gives the ledger for
$C_k$ with read $e$ and coefficient $c$ at every incoming state.
`signed_read_le_of_future_pairs` assumes that the start fixes the input,
the index-form containment above, and, for every step $k$, that its
source fixes the range of $C_k$ and that it has the static pair
certificate for $C_k$ with read $e$ and coefficient $c$. It gives the
$2c$ bound on the absolute signed read change.

For a word written as the concatenation of $J$ segments, suppose every
segment has absolute signed read change at most $2c$ times the square
root of twice its own loss at its incoming state. Then
`signed_read_le_of_segments` bounds the absolute signed read change of
the whole word by $2c$ times the sum of those square roots, with no sign
condition on $c$. `segmentRoots_le` bounds that sum by $\sqrt{J}$ times
the square root of twice the total loss.
`signed_read_le_of_future_segments` assumes $0 \le c$ and, for every
segment at its incoming state, a family with the index-form containment
within that segment and the ledger for read $e$ with coefficient $c$. It
gives the bound by $2c$ times the sum of the roots, and the bound of
that quantity by $2c\sqrt{J}$ times the square root of twice the loss.

`Max.Remeshing.RemeshingProjectionFutureLedgerControls` defines `IsMeet s t m` to
mean that $m$ fixes a field if and only if $s$ and $t$ both fix it. By
`IsMeet.unique`, two meets of the same pair agree on every field.
`PairwiseCertificate e c s t` asks for some meet of $s$ and $t$ relative
to which the static pair certificate with read $e$ and coefficient $c$
holds.

On the L² product $E \times \mathbb{R}$, `flat` projects onto
$E \times 0$, `cylinder Y` onto $\mathrm{range}\,Y \times \mathbb{R}$,
and `floor Y` onto $\mathrm{range}\,Y \times 0$. By `flat_cylinder`,
`flat` and `cylinder Y` commute with product `floor Y`. By
`isMeet_flat_cylinder`, `floor Y` is a meet of `flat` and `cylinder Y`
in both orders. For a read $e$ fixed by `flat`,
`pairCertificate_flat_cylinder` gives both pairs the static certificate
with coefficient $\|e\|$ relative to `floor Y`. For such $e$,
`alternate_isChain` gives the pairwise certificate with coefficient
$\|e\|$ to every consecutive pair of `flat` followed by `alternate Ys`,
the word $Y_1 \times \mathbb{R}$, $E \times 0$, ...,
$Y_n \times \mathbb{R}$, $E \times 0$. On inputs $(x, 0)$,
`alternate_apply` shows that this word has the word map and the loss of
the open word $Y_1, \dots, Y_n$.

For every $K$, `no_uniform_pairwise_ledger` gives a projector `base` on
$\mathrm{Plane} \times \mathbb{R}$, a word $w$, a unit read $e$, and an
input $v$, with $e$, $v$, and the endpoint fixed by `base`. Every
consecutive pair of `base` followed by $w$ has the pairwise certificate
with coefficient one, and the absolute signed read change exceeds $K$
times the square root of twice the loss. This negates the existence of
one $K$ that bounds the absolute signed read change by $K$ times the
square root of twice the loss for every such base, word, unit read, and
input whose consecutive pairs have the pairwise certificate with
coefficient one. The proof embeds the rotating-line words of
`Max.Remeshing.RemeshingProjectionReversal` with `alternate`.

`source_containment_needed` gives planar projectors `start`, $p$, $q$, a
family $C_k$, a read $e$, and an input $x$. The start fixes the input
and the range of $C_0$, the target of step $j$ of $[p, q]$ fixes the
range of $C_k$ whenever $k \le j$, and both pairs have the static
certificate for $C_k$ and read $e$ with coefficient zero, while $p$, the
source of step one, does not fix the range of $C_1$. Step one fails the
ledger for $C_1$ with coefficient zero and the read changes by $-1$, so
`signed_read_le_of_future_pairs` fails without source containment.

In four-dimensional Euclidean space with standard unit vectors `unit 0`,
..., `unit 3`, `fixtureA` projects onto the span of `unit 0` and
`unit 1`, `fixtureB q` onto the span of `unit 2` and `slant q` $=$
`q • unit 1 + unit 3`, and `fixtureC q` onto the span of `unit 0` and
`slant q`. For $1 \le q$, `fixtureB_constant` shows that only zero is
fixed by both `fixtureA` and `fixtureB q`, and that $(q^2+1)/(2q)$ is
the least coefficient of the static pair certificate of that pair
relative to the zero projector with read `unit 0`. For $1 \le q$, it
also gives residual budget one for the word
`[fixtureB q, fixtureC q, fixtureA]` and read `unit 0`, so for every
input the absolute change of the read by `unit 0` under that word is at
most the square root of twice the loss.

```sh
lake build Max.Remeshing.RemeshingProjectionFutureLedger Max.Remeshing.RemeshingProjectionFutureLedgerControls
```

#### Patch-gap and running-intersection constants

`Max.Remeshing.RemeshingProjectionRestriction` states its closed-word bound for any
squared extension constant `extensionSq` and local squared sine `sineSq`
with $0 <$ `sineSq` $\le$ `extensionSq`. Put
$\alpha =$ `extensionSq / sineSq`. Suppose `start` fixes the input $x$ and
the output, every target fixes $Cx$ for a common projector $C$ and fixes
$Rg$ for a registered projector $R$, and every target other than `start`
has a `PatchGap` certificate with these constants, common projector $C$,
and one local start projector. Then `closed_signed_read_le_of_patches`
bounds $|\langle g, Tx - x\rangle|$ for the word map $T$ by
$(\sqrt{\alpha} + \sqrt{\alpha - 1})\,\|\mathrm{start}\,g - Rg\|$ times the
square root of twice the loss, with no word length in the constant. The
multiplier $44$ is the case $\alpha = 480$. `closed_signed_read_le_27` and
`closed_signed_read_le_14` take `PatchGap` certificates with local squared
gap $1/16$ and squared extension constants $11$ and $3$, so $\alpha = 176$
and $\alpha = 48$, and give the multipliers $27$ and $14$. The values $11$
and $3$ enter only as `PatchGap` hypotheses. Their Whitney derivations,
$1 + \sigma \le 11$ from the starting mass floor $I/6$ under shape
bound $\sigma \le 10$ and the section norm of the nine-square mesh, are not
checked in Lean, and the literal tables below are not bound to `PatchGap`
projectors. The coercive-window step `displacement_sq_of_loss` is now
public: if every target fixes $Cx$, $1 \le k$, and $\|x - Cx\|^2$ is at most
$k$ times twice the loss, then the squared endpoint displacement is at most
$(\sqrt{k} + \sqrt{k - 1})^2$ times twice the loss.

`Max.Remeshing.RemeshingRunningIntersection` follows the exact running intersection
of a word. In `RunningGaps W w sines X`, a `keep` step requires the visited
space to contain every field fixed by the current intersection projector
$W$. A `shrink` step supplies a projector $W'$ whose fixed fields are
exactly those fixed by both $W$ and the visited projector $p$, a field fixed
by $W$ that $p$ moves, so that the intersection strictly shrinks, and a
squared sine $s > 0$ with $s\,\|y\|^2 \le \|y - Wy\|^2$ for every $y$ with
$py = y$ and $W'y = 0$. The Friedrichs hypothesis is thus measured on the
visited space, after removing the new intersection, against the preceding
intersection. The squared sines are listed in order, one at each strict
decrease, and $X$ is the last intersection. `runningSq sines b` maps $b$ to
$(1 + b)/s$ at each listed $s$ in turn, and `runningSq_zero` writes
$B^2 =$ `runningSq sines 0` as $\sum_{l} \prod_{k \ge l} s_k^{-1}$ over the
listed sines. If `RunningGaps start w sines X` holds, `start` fixes the
input and the output, and every target fixes $Rg$, then
`closed_signed_read_le_of_running` bounds $|\langle g, Tx - x\rangle|$ for
the word map $T$ by
$(\sqrt{1 + B^2} + B)\,\|\mathrm{start}\,g - Rg\|$ times the square root of
twice the loss. If $0 < \tau$ and each of the $q$ listed squared sines is at
least $\tau$, `runningSq_le_of_floor` bounds $B^2$ by
$\sum_{r=1}^{q} \tau^{-r}$. In finite dimension,
`RunningGaps.length_add_finrank_le` bounds the number of listed sines plus
the dimension of the space fixed by $X$ by the dimension of the space fixed
by $W$, and `RunningGaps.runningSq_le_of_floor_finrank` bounds $B^2$ by
$\sum_{r=1}^{d} \tau^{-r}$, where $d$ is the dimension of the space fixed by
the first intersection projector. One decrease with squared sine
$1/\alpha$ gives $\sqrt{1 + \alpha} + \sqrt{\alpha}$, weaker than the
patch-gap constant $\sqrt{\alpha} + \sqrt{\alpha - 1}$.

`Max.Remeshing.RemeshingCenterVariation` takes projectors $V_t$ for parameters $t$
in a set $I$, each fixing every field fixed by a projector $X$. Suppose
$\|V_t v - Xv\|^2 \le (1 - \theta\,|t - s|)\,\|v - Xv\|^2$ for all
$s, t \in I$ and every $v$ with $V_s v = v$. For a path from $s \in I$
through parameters in $I$ with total variation $\mathcal V$ (`variation`)
and word map $T$, `distance_sq_le_exp` bounds $\|Tv - Xv\|^2$ by
$e^{-\theta \mathcal V}\,\|v - Xv\|^2$ for every $v$ with $V_s v = v$. If
also $0 \le \theta$, $0 < \theta V_\ast$, $V_\ast \le \mathcal V$, $V_s$ fixes
the input and the output, and every target fixes $Rg$, then
`closed_signed_read_le_of_variation` bounds $|\langle g, Tx - x\rangle|$ by
$(\kappa^{-1/2} + \sqrt{\kappa^{-1} - 1})\,\|V_s g - Rg\|$ times the square
root of twice the loss, where $\kappa = 1 - e^{-\theta V_\ast}$. The
contraction hypothesis is an input. The Whitney diamond jump inequality
that would supply it is not checked here.

```sh
lake build Max.Remeshing.RemeshingProjectionRestriction Max.Remeshing.RemeshingRunningIntersection \
    Max.Remeshing.RemeshingCenterVariation
```

#### Tree collapse for closed words

`Max.Remeshing.RemeshingProjectionTree` works with `Projection` targets in a real
inner product space. For projectors $s$, $u$, $t$, suppose every field $y$
fixed by $s$ has $\|y - uy\|^2 \le a\,\|y\|^2$ and every field $z$ fixed by
$t$ has $\|z - uz\|^2 \le b\,\|z\|^2$. Then `three_point_le` gives
$\|t(uy) - ty\| \le \sqrt{a}\,\sqrt{b}\,\|y\|$ for every field $y$ fixed by
$s$. Let $P$ be a family of projectors indexed by a pseudometric space with
distance $d$, let $0 \le c$, and suppose that for all parameters $s$, $t$
every field $y$ fixed by $P_s$ has
$\|y - P_t y\|^2 \le c\,d(s,t)\,\|y\|^2$. Then `three_point_family` gives
$\|P_t P_u y - P_t y\| \le c\sqrt{d(t,u)\,d(u,s)}\,\|y\|$ for all
parameters $s$, $u$, $t$ and every field $y$ fixed by $P_s$.

`visits q i n` is the chronological word with targets
$q_{i+1}, \dots, q_{i+n}$. Write $L_n$ for `Nat.clog 2 n`, the least $L$
with $n \le 2^L$. Let $0 \le c$, let $l_k \ge 0$ for all $k$, and write
$V(a,b) = \sum_{a \le k < b} l_k$. Suppose that for all positions
$i \le a \le b \le i + n$, every field $y$ fixed by $q_a$ has
$\|y - q_b y\|^2 \le c\,V(a,b)\,\|y\|^2$ and every field $z$ fixed by $q_b$
has $\|z - q_a z\|^2 \le c\,V(a,b)\,\|z\|^2$. Then `chord_le` gives
$\|Ty - q_{i+n} y\| \le c\,L_n\,V(i,i+n)\,\|y\|/2$ for the word map $T$ of
`visits q i n` and every field $y$ fixed by $q_i$. Under the same
hypotheses with $i = 0$ and $n = m$, and with $q_m = q_0$,
`closed_visits_le` gives $\|Ty - y\| \le \min(2, c\,L_m\,V(0,m)/2)\,\|y\|$
for the word map $T$ of `visits q 0 m` and every field $y$ fixed by $q_0$.
Let $t$ be a sequence of parameters with $t_m = t_0$, and write
$\mathcal V = \sum_{k < m} d(t_k, t_{k+1})$. For a family $P$ with
$0 \le c$ and the upper bound above, `closed_word_le` gives
$\|Ty - y\| \le \min(2, c\,L_m\,\mathcal V/2)\,\|y\|$ for the word map $T$
of the word visiting $P_{t_1}, \dots, P_{t_m}$ and every field $y$ fixed by
$P_{t_0}$.

Suppose projectors $p$ and $r$ fix every field in the range of a projector
$C$, and every field $y$ fixed by $p$ with $Cy = 0$ has
$\|y - ry\|^2 \le g\,\|y\|^2$. Then `gap_of_common` gives
$\|y - ry\|^2 \le g\,\|y - Cy\|^2$ for every field $y$ fixed by $p$, and if
also $0 \le g$, `gap_of_common_le` gives $\|y - ry\|^2 \le g\,\|y\|^2$. Let
every $P_s$ fix the range of $C$, let $0 \le c$, and assume the upper bound
only for fields $y$ fixed by $P_s$ with $Cy = 0$. Then
`three_point_of_common` gives the bound of `three_point_family` for every
field $y$ fixed by $P_s$, and for $t_m = t_0$ `closed_word_le_of_common`
gives the bound of `closed_word_le` for every field $y$ fixed by $P_{t_0}$,
each with $\|y - Cy\|$ in place of $\|y\|$.

Suppose $q_k$ fixes the range of $C$ for $k \le m$, and for $k < m$ every
field $y$ fixed by $q_k$ with $Cy = 0$ has
$c_1 l_k\,\|y\|^2 \le \|y - q_{k+1} y\|^2$. Then `loss_floor` bounds twice
the loss of `visits q 0 m` at every field $y$ fixed by $q_0$ below by
$(1 - e^{-c_1 V(0,m)})\,\|y - Cy\|^2$. Suppose instead that every $P_s$
fixes the range of $C$ and that for all parameters $s$, $t$ every field $y$
fixed by $P_s$ with $Cy = 0$ has
$c_1\,d(s,t)\,\|y\|^2 \le \|y - P_t y\|^2$. Then `loss_floor_family`
bounds twice the loss of the word visiting $P_{t_1}, \dots, P_{t_m}$ at
every field $y$ fixed by $P_{t_0}$ below by
$(1 - e^{-c_1 \mathcal V})\,\|y - Cy\|^2$.

For $0 < c_1$, $0 < c_2$ and $0 < L$, `read_constant_le` shows that
$K = 2/\sqrt{1 - e^{-4c_1/(c_2 L)}}$ is positive and at most
$\sqrt{4 + (c_2/c_1)L}$. `closed_visits_displacement_le` assumes
$0 < c_1$, $0 < c_2$, $2 \le m$, $l_k \ge 0$ for all $k$, $q_m = q_0$, and
that $q_k$ fixes the range of $C$ for $k \le m$. It also assumes the two
position bounds for $0 \le a \le b \le m$ with $c_2$ in place of $c$, for
fields with $Cy = 0$, and the step lower bounds of `loss_floor`. For every
field $y$ fixed by $q_0$ it bounds $\|Ty - y\|$, with $T$ the word map of
`visits q 0 m`, by $K$ with $L = L_m$ times the square root of twice the
loss. `closed_word_read_le` assumes $0 < c_1$, $0 < c_2$, $2 \le m$ and
$t_m = t_0$, that every $P_s$ fixes the range of $C$, and that for all
parameters $s$, $t$ every field $y$ fixed by $P_s$ with $Cy = 0$ has
$c_1\,d(s,t)\,\|y\|^2 \le \|y - P_t y\|^2 \le c_2\,d(s,t)\,\|y\|^2$. For
every field $y$ fixed by $P_{t_0}$ and every read $e$, it bounds
$|\langle e, Ty - y\rangle|$, with $T$ the word map of the word visiting
$P_{t_1}, \dots, P_{t_m}$, by $K\,\|e\|$ with $L = L_m$ times the square
root of twice the loss, and it gives $K \le \sqrt{4 + (c_2/c_1)L_m}$.

`Max.Remeshing.RemeshingProjectionTreeControls` uses the projector `line v` onto the
line through a nonzero vector $v$ of the plane, with parameter sites in
$\mathbb{R} \times \mathbb{R}$ under the sup distance. In
`three_point_attained`, the lines through $(1,0)$, $(1,1)$, $(0,1)$ at the
sites $(0,0)$, $(1,0)$, $(2,0)$ have
$\|y - P_t y\|^2 = \frac12 d(s,t)\,\|y\|^2$ for all sites $s$, $t$ and
every field $y$ fixed by $P_s$. At the unit field $(1,0)$, both sides of the
three-point estimate of `three_point_family` for the three sites in order
equal $1/2$. The closed word through $(1,1)$ and back moves $(1,0)$ by
$1/2$, and the bound of `closed_word_le` for that word is $1/2$.

In `floor_needs_common`, the identity at $(0,0)$ and the line $C$ through
$(0,1)$ at $(1,0)$ fix the range of $C$. Every field $y$ fixed by the
projector $P_s$ at site $s$ with $Cy = 0$ has
$d(s,t)\,\|y\|^2 \le \|y - P_t y\|^2$, and every field $y$ fixed by $P_s$
has $\|y - P_t y\|^2 \le d(s,t)\,\|y\|^2$. The closed word through the
second site and back has variation $2$. The field $(1,1)$, fixed by the
identity, has doubled loss $1$, which is less than
$(1 - e^{-2})\,\|(1,1)\|^2$ and at least
$(1 - e^{-2})\,\|(1,1) - C(1,1)\|^2$. The field $(0,1)$ has doubled loss
$0$, which is less than $(1 - e^{-2})\,\|(0,1)\|^2$.

In `tree_beats_length`, the lines through $(1,0)$, $(2,1)$, $(3,4)$ at the
sites $(0,0)$, $(1,0)$, $(2,0)$ have
$\|y - P_t y\|^2 \le \frac{8}{25} d(s,t)\,\|y\|^2$ for every field $y$
fixed by $P_s$. The closed word through the sites $(1,0)$, $(2,0)$,
$(1,0)$, $(0,0)$ has variation $4$ and moves the unit field $(1,0)$, fixed
by the first line, by $9/25$. The bound of `closed_word_le` for it is
$32/25$, and the same expression with the word length $4$ in place of $L_4$
is $2$.

In `fan_consecutive`, $F_k =$ `fan k` is the line through $(1,0)$, $(4,1)$,
$(2,1)$, $(1,1)$, $(1,2)$, $(1,4)$, $(0,1)$, $(-1,4)$, $(-1,2)$, $(-1,1)$,
$(-2,1)$, $(-4,1)$ for $k = 0, \dots, 11$ and through $(1,0)$ for
$k \ge 12$. For $k < 12$, every field $y$ fixed by $F_k$ has
$\|y - F_{k+1} y\|^2 = l_k\,\|y\|^2$ and every field $z$ fixed by $F_{k+1}$
has $\|z - F_k z\|^2 = l_k\,\|z\|^2$, where $l_k$ is `fanCost k`, and
$\sum_{k < 12} l_k = 14/17$. The word `visits fan 0 12` moves the unit
field $(1,0)$, fixed by $F_0$, by $86212849/52200625$, and
$\min(2, L_{12} \cdot \frac{14}{17}/2) = 28/17$. The field $(1,0)$ has
$\|(1,0) - F_6(1,0)\|^2 = 1$, while $\sum_{k < 6} l_k = 7/17$.
`consecutive_gaps_fail` shows that it is false that for every sequence $q$
of projectors on the plane, every $l$ with $l_k \ge 0$ for all $k$, and
every $m$ with $q_m = q_0$, the two gap bounds of `closed_visits_le` with
$c = 1$ for the consecutive positions $b = a + 1 \le m$ imply its bound for
every field fixed by $q_0$.

In `depth_needed`, the lines through $(1,0)$, $(1,1)$, $(0,1)$, $(-1,1)$
at the corners $(0,0)$, $(1/2,1/2)$, $(1,0)$, $(1/2,-1/2)$ have
$\|y - P_t y\|^2 = d(s,t)\,\|y\|^2$ for every field $y$ fixed by $P_s$. The
closed word through the corners in this order and back to $(0,0)$ has
variation $2$ and moves the unit field $(1,0)$, fixed by the first line, by
$5/4$. The bound of `closed_word_le` for it is $2$, and for every
$\kappa < 5/4$ the same expression with $\kappa$ in place of $L_4$ is less
than $5/4$. `constant_depth_fails` shows that for every $\kappa < 5/4$ it
is false that every family of projectors on the plane over a pseudometric
space, with $0 \le c$ and the upper bound, every parameter sequence with
$t_m = t_0$, and every field $y$ fixed by $P_{t_0}$ satisfy
$\|Ty - y\| \le \min(2, c\,\kappa\,\mathcal V/2)\,\|y\|$.

In one run on the development machine, each module built alone after its
dependencies, `Max.Remeshing.RemeshingProjectionTree` and
`Max.Remeshing.RemeshingProjectionTreeControls` took about 17 s and 16 s and 3.0 GB
each.

From `proofs/`, run

```sh
lake build Max.Remeshing.RemeshingProjectionTree Max.Remeshing.RemeshingProjectionTreeControls
```

#### Order certificates

`Max.Remeshing.RemeshingProjectionOrder` works with a real square matrix $T$, indexed
by a finite type, with nonnegative entries and weights $p$ with $Tp \le p$
and $T^\top p \le p$ entrywise. If every $p_j$ is positive,
`read_sq_le_of_order` gives
$(p^\top(x - Tx))^2 \le \|p\|^2\,(\|x\|^2 - \|Tx\|^2)$ for every $x$, with
Euclidean norms of coordinate vectors. `read_sq_le_of_support` gives the
same bound when $p_j \ge 0$ for every $j$ and $x_j = 0$ wherever $p_j = 0$.
`read_sq_le_of_contraction` gives it for weights of any sign when
$\|Ty\| \le \|y\|$ for every $y$. If for each $k < n$ the step $A_k$ has
nonnegative entries, $A_k p_k \le p_{k+1}$ and $A_k^\top p_{k+1} \le p_k$,
then by `order_of_steps` the product $T = A_{n-1} \cdots A_0$
(`stepProduct`) has nonnegative entries, $Tp_0 \le p_n$ and
$T^\top p_n \le p_0$.

Let $w$ be a word of $m$ `Projection` targets $w_0, \dots, w_{m-1}$ in a
real inner product space, with word map $W$ and loss $L$.
`closed_read_le_of_order` takes frames $\varphi_k$, families of fields all
indexed by one finite type, with $\varphi_0$ orthonormal and
$\varphi_m = \varphi_0$, and step matrices $A_k$ with
$w_k\varphi_{k,j} = \sum_i A_{k,ij}\,\varphi_{k+1,i}$ for every $k < m$ and
every $j$. Suppose the steps $A_k$ with $k < m$ satisfy the hypotheses of
`order_of_steps` for weights $p$ with $p_m = p_0$, that
$\langle g, \varphi_{0,j}\rangle = p_{0,j}$ for every $j$, and that $x$ lies
in the span of $\varphi_0$. Then
$|\langle g, Wx - x\rangle| \le \|q_0\|\sqrt{2L(x)}$ with
$q_0 = \sum_j p_{0,j}\varphi_{0,j}$. Only $\varphi_0$ is assumed
orthonormal, and no sign condition on the weights is assumed.
`closed_read_le_of_return` gives the same bound for an orthonormal family
$\varphi$ indexed by a finite type, weights $p$ and one matrix $T$ with
nonnegative entries, $Tp \le p$ and $T^\top p \le p$, when the word sends
each $\varphi_j$ to $\sum_i T_{ij}\varphi_i$,
$\langle g, \varphi_j\rangle = p_j$ for every $j$, and $x$ lies in the span
of $\varphi$, with $q_0 = \sum_j p_j\varphi_j$.

`closed_read_le_of_frames` assumes that $\varphi_k$ is orthonormal for every
$k \le m$ and $\varphi_m = \varphi_0$, and that for every $k < m$ the target
$w_k$ fixes every member of $\varphi_{k+1}$ and sends every member of
$\varphi_k$ into the span of $\varphi_{k+1}$. It states the hypotheses of
`order_of_steps` for the cross Gram matrices `crossGram` with entries
$\langle\varphi_{k+1,i}, \varphi_{k,j}\rangle$ and, with the same weight,
read and input hypotheses, gives the bound of `closed_read_le_of_order`. By
`transport_of_frame`, a projector that fixes every member of an orthonormal
family $\psi$ and sends $\varphi_j$ into the span of $\psi$ sends
$\varphi_j$ to $\sum_i \langle\psi_i, \varphi_j\rangle\,\psi_i$.
`frameProjection` is the projector onto the span of an orthonormal family.

Let a projector $Q$ commute with every target. Then `loss_le_of_commuting`
bounds the loss at $Qx$ by the loss at $x$. If also $Qg = g$ and $0 \le K$,
`read_le_of_commuting` turns
$|\langle g, WQx - Qx\rangle| \le K\sqrt{2L(Qx)}$ into
$|\langle g, Wx - x\rangle| \le K\sqrt{2L(x)}$. With the hypotheses of
`closed_read_le_of_order`, except that $Qx$ instead of $x$ lies in the span
of $\varphi_0$, and with $Qg = g$, `closed_read_le_of_order_commuting` gives
the bound of that theorem for $x$.

In `Max.Remeshing.RemeshingProjectionOrderControls`, `weights_or_contraction_needed`
takes $T = \mathrm{diag}(0, 2)$, which has nonnegative entries. For each of
the weights $(1, 0)$ and $(1, -1)$ it gives $Tp \le p$ and $T^\top p \le p$,
while $x = (1, 1)$ has $(p^\top(x - Tx))^2 > \|p\|^2\,(\|x\|^2 - \|Tx\|^2)$.

In $\mathbb{R}^3$ with the unit vectors $e_0, e_1, e_2$ (`axis`), let
$s = a e_0 + b e_1$ (`slope a b`) with $a^2 + b^2 = 1$. The frames
`chain a b` are $(e_0, e_1)$, $(e_2, e_1)$, $(s, e_2)$, and $(e_0, e_1)$
again from index $3$ on, and `word a b` projects onto the spans of the
frames with indices $1$, $2$, $3$. `word_frames` shows that every frame is
orthonormal, that the frame with index $3$ equals the first, and that for
$k < 3$ target $k$ fixes the members of frame $k + 1$, sends the members of
frame $k$ into its span, and acts on them by the cross Gram matrix
`steps a b k`. By `steps_values` and `product_value`, the steps have rows
$(0, 0), (0, 1)$, then $(0, b), (1, 0)$, then $(a, 0), (b, 0)$, and their
product has rows $(0, ab)$ and $(0, b^2)$. By `word_coordinates`, for every
read $g$, the signed read of $g$ at the input $c_0 e_0 + c_1 e_1$ is
$\langle g, e_0\rangle(abc_1 - c_0) + \langle g, e_1\rangle(b^2c_1 - c_1)$
and twice the loss is $c_0^2 + a^2c_1^2$.

For $(a, b) = (-3/5, 4/5)$, `nonneg_needed` takes the weights $(1, 1)$ at
every index. They satisfy both comparison inequalities at every step, the
read $g = e_0 + e_1$ has coefficients $(1, 1)$ in the first frame, and $g$
lies in its span. The first two steps have nonnegative entries, and the last
step has the single negative entry $-3/5$. At the input $g$, the absolute
signed read of $g$ exceeds $\|q_0\|\sqrt{2L}$.

For $(a, b) = (3/5, 4/5)$, `backward_needed` takes the weights $(4, 1)$,
$(1, 1)$, $(1, 1)$, and $(4, 1)$ from index $3$ on (`forwardWeight`). The
steps have nonnegative entries and satisfy the forward inequality at every
step, the read $4e_0 + e_1$ has coefficients $(4, 1)$ in the first frame,
and the backward inequality fails at the last step. At the input
$e_0 - e_1$, which lies in the span of the first frame, the absolute signed
read exceeds $\|q_0\|\sqrt{2L}$.

For the same word, `read_needed` takes the weights `weight a b`, which are
$(3/5, 4/5)$, $(1, 4/5)$, $(1, 1)$, and $(3/5, 4/5)$ from index $3$ on. The
steps have nonnegative entries and satisfy both inequalities at every step,
the read $s$ has coefficients $(3/5, 4/5)$ in the first frame, and every
input in its span has absolute signed read of $s$ at most $\sqrt{2L}$. The
read $e_0$ has coefficients $(1, 0)$, which are not a multiple of
$(3/5, 4/5)$, and $\|e_0\| = \|q_0\| = 1$. At the input $3e_0 - 4e_1$, which
lies in the span of the first frame, the absolute signed read of $e_0$
exceeds $\|q_0\|\sqrt{2L}$.

For $a \ge 0$ and $b \ge 0$ with $a^2 + b^2 = 1$, `ratio_family` shows that
the steps have nonnegative entries and satisfy both inequalities for
`weight a b` at every step, that `weight a b` takes the same value at the
indices $3$ and $0$, that the read $s$ has coefficients $(a, b)$ with
$\|q_0\| = 1$, and that the product of the steps has rows $(0, ab)$ and
$(0, b^2)$. At the input $e_0$, twice the loss is $1$ and the absolute
signed read of $s$ is $a\,\|q_0\|\sqrt{2L}$. `constant_attained` shows that
for $(a, b) = (1, 0)$ the product of the steps is zero and the absolute
signed read of $s$ at the input $e_0$ equals $\|q_0\|\sqrt{2L}$.

For $(a, b) = (3/5, 4/5)$, `no_static_coefficient` shows that only zero is
fixed by every target of `word a b`. For every real $k$, the pair formed by
the projector onto the span of $(e_0, e_1)$ and the first target does not
have the static pair certificate of `Max.Remeshing.RemeshingProjectionLedger` relative
to the zero projector with read $s$ and coefficient $k$.

Let `line v` be the projector onto the line through a unit vector $v$ of
$\mathbb{R}^3$ and `vanish` the zero projector. By
`pairCertificate_line_iff`, for unit vectors $v$ and $u$ the static pair
certificate from `line v` to `line u` relative to `vanish`, with read $e$
and coefficient $c$, holds if and only if
$|\langle e, v\rangle - \langle u, v\rangle\langle e, u\rangle|$ is at most
$c\,(1 - \langle u, v\rangle^2)$. `lineWord b c` projects onto the lines
through $b$, $c$ and $e_0$, and the frames `lineChain b c` are $(e_0)$,
$(b)$, $(c)$, and $(e_0)$ again from index $3$ on.

For $b = (4/5, 3/5, 0)$ and $c = (3/5, 4/5, 0)$, `order_beats_ledger` shows
that the cross Gram steps of `lineChain b c` have nonnegative entries and
satisfy both comparison inequalities for the unit weight $(1)$, and that
every input on the line through $e_0$ has absolute signed read of $e_0$ at
most $\sqrt{2L}$. It also shows that only zero is fixed by every target, and
that $20/7$ is the least coefficient $k$ for which every consecutive pair of
the line through $e_0$ followed by `lineWord b c` has the static pair
certificate relative to `vanish` with read $e_0$ and coefficient $k$.

For $b = (3/5, 4/5, 0)$ and $c = (-3/5, 4/5, 0)$, `ledger_without_order`
shows that the least such coefficient is $1$, and that every input $v$ fixed
by the projector onto the line through $e_0$ has absolute signed read of
$e_0$ at most $2\sqrt{2L(v)}$. At the input $e_0$, the absolute signed read
of $e_0$ exceeds $\sqrt{2L}$. For every finite index type, frames $\varphi$,
steps $A$ and weights $p$, the hypotheses of `closed_read_le_of_order` for
`lineWord b c` with read $e_0$ and input $e_0$ do not all hold.

In one run on the development machine, each module built alone after its
dependencies, `Max.Remeshing.RemeshingProjectionOrder` took about 9 s and 3.0 GB of
resident memory and `Max.Remeshing.RemeshingProjectionOrderControls` about 10 s and
3.1 GB.

From `proofs/`, run

```sh
lake build Max.Remeshing.RemeshingProjectionOrder Max.Remeshing.RemeshingProjectionOrderControls
```

#### Cone order certificates

`Max.Remeshing.RemeshingProjectionConeOrder` works in a real inner product space $E$
with a set $K$ that is closed under addition and under multiplication by
positive reals and is acute: $\langle u, v\rangle \ge 0$ for $u, v \in K$.
Let $T$ and $T'$ be linear maps with
$\langle Tx, y\rangle = \langle x, T'y\rangle$ for all $x, y$, both mapping
$K$ into $K$, and let $p \in K$ with $p - Tp \in K$ and $p - T'p \in K$. If
$\|Ty\| \le \|y\|$ for every $y$, `cone_read_sq_le` gives
$\langle p, x - Tx\rangle^2 \le
\langle p, p - Tp\rangle\,(\|x\|^2 - \|Tx\|^2)$ for every $x$. Without the
contraction, `cone_read_sq_le_of_interval` gives the same bound when
$cp - x \in K$ and $cp + x \in K$ for some $c > 0$. By `cone_coefficient`,
acuteness, $TK \subseteq K$, $p \in K$ and $p - Tp \in K$ give
$0 \le \langle p, p - Tp\rangle \le \|p\|^2$.

`cone_order_of_steps` assumes $0 \in K$, closure under addition, and for
each $k < n$ maps $A_k$ and $A'_k$ that satisfy the adjoint relation, map
$K$ into $K$, and have $p_{k+1} - A_k p_k \in K$ and
$p_k - A'_k p_{k+1} \in K$. Then $T = A_{n-1} \cdots A_0$ (`mapProduct`)
and $T' = A'_0 \cdots A'_{n-1}$ (`adjointProduct`) satisfy the adjoint
relation, map $K$ into $K$, and have $p_n - Tp_0 \in K$ and
$p_0 - T'p_n \in K$. If also $K$ is closed under positive multiples and
acute, $\|A_k y\| \le \|y\|$ for every $k < n$ and every $y$, $p_0 \in K$
and $p_n = p_0$, then `cone_read_sq_le_of_steps` gives the bound of
`cone_read_sq_le` for $T$ and $p_0$.

On `EuclideanSpace ℝ ι`, `matrixMap` is the action of a real matrix and
`orthant` is the set of vectors with nonnegative coordinates. For $T$ with
nonnegative entries, $Tp \le p$ and $T^\top p \le p$,
`read_sq_le_of_positive`, when every $p_j$ is positive, and
`read_sq_le_of_orthant`, when $p \ge 0$ and $\|Ty\| \le \|y\|$ for every
$y$, give $(p^\top(x - Tx))^2 \le p^\top(p - Tp)\,(\|x\|^2 - \|Tx\|^2)$.
For $p \ge 0$, `orthant_coefficient` gives
$0 \le p^\top(p - Tp) \le \|p\|^2$. `read_sq_le_of_order_via_cone` derives
the conclusion of `read_sq_le_of_order` from `read_sq_le_of_positive`,
`orthant_coefficient` and `sq_mulVec_le`. With the hypotheses of
`closed_read_le_of_order`, $p_0 \ge 0$ and
$q = \sum_j p_{0,j}\varphi_{0,j}$, `closed_read_le_of_order_sharp` gives
$|\langle g, Wx - x\rangle| \le
\sqrt{\langle q, q - Wq\rangle}\,\sqrt{2L(x)}$ and
$0 \le \langle q, q - Wq\rangle \le \|q\|^2$.

In `Max.Remeshing.RemeshingProjectionConeOrderControls` each of `acute_needed`,
`positive_needed`, `positiveAdjoint_needed`, `forward_needed`,
`backward_needed` and `contraction_needed` proves every hypothesis of
`cone_read_sq_le` except the one it names, and gives an input $x$ at which
$\langle p, x - Tx\rangle^2$ exceeds $\langle p, p - Tp\rangle$ times the
drop $\|x\|^2 - \|Tx\|^2$. `acute_needed` takes the wedge
$|y_1| \le 3y_0$ in the plane, $T = \mathrm{diag}(1/2, -1/2)$ with
$T' = T$, $p = (1, 1)$ and $x = (1, 3)$. Here $(1, 3)$ and $(1, -3)$ lie
in $K$ with inner product $-8$, the squared read is $25$, the drop is
$15/2$, and $\langle p, p - Tp\rangle = \|p\|^2$. The cone `skew` in
$\mathbb{R}^3$ consists of the $(a, b, c)$ with $0 \le c \le a$ and
$c \le b$, and `skewStep` has rows $(1/2, 1/2, -1/2)$, $(0, 0, 1/2)$ and
$(0, 0, 1/2)$. `positiveAdjoint_needed` takes $T$ the map of `skewStep`,
$T'$ the map of its transpose and $x = (1, 1, -2)$; `positive_needed`
swaps the two maps and takes $x = (-2, 1, 1)$. Both take $p = (1, 1, 0)$,
and in both the drop is $0$ and the read is $1$, so no coefficient works.
`forward_needed` takes the orthant of the plane, $T(a, b) = (0, a)$,
$p = (2, 1)$ and $x = (1, 0)$, again with drop $0$ and read $1$.
`backward_needed` takes the orthant, rows $(0, 1/2)$ and $(0, 1/2)$,
$p = (3, 1)$ and $x = (3, -2)$: the read and the drop are $11$,
$\langle p, p - Tp\rangle = 8$ and $\|p\|^2 = 10$. `contraction_needed`
takes the orthant, $T = \mathrm{diag}(0, 2)$, $p = (1, 0)$ and
$x = (1, 1)$, with read $1$ and drop $-2$.

For $a, b \ge 0$ with $a^2 + b^2 = 1$, `sharp_attained` shows that
`word a b` with the frames `chain a b`, the steps `steps a b`, the weights
`weight a b`, the read $q$ = `slope a b` and the input `axis 0` satisfies
the hypotheses of `closed_read_le_of_order_sharp`, that
$\langle q, q - Wq\rangle = a^2$, and that the bound of that theorem is an
equality at `axis 0`. For $b > 0$, `coefficient_improves` gives
$\langle q, q - Wq\rangle < \|q\|^2$ and an absolute signed read at
`axis 0` strictly below the bound of `closed_read_le_of_order`. For the
$1 \times 1$ matrix $T = (1/2)$ and $p = (1)$,
`coefficient_not_attained` shows that the hypotheses of
`read_sq_le_of_orthant` hold, that $p^\top(p - Tp) = 1/2$, and that every
squared read is $1/3$ times the drop.

`Max.Remeshing.RemeshingProjectionReturnControls` defines `hyperplane n`, the
projector onto the orthogonal complement of $n$, and `planeWord`, which
projects onto the complements of $(1, 0, 1)$, $(1, 2, 2)$ and $(0, 0, 1)$
in $\mathbb{R}^3$, in this order. By `return_verdict_not_repeated` it acts
on the vectors $(a, b, 0)$ by $M/9$, where $M$ has rows $(5, -2)$ and
$(1, 5)$. Every such $x$ has $\|Wx\|^2 \le \langle x, Wx\rangle$, and every
read $g$ has $|\langle g, Wx - x\rangle| \le \|g\|\sqrt{2L(x)}$, which
`read_le_of_firm` derives from the first inequality for any word. The
fifteen projections of `repeatBlock planeWord 5` have
$\langle x, W_5x\rangle = -131/6561 < \|W_5x\|^2$ at $x = (1, 1, 0)$, and
the eighteen of `repeatBlock planeWord 6` violate the bound for the read
and input $e = (1, 0, 0)$. A verdict on one return therefore does not pass
to its repetitions, while the step certificates of `cone_order_of_steps`
and `order_of_steps` compose. `slow_return` shows the same pattern for the
map of $M/81$ on the plane: $\|Tc\|^2 \le \langle c, Tc\rangle$ for every
$c$, failure of this for $T^5$ at $(1, 1)$, and for $e = (1, 0)$ a squared
read of $e$ under $T^6$ at the input $e$ above $\|e\|^2$ times the drop.

By `spectral_read`, a real $2 \times 2$ matrix $T$ with
$\operatorname{tr}(T)^2 < 4\det T$ and a vector $e \ne 0$ have some
$n > 0$ with $e^\top T^n e < 0$, and the squared read of $e$ under $T^n$ at
the input $e$ exceeds $e^\top e$ times the drop. By `planeWord_every_read`,
for every $(a, b) \ne (0, 0)$ some repetition of `planeWord` violates the
bound $|\langle e, Wx - x\rangle| \le \|e\|\sqrt{2L(x)}$ for the read and
input $e = (a, b, 0)$.

#### Nested two-letter families and storage certificates

`Max.Remeshing.RemeshingProjectionNested` works with two projections $p$ and $q$ of
a real inner product space. A word over $p$, $q$ and the identity is a
list of projections each of which is $p$, $q$, or fixes every vector, and
`alternation p q n` is the word $p, q, p, \dots$ of $n$ letters. By
`alternation_normal_form`, every such word has the word map of
`alternation p q n` or `alternation q p n` for some $n$, and so the same
loss $L$ at every input. If $sy = y$, `firm_of_fixed` gives
$\|Wy\|^2 \le \langle y, Wy\rangle$ for the word map $W$ of every
`alternation t s n`. `alternation_odd_firm` gives
$\|Wx\|^2 \le \langle x, Wx\rangle$ for every odd alternation and every
$x$, and `alternation_odd_read` gives
$|\langle g, Wx - x\rangle| \le \|g\|\sqrt{2L(x)}$ for every read $g$.

`nested_read_sq_le_two`: for every word $w$ over $p$, $q$ and the
identity, every read $g$ and every input $x$ of the whole space,
$\langle g, Wx - x\rangle^2 \le 2\|g\|^2 \cdot 2L(x)$. If $Wx - x$ lies
in a subspace $K$ with an orthogonal projection,
`nested_read_sq_le_two_of_mem` gives the same bound with $g$ replaced by
its projection onto $K$. By `displacement_orthogonal`, $Wx - x$ is
orthogonal to every vector that each letter of $w$ fixes.

In `Max.Remeshing.RemeshingProjectionNestedControls`, `axisLine` and `slopeLine t`
are the projections of the plane onto the first axis and onto the line
through $(1, t)$. By `two_sharp`, for every real $t$, the word
$[$`axisLine`, `slopeLine t`$]$, the read $g = (0, 1)$ and the input
$x = (1, -t)$ give a squared read equal to $(2 + t^2)/(1 + t^2)$ times
$\|g\|^2 \cdot 2L(x)$. By `two_least`, for every $K < 2$ some $t$ gives a
squared read above $K\|g\|^2 \cdot 2L(x)$.

`StorageCertificate N L letter g c` consists of labelled edges between
nodes of `N`, a start node, accepting nodes, a predicate of reachable
states per node and storages $S_n(x, \lambda)$. It requires that edges
preserve reachability; that along every edge from $n$ to $n'$ with
projection $P$,
$S_{n'}(Px, \lambda) - S_n(x, \lambda) \le
\|x - Px\|^2 - 2\lambda\langle g, x - Px\rangle$ at reachable $x$; that
$S_{\mathrm{start}}(x, \lambda) \le c\lambda^2$ at reachable $x$; and
that $S_n(x, \lambda) \ge 0$ at reachable states of accepting nodes. By
`StorageCertificate.read_sq_le`, every word that some path of edges from
the start node reads into an accepting node satisfies
$\langle g, Wx - x\rangle^2 \le c \cdot 2L(x)$ at every reachable $x$ of
the start node. The proof sums the supply `supply g lam w x`, which
`supply_eq` identifies with $2L(x) + 2\lambda\langle g, Wx - x\rangle$.
`read_sq_le_of_supply` derives the bound from $-c\lambda^2 \le$
`supply g lam w x` for every $\lambda$, and for $c \ge 0$ `supply_iff`
gives the converse.

`per_letter_storage_impossible` takes storages $S_p$ on the vectors fixed
by $p$ and $S_q$ on those fixed by $q$ of the form
$A(y) + \lambda B(y) + s\lambda^2$ with a constant $s$, between $0$ and
$c\lambda^2$, that satisfy the step inequalities from $p$ to $q$ and from
$q$ to $p$. It derives a contradiction when some $y$ fixed by $p$ has
$\langle g, y - qy\rangle \ne 0$. By
`StorageCertificate.per_letter_impossible`, no storage certificate has
storages of this form at two accepting nodes entered from the start node
by the two letters and joined by edges in both directions, when every
state is reachable at the start node and the same condition on $y$
holds.

For the read $g = (8, -5)$ and `tiltLine`, the projection onto the line
through $(3, 4)$, `tilt_violates` gives a squared read above
$\|g\|^2 \cdot 2L(x)$ for the word $[$`axisLine`, `tiltLine`$]$ at the
input $(-47, 20)$. By `tilt_return_nonneg`, every word over `axisLine`,
`tiltLine` and the identity has $\langle g, Wg\rangle \ge 0$, and by
`tilt_no_negative_return` the hypothesis of `negative_return_refutes`
fails for every such word when $K$ is the whole plane.

#### Storage certificates are complete

`Max.Remeshing.RemeshingProjectionStorageComplete` fixes letters, a read $g$, a
constant $c$, labelled edges between nodes of `N` with a start node and
accepting nodes, and a set $X_0$ of start states. The supply bound says
that $-c\lambda^2 \le$ `supply g lam (w.map letter) x` for every word $w$
that some path from the start node reads into an accepting node, every
$x \in X_0$ and every $\lambda$. By `supply_lower`, every storage
certificate satisfies this inequality for every word that it accepts
from its start node and every reachable state $x$ of its start node, and
`read_sq_le_of_supply` turns it into the bound of
`StorageCertificate.read_sq_le`.

`exists_storageCertificate` is the converse, with no hypothesis on $c$
or $X_0$: under the supply bound, some certificate on the nodes
`Option N` accepts from its start node exactly the same words, and the
reachable states of its start node are exactly $X_0$. The proof uses
`valueCertificate`. Its start node `none` has the edges of the original
start node and no incoming edge, and an edge into a node from which no
word is accepted is dropped. Its storage at a node $o$ is $c\lambda^2$
if no word is accepted from $o$, and otherwise the value storage
$V_o(x, \lambda)$, Mathlib's `iSup` in $\mathbb{R}$ of
$-$`supply g lam (w.map letter) x` over the words $w$ accepted from $o$.
That `iSup` is the least upper bound of a family that is nonempty and
bounded above; otherwise no least upper bound exists and it is Mathlib's
fallback value $0$. `RootReach.bounded` bounds the family above at
every reachable state, one edge at a time. By `value_le_storage`, every
certificate has storage at least $V$ of its own edges and accepting
nodes at its reachable states of nodes from which some word is accepted.
So the certificate of `exists_storageCertificate` has at most the
storage of every certificate on `Option N` with the same edges and
accepting nodes, at the reachable states of the latter at such nodes.
`value_isLUB` is the dynamic programming identity for $V$.

`supply_bound_iff`: the supply bound holds if and only if some
certificate on `Option N` accepts from its start node exactly the same
words and has every state of $X_0$ reachable at its start node. For
$c \ge 0$, `read_bound_iff` states the same with
$\langle g, Wx - x\rangle^2 \le c \cdot 2L(x)$ for every accepted word
$w$ and every $x \in X_0$ in place of the supply bound, where $W$ is the
word map and $L$ the loss of $w$.

`exists_state_storage_iff` concerns every word over the letters. A
single storage $S(x, \lambda)$ with
$S(Px, \lambda) - S(x, \lambda) \le
\|x - Px\|^2 - 2\lambda\langle g, x - Px\rangle$ for every letter $P$ at
every $x$ of the orbit of $X_0$ under the letters, $S \ge 0$ on the
orbit and $S \le c\lambda^2$ on $X_0$ exists if and only if the supply
bound holds on $X_0$ for every word. `per_letter_storage_impossible` and
`StorageCertificate.per_letter_impossible` apply only to storages of the
form $A(y) + \lambda B(y) + s\lambda^2$ with a constant $s$, and nothing
here asserts that form.

`Max.Remeshing.RemeshingProjectionStorageCompleteControls` works in the plane with
the letters `axisLine` and `tiltLine`. For the read $g = (8, -5)$ and
$c = 89$, the supply bound fails for the word
$[$`axisLine`, `tiltLine`$]$ at $(-47, 20)$ (`tilt_supply_fails`, from
`tilt_violates`). So no certificate for these letters, this read and
this $c$ that accepts the word has $(-47, 20)$ reachable at its start
node (`tilt_no_certificate`), and no single storage exists for
$X_0 = \{(-47, 20)\}$ (`tilt_no_state_storage`). Every supply vanishes
at $0$, so `zero_certificate` gives a certificate that accepts every
word and whose start node has the single reachable state $0$, while by
`no_univ_certificate` no certificate that accepts the word has every
state reachable at its start node.

By `reentrant_no_certificate`, the node type `N` does not suffice in
general. The edges on `Bool` form a loop at the start node labelled
`axisLine` and an edge labelled `tiltLine` to the accepting node. For
$g = (4, -3)$, $c = 0$ and $X_0 = \{(3, 4)\}$ the supply bound holds
(`reentrant_bound`), but no certificate on `Bool` accepts the same words
with $(3, 4)$ reachable at its start node. `reentrant_certificate` gives
one on `Option Bool`. `dead_value_step_fails` gives an edge into a node
from which no word is accepted along which $V$ breaks the step
inequality, and `dead_start_value_exceeds` a start node from which no
word is accepted where $V$ exceeds $c\lambda^2$ for $c = -1$ and
$\lambda = 1$. By `read_bound_needs_nonneg`, the two sides of
`read_bound_iff` differ in an example with $c = -1$.

From `proofs/`, run

```sh
lake build Max.Remeshing.RemeshingProjectionStorageCompleteControls
```

The controls import the main module.

#### Palindromes, firm blocks and loss balance

`Max.Remeshing.RemeshingProjectionPalindrome` works with words of orthogonal
projectors in a real inner product space. A word $l$ with
$l^{\mathrm{rev}} = l$ is a palindrome. For its word map $W$,
`palindrome_symmetric` gives $\langle Wx, y\rangle = \langle x, Wy\rangle$,
`palindrome_firm` gives $\|Wx\|^2 \le \langle x, Wx\rangle$ for every $x$,
and `palindrome_read_le` gives
$|\langle g, Wx - x\rangle| \le \|g\|\sqrt{2L(x)}$ for every read $g$,
where $L$ is the loss. The words $u\,u^{\mathrm{rev}}$ and
$u\,p\,u^{\mathrm{rev}}$ are palindromes
(`append_reverse_palindrome`, `append_singleton_reverse_palindrome`), so
is $u\,l\,u^{\mathrm{rev}}$ for a palindrome $l$ (`nest_palindrome`), and
so is `repeatBlock l n` (`repeatBlock_palindrome`). For a palindrome $l$
and a projector $p_0$ with $p_0x = x$, `closed_palindrome_firm` and
`closed_palindrome_read_le` give the same two bounds for the closed word
$l\,p_0$ at $x$; the effective retrace of
`Max.RemeshingProjectionCycle.retrace` has this shape.

`FirmBlocks ws x` says that each word of the list `ws`, applied in turn
from $x$, is firmly nonexpansive at its own input. Then, with $b$ the
number of words and $W$ the word map of their concatenation,
`blocks_displacement_le` gives $\|Wx - x\| \le \sqrt{b}\sqrt{2L(x)}$,
`blocks_read_le` gives
$|\langle g, Wx - x\rangle| \le \sqrt{b}\,\|g\|\sqrt{2L(x)}$, and if $x$
and $Wx$ lie in a subspace $K$ with an orthogonal projection $P_K$,
`blocks_read_le_of_mem` gives the same bound with $\|P_Kg\|$ in place of
$\|g\|$. Palindromes satisfy `FirmBlocks` at every input
(`firmBlocks_of_palindromes`, `palindromes_read_le_of_mem`).

The controls use `planeXZ`, `planeXY` and `planeDiag`, the projectors of
$\mathbb{R}^3$ onto the planes $y = 0$, $z = 0$ and $x = y$. In
`base_needed`, the palindrome `[planeXZ, planeXZ]` followed by
`planeDiag` sends $x = (1, -1, 0)$, which `planeDiag` sends to $0$, to
$(1/2, 1/2, 0)$; the word is not firmly nonexpansive at $x$, and the read
$g = (-1/2, 3/2, 0)$ breaks the bound with constant one, also in the form
of `blocks_read_le` with one block. So $p_0x = x$ cannot be dropped from
`closed_palindrome_firm` and `closed_palindrome_read_le`, nor `FirmBlocks`
from `blocks_read_le`. In `two_palindromes_fail`, the palindromes
`blockOne = [planeXY, planeXZ, planeXY]` and
`blockTwo = [planeXY, planeDiag, planeXY]` satisfy `FirmBlocks` at the same
$x$, which lies in the plane $K$ given by $z = 0$; their concatenation
sends $x$ to $(1/2, 1/2, 0)$ in $K$, and the read $g$ above, which lies in
$K$, has $\|P_Kg\|\sqrt{2L(x)} < |\langle g, Wx - x\rangle|$. So the factor
$\sqrt{b}$ of `blocks_read_le_of_mem` cannot be replaced by $1$ at $b = 2$,
and two different palindromes need not concatenate to a word with the
bound of constant one.

`Max.Remeshing.RemeshingProjectionLossBalance` takes linear maps $A_k$ on one real
inner product space, their composition $T = A_{n-1}\cdots A_0$
(`mapProduct`), step sizes $h_k$ and constants $L$ and $\kappa$. If
$\kappa > 0$ and, for every $k < n$, $h_k \ge 0$,
$\|A_k y - y\| \le L h_k \|y\|$ and
$\|A_k y\|^2 \le (1 - \kappa h_k)\|y\|^2$ for every $y$, then
`loss_balance` gives
$\|x - Tx\| \le (2L/\kappa)(\|x\| - \|Tx\|)$ and `loss_balance_read` gives
$\langle g, x - Tx\rangle^2 \le
(2L/\kappa)^2\|g\|^2(\|x\|^2 - \|Tx\|^2)$, for every $x$ and $g$ and every
$n$. No bound $\kappa h_k \le 1$ is assumed. `step_balance` is the case
of one step, and `mapProduct_norm_le` gives $\|Tx\| \le \|x\|$ from
$\kappa \ge 0$, $h_k \ge 0$ and the loss hypothesis. Each hypothesis is
pinned on $\mathbb{R}$ by one step $A_0 y = cy$ (`scale c`):
`displacement_needed` ($c = -3/5$, $h_0 = 1$, $L = 1$,
$\kappa = 16/25$), `drop_needed` ($c = -1$, $h_0 = 1$, $L = 2$,
$\kappa = 1$), `size_needed` ($c = 1/2$, $h_0 = -1$, $L = -1$,
$\kappa = 1$) and `kappa_needed` ($c = 1/2$, $h_0 = 1$, $L = 1/2$,
$\kappa = 0$, where $2L/\kappa = 0$ in Lean) each prove every other
hypothesis, refute the named one, and refute the conclusion at $x = 1$.
In `constant_one_not_implied` ($c = -1/2$, $h_0 = 1$, $L = 3/2$,
$\kappa = 3/4$) every hypothesis holds, and at $x = 1$ the read $g = 3/2$
has $\|g\|^2(\|x\|^2 - \|Tx\|^2) = 27/16$ and
$\langle g, x - Tx\rangle^2 = 81/16$, so the hypotheses do not give the
bound with constant one.

`Max.Contact.BridgeKernelControls` uses the space `Model` of
`Max.Geometry.DiamondStripModelFields`. `bridgeTail r n = field r n 0` is the class
of $w \mapsto 1_{w \ge r}\,n$, and for $r, s \in [-1, 1]$
`inner_bridgeTail` gives
$\langle \mathrm{bridgeTail}_r n, \mathrm{bridgeTail}_s n'\rangle =
n^\top M(\max(r, s))\,n'$ with $M(r) = (1 - r)I$ (`bridgeMoment`). By
`bridgeMoment_antitone`, $M(s) - M(t)$ is positive semidefinite for
$s \le t$, and `bridgeMoment_neg_one_inverse` gives
$M(-1)\,(I/2) = I$. With the column $N_a = (1, 4a, 0, 0)$
(`bridgeColumn`, never zero by `bridgeColumn_ne_zero`), `bridgeField a` is
$\mathrm{bridgeTail}_a N_a - \mathrm{bridgeTail}_{-1}((I/2) M(a) N_a)$.
For $a \in [-1, 1]$ it is orthogonal to the span `bridgeCommon` of the
four fields $\mathrm{bridgeTail}_{-1} e_k$
(`bridgeField_mem_orthogonal`), and for $s, t \in [-1, 1]$
`inner_bridgeField` and `bridge_form` give
$\langle \mathrm{bridgeField}_s, \mathrm{bridgeField}_t\rangle =
N_s^\top(M(\max(s, t)) - M(s)\,(I/2)\,M(t))\,N_t$. `bridgeMesh a`
projects onto `bridgeCommon` plus the span of `bridgeField a`. The word
`bridgeWord` has targets `bridgeMesh` at $0$, $1/2$ and $-1/2$, and
`bridge_return` gives $Wb = -b/75$ for its word map $W$ and
$b = \mathrm{bridgeField}_{-1/2}$.
By `bridge_constant_one_fails`, every read $g$ whose projection $x$ onto
the span of $b$ is nonzero has
`bridgeMesh (-1/2)` $x = x$ and
$\|x\|\sqrt{2L(x)} < |\langle g, Wx - x\rangle|$, the bound of
`closed_read_le` reversed. So a cross Gram of this bridge form, with $M$
decreasing in the positive semidefinite order and an affine column, does
not by itself give the bound with constant one.

From `proofs/`, run

```sh
lake build Max.Remeshing.RemeshingProjectionPalindrome \
    Max.Remeshing.RemeshingProjectionLossBalance Max.Contact.BridgeKernelControls
```

#### Contraction, segment and finite-family bounds

`Max.Remeshing.RemeshingProjectionContraction` works with a word $w$ of orthogonal
projectors in a real inner product space, its word map $W$ and its loss
$L$. If $q < 1$ and $\|Wx\| \le q\|x\|$, `read_sq_le_of_contraction`
gives
$\langle g, Wx - x\rangle^2 \le \frac{1+q}{1-q}\|g\|^2\,2L(x)$ for every
read $g$; no sign of $q$ is assumed. `read_sq_le_of_contraction_fixed`
replaces $\|g\|$ by $\|g - z\|$ for every $z$ that each letter fixes.

`read_sq_le_segment`: if $c \ge 0$, $0 \le t \le 1$ and the vectors $a$,
$b$ satisfy $\langle g, a - x\rangle^2 \le c(\|x\|^2 - \|a\|^2)$ and the
same with $b$, then so does $ta + (1-t)b$. By `read_convexOn` the map
$v \mapsto \langle g, v - x\rangle^2 + c\|v\|^2$ is convex for
$c \ge 0$, and `read_sq_le_convex` gives the finite form: for weights
$w_i \ge 0$ on a finset with $\sum_i w_i = 1$, if every $a_i$ satisfies
the bound, so does $\sum_i w_i a_i$. `read_sq_le_convex_maps` states it
for maps $T_i$ that each satisfy the bound at $x$, with no linearity, and
`read_sq_le_convex_words` for word maps with $2L$ on the right.

If $q(p(q(px))) = \theta\,q(px)$ for one real $\theta$,
`alternation_collapse_apply` gives
$W_k x = \theta^k q(px)$ for the word map $W_k$ of
`alternation p q (2 * k + 2)`, and `alternation_even_of_collapse` gives
the bound with constant $c$ for every such alternation at $x$ from
$\langle g, x\rangle^2 \le c\|x\|^2$ and the bound for the word $[p, q]$.
No bound on $\theta$ and no sign of $c$ is assumed.

In `Max.Remeshing.RemeshingProjectionContractionControls`, `lines_attain` takes
the projections of the plane onto the lines through $(1, 0)$, $(3, 4)$
and $(-3, 4)$: the word through the last two and back to the first sends
$x = (1, 0)$ to $(-63/625)\,x$, and for $g = x$ the squared read equals
the bound of `read_sq_le_of_contraction` with $q = 63/625$, so the
constant is attained; it is $344/281 > 1$. `segment_needs_nonneg` and
`convex_needs_nonneg` take $c = -1$, $g = 0$, $x = (1, 0)$ and the
vectors $(0, 1)$, $(0, -1)$ with equal weights: the endpoint bounds hold
and the conclusion fails. `convex_needs_weights` takes $c = 1$ and the
weights $2$, $-1$: both vectors satisfy the bound and $(0, 3)$ does not.

`Max.Remeshing.RemeshingProjectionFiniteGain` takes letters $P_i$, maps $E_A$ for
finsets $A$ of letters, and $b \in \mathbb{R}$. `MeetRegular P E b` asks
that $P_i E_A z = E_A z$ for $i \in A$ and that
$\|x - E_A x\| \le bm$ whenever $m \ge 0$ and $\|x - P_ix\| \le m$ for
every $i \in A$. It forces $E_\emptyset x = x$, $b \ge 0$, and, if
$b < 1$, $P_i x = x$ for all $i$ and $x$. With
$h_0 = 0$ and $h_{j+1} = b(2h_j + 1)$ (`firstVisit`), `dist_meet_le`
gives $\|x - E_J x\| \le h_{|J|}\sqrt{2L(x)}$ for every word $w$ with
support $J$ and every $x$; repeated letters cost nothing.
`read_sq_le_of_regular` gives
$\langle g, Wx - x\rangle^2 \le 4h_{|J|}^2\|g - E_J g\|^2\,2L(x)$, and
`closed_read_sq_le_of_regular` replaces $g - E_J g$ by $P_a g - E_J g$
when $P_a$ fixes $x$ and $Wx$. For a finite index type,
`finite_read_sq_le` and `finite_closed_read_sq_le` give these bounds with
$h_n$, $n$ the number of letters, for every word of any length and
order. By `firstVisit_ge`, $h_{j+1} \ge b(2b)^j$ for $b \ge 1$, so the
constant is exponential in $n$; Lean proves no lower bound on the read
of that size, and does not check that $E_A$ is an orthogonal projection.

In `Max.Remeshing.RemeshingProjectionFiniteGainControls`, the letters project the
plane onto the lines through $(10, 1)$ and $(10, -1)$, and $E_A$ is the
identity, one projection or zero. `twoLines_regular_iff`: regularity
holds exactly when $b \ge 0$ and $b^2 \ge 101$. `twoLines_dist_fails`:
for $b = 1$, the word $[0, 1]$ at $(1, 0)$ has $2L = 50201/1030301$,
$h_2 = 3$, and the conclusion of `dist_meet_le` fails. `shrink_reg`,
`shrink_not_fix` and `shrink_dist_fails`: maps that move $y$ a tenth of
the way to a line satisfy the second condition with $b = 1/10$ but not
the first, and the conclusion of `dist_meet_le` fails at $(10, 3)$.
`id_read_fails`: with one line and $E_A = \mathrm{id}$, the second
condition holds, the first fails, and the read bound fails. With the
planes $z = 0$, $y = 0$, $x = y$ of $\mathbb{R}^3$, where each pair
shares a nonzero vector and only $0$ lies in all three
(`planes_meets`), `planes_regular` proves `MeetRegular` with $b = 3$,
and `planes_read_sq_le` gives
$\langle g, Wx - x\rangle^2 \le 66564\,\|g - E_J g\|^2\,2L(x)$ for every
word, read and input.

From `proofs/`, run

```sh
lake build Max.Remeshing.RemeshingProjectionContractionControls \
    Max.Remeshing.RemeshingProjectionFiniteGainControls
```

#### Gram order certificates

`Max.Remeshing.RemeshingProjectionGramOrder` works with a set $S \subseteq \mathbb{R}$
of parameters, a projector $P_s$ for every parameter $s$, fields $b_{s,i}$
indexed by one finite type, a matrix function $G$, frames given by
coefficient vectors $F_{s,i}$, and a comparison field with coefficients
$k_s$, in a real inner product space. `Realizes S b G` says that
$\langle b_{s,i}, b_{t,j}\rangle = G_{s,t,ij}$ for all $s \le t$ in $S$ and
all $i, j$. `OrthogonalFrames S G F` says that
$F_{s,i}^\top G_{s,s} F_{s,i'} = 0$ for every $s \in S$ and all $i \ne i'$.
`PositiveFrames S G F` says that $F_{s,i}^\top G_{s,s} F_{s,i} > 0$ for
every $s \in S$ and every $i$. `Fixes S P b` says that $P_t$ fixes every
$b_{t,j}$ for every $t \in S$. `Into S P b` says that $P_t$ sends every
$b_{s,j}$ into the span of $b_t$ for all $s, t \in S$. `CrossNonneg S G F`
says that $F_{s,i}^\top G_{s,t} F_{t,j} \ge 0$ for all $s < t$ in $S$ and
all $i, j$. `Rise S G F k` says that
$F_{t,i}^\top (G_{t,t} k_t - G_{s,t}^\top k_s) \ge 0$ for all $s < t$ in $S$
and every $i$. `Fall S G F k` says that
$F_{s,i}^\top (G_{s,s} k_s - G_{s,t} k_t) \ge 0$ for all $s < t$ in $S$ and
every $i$. `Visits S P τ w` says that for every $n$ below the length of the
word $w$, $\tau_{n+1} \in S$ and target $n$ of $w$ is $P_{\tau_{n+1}}$. None
of these predicates, and no hypothesis of the closed-read theorems below,
consults $G_{s,t}$ for $t < s$; the helper `reversed_step` assumes
$G_{t,s} = G_{s,t}^\top$ separately.

Let $W$ be the word map of $w$, $L$ its loss, $m$ its length, and
$q_a = \sum_j k_{a,j} b_{a,j}$. `closed_read_le_of_gram` assumes `Realizes`,
`OrthogonalFrames`, `PositiveFrames`, `Fixes`, `Into`, `CrossNonneg`, `Rise`
and `Fall` on $S$, `Visits S P τ w`, $\tau_m = a$,
$\langle g, b_{a,j}\rangle = c\,(G_{a,a} k_a)_j$ for every $j$, and $x$ in
the span of $b_a$. It gives
$|\langle g, Wx - x\rangle| \le |c|\,\|q_a\|\sqrt{2L(x)}$. Under the same
hypotheses, `closed_read_le_of_gram_projection` gives the bound with the
norm of the orthogonal projection of $g$ onto the span of $b_a$ in place of
$|c|\,\|q_a\|$. For $a \in S$ and `Realizes S b G`, `norm_field_sq` gives
$\|q_a\|^2 = k_a^\top G_{a,a} k_a$, and if also
$\langle g, b_{a,j}\rangle = c\,(G_{a,a} k_a)_j$ for every $j$,
`starProjection_eq` shows that this projection is $c\,q_a$, so the two
constants agree for $a \in S$. For the empty word, where $a \in S$ need not
hold, both bounds are trivial. The theorem has
no periodicity hypothesis: the weights of the underlying order certificate
are read off $k$ at the visited parameters, so $\tau_m = a$ makes them
periodic. The proof applies `closed_read_le_of_orthogonal`, stated for
fields $e_{s,i}$ and $r_s$ of the space. It assumes that for every $s \in S$
the fields $e_{s,i}$ are nonzero and pairwise orthogonal for distinct $i$
and $r_s$ lies in their span, that for all $s, t \in S$ the projector $P_t$
fixes every $e_{t,i}$ and sends every $e_{s,j}$ into the span of $e_t$, that
$\langle e_{s,i}, e_{t,j}\rangle$, $\langle e_{t,i}, r_t - r_s\rangle$ and
$\langle e_{s,i}, r_s - r_t\rangle$ are nonnegative for all $s < t$ in $S$
and all $i, j$, `Visits S P τ w`, $\tau_m = a$,
$\langle g, e_{a,i}\rangle = c\,\langle r_a, e_{a,i}\rangle$ for every $i$,
and $x$ in the span of $e_a$. It gives
$|\langle g, Wx - x\rangle| \le |c|\,\|r_a\|\sqrt{2L(x)}$.

`CrossNonneg`, `Rise` and `Fall` are assumed only for $s < t$, and
`Realizes` only for $s \le t$, so facts proved for $s \le t$ discharge them.
If $G_{t,s} = G_{s,t}^\top$, `reversed_step` shows that the forward and
backward comparisons for the pair $(t, s)$, written as in `Rise` and `Fall`,
are the `Fall` and `Rise` expressions for $(s, t)$, and that the cross
entries for $(t, s)$ are those for $(s, t)$ transposed. Under
`Realizes S b G`, `realizes_swap` gives the symmetry of $G_{a,a}$ for every
$a \in S$ and $\langle b_{t,i}, b_{s,j}\rangle = G_{s,t,ji}$ for all
$s \le t$ in $S$. For frames indexed by `Fin 2`, `orthogonalFrames_of_two`
gives `OrthogonalFrames S G F` from `Realizes S b G` and
$F_{s,0}^\top G_{s,s} F_{s,1} = 0$ for every $s \in S$.

For $0 \le \theta \le 1$, `rise_convex` and `fall_convex` give `Rise` and
`Fall` for $(1 - \theta) h + \theta h'$ from `Rise` and `Fall` for $h$ and
for $h'$. `closed_read_le_of_two_fields` assumes $0 \le \theta \le 1$, the
hypotheses of `closed_read_le_of_gram` with `Rise` and `Fall` for $h$ and
for $h'$ in place of those for $k$, and the read condition for
$k = (1 - \theta) h + \theta h'$, and gives the bound of
`closed_read_le_of_gram` for that $k$.

`into_of_commuting` gives `Into S P b` from a projector $Q$ that commutes
with every $P_t$ for $t \in S$ and fixes every $b_{s,j}$ for $s \in S$, such
that every field fixed by both $P_t$ and $Q$ lies in the span of $b_t$ for
every $t \in S$. `closed_read_le_of_gram_commuting` assumes the hypotheses
of `closed_read_le_of_gram` except the input condition, a projector $Q$ that
commutes with every $P_t$ for $t \in S$ with $Qg = g$ such that every field
fixed by both $P_a$ and $Q$ lies in the span of $b_a$, and $P_a x = x$. It
gives the bound of `closed_read_le_of_gram`.

`Max.Remeshing.RemeshingProjectionGramOrderControls` uses the space and fixtures of
`Max.Remeshing.RemeshingProjectionOrderControls`, with $e_0, e_1, e_2$ for `axis 0`,
`axis 1`, `axis 2`. `gramOf b` is the Gram function
$G_{s,t,ij} = \langle b_{s,i}, b_{t,j}\rangle$, which satisfies `Realizes`
on every set, `unitFrames` gives the standard coefficient vectors, and
`Certificate` is the conjunction of `Realizes`, `OrthogonalFrames`,
`PositiveFrames`, `Fixes`, `Into`, `CrossNonneg`, `Rise` and `Fall`. The
line fixture puts the lines through $e_0$, $u = (3/5, 4/5, 0)$ and $e_1$ at
the parameters $0$, $1$, $2$, with the frames `rays` and the projectors
`lines`, and `lines_certificate` gives `Certificate` on $\{0, 1, 2\}$ with
the constant field $1$.

In `lines_attained`, `Certificate` holds on $\{0, 1, 2\}$ with the field
$1$, the word $[P_1, P_2, P_0]$ satisfies `Visits` for the path $0, 1, 2, 0$
(`loop 1 2`) and ends at $0$, the read $e_0$ satisfies the read condition
with $c = 1$, and $e_0$ lies in the span of $b_0$. At the input $e_0$ the
absolute signed read equals the bound of `closed_read_le_of_gram` with
$c = 1$.

In `open_word_fails`, `Certificate`, the read condition with $c = 1$ for the
read $e_0$, and the input condition for $e_0$ hold as in `lines_attained`,
and the word $[P_1, P_2]$ satisfies `Visits` for `loop 1 2` but ends at the
parameter $2$, not at $0$. At the input $e_0$ the bound fails for this
fixture.

In `input_needed`, `Certificate` and the read condition with $c = 1$ for the
read $e_0$ hold as in `lines_attained`, and the word $[P_2, P_1, P_0]$
satisfies `Visits` for the path $0, 2, 1, 0$ (`loop 2 1`) and ends at $0$.
The input $-e_0 + \frac12 e_1$ does not lie in the span of $e_0$, and the
bound fails for this fixture.

The plane fixture uses `word a b`, which projects onto the spans of
$(e_2, e_1)$, $(u, e_2)$ with $u = a e_0 + b e_1$, and $(e_0, e_1)$. These
are the projectors `planes 1 2 a b` at the parameters $1$, $2$, $0$ for the
frames `frames 1 2 a b`. For $a^2 + b^2 = 1$, `planes_common` gives
`Realizes`, `OrthogonalFrames` and `PositiveFrames` for `unitFrames`,
`Fixes` and `Into` on every parameter set.

In `cross_needed`, with $(a, b) = (-3/5, 4/5)$, `unitFrames` and the
constant field $(1, 1)$ on $\{0, 1, 2\}$, every hypothesis of
`closed_read_le_of_gram` holds for the word `word a b`, the path `loop 1 2`,
and the read and input $e_0 + e_1$ with $c = 1$, except `CrossNonneg`. The
bound fails for this fixture.

In `positive_needed`, with $(a, b) = (-3/5, 4/5)$, the constant field
$(1, 1)$ on $\{0, 1, 2\}$, and the frames `zeroFrames`, which are
`unitFrames` except for the frame $((0, 0), (0, 1))$ at $2$, every
hypothesis of `closed_read_le_of_gram` holds for the same word, path, read
and input except `PositiveFrames`. The bound fails for this fixture.

In `orthogonal_needed`, the data are those of `positive_needed` with the
frames `doubleFrames`, whose frame at $2$ is $((0, 1), (0, 1))$. Every
hypothesis of `closed_read_le_of_gram` holds except `OrthogonalFrames`, and
the bound fails for this fixture.

In `realizes_needed`, the data are those of `cross_needed` with the identity
matrix in place of the Gram function. Every hypothesis of
`closed_read_le_of_gram` holds except `Realizes`, and the bound fails for
this fixture.

In `rise_needed`, with $(a, b) = (3/5, 4/5)$, `unitFrames` and the field
$(4, 1)$, $(1, 1)$, $(1, 1)$ at the parameters $0$, $1$, $2$
(`forwardField 1 2`) on $\{0, 1, 2\}$, every hypothesis of
`closed_read_le_of_gram` holds for the word `word a b`, the path `loop 1 2`,
the read $4e_0 + e_1$ with $c = 1$ and the input $e_0 - e_1$, except `Rise`.
The bound fails for this fixture.

In `fall_needed`, the data of `rise_needed` are placed at the parameters
$-1$ and $-2$ instead of $1$ and $2$, on $\{-2, -1, 0\}$ with the path
`loop (-1) (-2)`. Every hypothesis of `closed_read_le_of_gram` holds except
`Fall`, and the bound fails for this fixture.

In `read_needed`, with $(a, b) = (3/5, 4/5)$, `unitFrames` and the field
$(3/5, 4/5)$, $(1, 4/5)$, $(1, 1)$ at the parameters $0$, $1$, $2$
(`weightField`), `Certificate` holds on $\{0, 1, 2\}$, the word `word a b`
satisfies `Visits` for `loop 1 2` and ends at $0$, and the input
$3e_0 - 4e_1$ lies in the span of $b_0$. No real $c$ gives
$\langle e_0, b_{0,j}\rangle = c\,(G_{0,0} k_0)_j$ for every $j$, the read
$e_0$ lies in the span of $b_0$, and the bound with the norm of the
orthogonal projection of $e_0$ onto that span as constant fails for this
fixture.

`periodic_needed` concerns `closed_read_le_of_order`. For
`word (3/5) (4/5)`, the frames `chain (3/5) (4/5)` and the steps
`steps (3/5) (4/5)`, with the weights $(4, 1)$, $(1, 1)$, $(1, 1)$ at the
indices $0$, $1$, $2$ and $(3/5, 4/5)$ from index $3$ on (`openWeight`), the
first frame is orthonormal, the frame at the word length is the first, every
step sends member $j$ of its frame to the combination of the next frame with
coefficients $A_{k,ij}$, and every step has nonnegative entries and
satisfies both stepwise inequalities. The read $4e_0 + e_1$ has inner
product $p_{0,j}$ with member $j$ of the first frame and the input
$e_0 - e_1$ lies in its span, while the weights at the word length differ
from those at $0$. The bound of `closed_read_le_of_order` fails for this
fixture.

In `path_needed`, with $(a, b) = (-3/5, 4/5)$, `unitFrames` and the constant
field $(1, 1)$, `Certificate` holds on the interval $[0, 1]$, target $n$ of
`word a b` is the projector at `loop 1 2` $(n + 1)$, the word ends at $0$,
and the read and input $e_0 + e_1$ satisfy the read condition with $c = 1$
and the input condition. The word visits the parameter $2$, which is outside
$[0, 1]$, so `Visits` fails, and the bound fails for this fixture.

In `fixes_needed`, the fields at every parameter of $\{0, 1, 2\}$ are
$e_0, e_1, e_2$, with `unitFrames`, the constant field $(1, 1, 0)$, and the
projectors `planes 1 2 (-3/5) (4/5)`. Every hypothesis of
`closed_read_le_of_gram` holds for the word `word (-3/5) (4/5)`, the path
`loop 1 2`, and the read and input $e_0 + e_1$ with $c = 1$, except `Fixes`,
and the bound fails for this fixture.

In `into_needed`, the one-member frames `tilted` have the fields
$e_0 + e_1$, $e_2$, $e_2$ at the parameters $0$, $1$, $2$, with
`unitFrames`, the constant field $1$, and the projectors
`planes 1 2 (-3/5) (4/5)`. Every hypothesis of `closed_read_le_of_gram`
holds for the same word, path, read and input except `Into`, and the bound
fails for this fixture.

In `varying_weight_fails`, on $\{0, 1\}$ with $G_{s,t} = 1$ and `unitFrames`
on `Fin 1`, the constant fields $1$ and $0$ satisfy `Rise` and `Fall`, while
the field $(1 - \theta_s) \cdot 1 + \theta_s \cdot 0$ with $\theta_0 = 0$
and $\theta_s = 1$ for $s \ne 0$ fails `Rise`.

In one run on the development machine, each module built alone after its
dependencies, `Max.Remeshing.RemeshingProjectionGramOrder` took about 5 s and 3.0 GB
of resident memory and `Max.Remeshing.RemeshingProjectionGramOrderControls` about 16 s
and 3.2 GB.

From `proofs/`, run

```sh
lake build Max.Remeshing.RemeshingProjectionGramOrder \
    Max.Remeshing.RemeshingProjectionGramOrderControls
```

#### Simplex Bernstein certificates

`Max.Remeshing.SimplexBernstein` stores a polynomial in two variables as rows of
exact rational coefficients, entry $b$ of row $a$ being the coefficient of
$x^a z^b$, and `eval` evaluates it at real points. `InTriangle x z` is the
closed triangle $x \ge 0$, $z \ge 0$, $x + z \le 1$. For a table $T$,
`form n T x z y` is $\sum_{i,j} T_{ij}\,x^i z^j y^{n-i-j}$ with exponents
truncated at zero. `simplexPow d` is the table of $(x + z + y)^d$, and by
`entry_simplexPow` its entry $(i, j)$ is $\binom{d}{i+j}\binom{i+j}{i}$. By
`sum_basis` the functions $\binom{d}{i+j}\binom{i+j}{i}\,x^i z^j y^{d-i-j}$
with $i + j \le d$ sum to $(x + z + y)^d$ for all real $x$, $z$, $y$.
`homogenize d N` is computed by additions and by multiplications with
entries of these tables, and by `form_homogenize` its form equals $N(x, z)$
at every point with $x + z + y = 1$, for every $d$.

`bernstein d P` clears the denominators of $P$ to $N/D$ with $D > 0$ and
lists $F_{ij}/(D\binom{d}{i+j}\binom{i+j}{i})$ for $i + j \le d$, where
$F$ is `homogenize d N`; it does not check the degree of $P$. `Fits d P`
says that row $a$ of $P$ has at most $d + 1 - a$ entries and that $P$ has
at most $d + 1$ rows. Under
`Fits d P`, at every point with $x + z + y = 1$, `eval_eq_bernstein`
expands $P(x, z)$ in the functions above with these coefficients. Under
`Fits d P`, `le_eval_of_bernstein` shows that if every entry of
`bernstein d P` is at least $m$, then $P \ge m$ on the closed triangle.

`certify d P m` is `true` when every entry of the integer table
$m_{\mathrm{den}}F - m_{\mathrm{num}}D\,S$ is nonnegative, where $S$ is
`simplexPow d`, including the entries with $i + j > d$. For every $d$,
`le_eval_of_certify` turns `certify d P m = true` into $P \ge m$ on the
closed triangle, with no degree hypothesis. `certifyAffine d e L1 L2 P m`
is `true` when $e > 0$, `Fits d P` holds, and the same test passes for the
exact integer substitution of the forms
$\ell_k(x, z) = (L_{k,0} + L_{k,1}x + L_{k,2}z)/e$, $k = 1, 2$. Then
`le_eval_affine_of_certify` gives $P(\ell_1(x, z), \ell_2(x, z)) \ge m$ on
the closed triangle. For $e > 0$ and `Fits d P`,
`le_eval_affine_of_bernstein` gives the same from a lower bound $m$ on
every entry of `bernsteinAffine d e L1 L2 P`, the table formed in the same
way from the substituted data, which itself checks neither $e > 0$ nor
`Fits d P`. If `certifyAffine d 4 (0, 1, 0) (0, 1, 1) P m` is `true`, which
uses the forms of $s = x/4$, $t = (x + z)/4$, then `le_eval_param` gives
$P(s, t) \ge m$ on $0 \le s \le t \le 1/4$. If
`certifyAffine d 4 (-1, 2, 0) (-1, 2, 2) P m` is `true`, which uses the
forms of $s = -1/4 + x/2$, $t = -1/4 + (x + z)/2$, then `le_eval_signed`
gives it on $-1/4 \le s \le t \le 1/4$. Under `Fits d P`,
`le_eval_param_of_bernstein` and `le_eval_signed_of_bernstein` give the
same conclusions from a lower bound on every entry of the table. If
`certify d (ofUnivariate p) m` is `true`, `le_rowEval_of_certify` gives
$p \ge m$ on $[0, 1]$.

In `Max.Remeshing.SimplexBernsteinControls`, `steep` is $1 - 3x^2$. By
`steep_bernstein_one` the table `bernstein 1 steep` has only the entries
$1$, while by `steep_eval` the polynomial is $-2$ at $(1, 0)$.
`Fits 1 steep` fails and `certify 1 steep 0` is `false`, so
`le_eval_of_bernstein` needs its hypothesis `Fits d P`. With $e = 2$ and the
forms of $x$ and $z$, `steep_bernsteinAffine_one` gives the same table for
`bernsteinAffine 1 2 (0, 2, 0) (0, 0, 2) steep`, `steep_affine_eval` gives
the value $-2$ of the substituted polynomial at $(1, 0)$, and
`certifyAffine` with the bound $0$ is `false`.

`cubeSum` is $1 - 3x + 3x^2 = x^3 + (1 - x)^3$, read as data in $x$ alone
through `ofUnivariate`, and `hypotenuse` is $1 - x - z + x^2 - xz + z^2$.
The first is at least $1/4$ on the real line and the second is at least
$1/4$ on the closed triangle. For each, `bernstein 2` has the entry
$-1/2$, the least entry of `bernstein d` is $0$ for $d = 3$ and $d = 4$
and $1/10$ for $d = 5$, and `certify 5` accepts the bound $1/10$.

`edgeZero` is $z((2x - 1)^2 + z)$, which is nonnegative on the closed
triangle and vanishes on the edge $z = 0$. `edgeZero_certify` shows that
`certify d edgeZero 0` is `false` for every $d$, and `edgeZero_bernstein`
that `bernstein d edgeZero` has a negative entry for every $d \ge 3$. By
`certify_false_of_zero`, `certify d P m` is `false` for every $d$ and
every $m > 0$ when $P$ vanishes at a point of the closed triangle.

The last controls use three literal polynomials in $(s, t)$, defined in
the module docstring by a construction on the diamond; Lean checks the
literal data and not the construction. `cross22` has degree $20$.
`cross22_pos` shows that it is at least $10444733/77309411328$ at every
point of $0 \le s \le t \le 1/4$. By `cross22_least` this bound is the
least entry of `bernsteinAffine 20 4 (0, 1, 0) (0, 1, 1) cross22`, and by
`cross22_attained` it is the value at $(0, 1/4)$.

`cross12` has degree $13$. `cross12_pos` shows that it is at least
$15837919/274877906944$ at every point of $0 \le s \le t \le 1/4$; by
`cross12_least` and `cross12_attained` the bound is the least entry of the
corresponding table in degree $13$ and the value at $(1/4, 1/4)$.
`cross12Undivided_eq` shows that `cross12Undivided` equals $t - s$ times
`cross12` at every real point, and `cross12Undivided_ge` that it is at
least $15837919/274877906944\,(t - s)$ at every point of the same
triangle.

`cross12Undivided_certify_zero` shows that
`certifyAffine 14 4 (0, 1, 0) (0, 1, 1) cross12Undivided 0` is `true`.
Since `cross12Undivided` vanishes at $s = t$,
`cross12Undivided_not_positive` shows that the same check with the degree
$d$ in place of $14$ and a bound $m > 0$ in place of $0$ is `false` for
every $d$ and every $m > 0$.

In one run on the development machine, each module built alone after its
dependencies, `Max.Remeshing.SimplexBernstein` took about 5 s and 1.8 GB of resident
memory and `Max.Remeshing.SimplexBernsteinControls` about 8 s and 2.7 GB.

From `proofs/`, run

```sh
lake build Max.Remeshing.SimplexBernstein Max.Remeshing.SimplexBernsteinControls
```

#### Factor and weighted-squares leaves

`Max.Remeshing.SimplexBernsteinLeaves` adds two checks that establish the sign of a
polynomial in two variables through an exact identity before any
coefficient test. Data, `eval`, `InTriangle`, `affine`, `certify` and
`certifyAffine` are those of `Max.Remeshing.SimplexBernstein`. A chart is the data
$e$, $L_1$, $L_2$ of `certifyAffine`, and a statement on the chart holds at
every point $(\ell_1(x, z), \ell_2(x, z))$ with $(x, z)$ in the closed
triangle, for every integer $e$ and all forms $L_1$, $L_2$. `mulData P Q`
is the data of the product, and `cleared P` lists the integer numerators
of $P$ over `denLcm P`. Both identity checks compare cleared integer data.

`factorId P G Q` is `zeroTable P` when $G$ or $Q$ has only zero entries,
`false` when only $P$ has, and otherwise `true` when every entry of
$D_G D_Q P' - D_P\,G'Q'$ is zero, where $X'$ is `cleared X` and $D_X$ is
`denLcm X`; when it is `true`, $P = GQ$ at every real point
(`eval_eq_of_factorId`).
`factorLeaf dG dQ e L1 L2 P G Q m` tests, in this order and stopping at
the first failure, $e > 0$, `Fits dG G`, `Fits dQ Q` and `factorId P G Q`,
and then, unless $G$ has only zero entries, `certifyAffine dG e L1 L2 G 0`
and `certifyAffine dQ e L1 L2 Q m`. It is `true` when all tests made pass;
a zero table $G$ therefore passes without either certificate, and then
$P = 0$ at every real point. For every $d_G$, $d_Q$ and rational $m$,
`factorLeaf_le` then gives $G \ge 0$ and $mG \le P$ at every point of the
closed chart image, `factorLeaf_nonneg` gives $P \ge 0$ there when
$m \ge 0$, and `factorLeaf_eq_zero` gives $P = 0$ at every real point
where $G = 0$.
`le_of_factorId` replaces the certificate of $G$ by any proof of $G \ge 0$
at the point, for example a direct one when $G$ is a product of chart
coordinates.

`squaresData cs gs` is integer data over a positive denominator of
$\sum_i c_i R_i^2 + \sum_j g_j S_j^2$, read from the pairs $(c_i, R_i)$ and
the triples $(d_j, g_j, S_j)$. `squaresId P cs gs` is `true` when this
identity holds as cleared integer tables, and then it holds at every real
point (`eval_eq_of_squaresId`). `squaresLeaf e L1 L2 P cs gs` tests, in
this order and stopping at the first failure, $c_i \ge 0$ for every pair,
$e > 0$ and `Fits dⱼ gⱼ` for every triple, `squaresId P cs gs`, and
`certifyAffine dⱼ e L1 L2 gⱼ 0` for every triple in which both $g_j$ and
$S_j$ have a nonzero entry. It is `true` when all tests made pass; a
triple with a zero table $g_j$ or $S_j$ passes without a certificate and
contributes zero to the sum. Both leaves thus run sign and shape scans
before the identity and the identity before the Bernstein certificates.
The shape scans repeat checks made inside `certifyAffine`, so the
soundness proofs do not use them, but they are part of the acceptance
rule: they apply to every $G$, $Q$ and $g_j$, also where a zero table
skips the certificate, so adding a zero term whose $g_j$ fails
`Fits dⱼ gⱼ` turns an accepted input into a rejected one. A zero term, with weight $0$ or a zero table
$R$, $g$ or $S$, is neither cleared nor squared and leaves the sum and its
denominator unchanged. Then
`squaresLeaf_nonneg` gives $P \ge 0$ at every point of the closed chart
image, and `squaresLeaf_nonneg_of_nil` gives it at every real point when
there is no triple. The leaf accepts zeros of $P$ inside the chart.

Face zeros. For an integer table with nonnegative entries, every $n$ and a
point with nonnegative $x$, $z$, $y$ at which `form n T x z y` vanishes,
`term_eq_zero_of_form_eq_zero` shows that every term vanishes, and
`form_eq_zero_of_support` that `form n T` vanishes at every point with
nonnegative coordinates that are zero wherever those of the first point
are. Hence, for every $d$, if `certify d P 0` is `true` and $P$ vanishes at
a point of the closed triangle, `entry_eq_zero_of_certify` shows that every
coefficient whose monomial $x^i z^j (1 - x - z)^{d-i-j}$ is nonzero there
vanishes, both in the cleared homogeneous table and in `bernsteinAt d P`,
and `eval_eq_zero_of_certify` that $P$ vanishes on the closed face through
the point; at an interior point this face is the closed triangle
(`eval_eq_zero_of_certify_interior`). The `certifyAffine` versions hold on
the closed chart image. For the data `shiftZ Q` of $zQ$,
`entry_homogenize_shiftZ` shows that entry $(i, j + 1)$ of the homogeneous
table of $zQ$ in degree $n$ is entry $(i, j)$ of that of $Q$ in degree
$n - 1$, and `eval_eq_zero_of_certify_shiftZ` gives the face-zero
conclusion for $Q$ from `certify d (shiftZ Q) 0 = true`, for every $d$.

In `Max.Remeshing.SimplexBernsteinLeavesControls`, `gap` is $t - s$, and
`cross12Undivided_factorLeaf` shows that the factor leaf accepts
`cross12Undivided` $=$ `gap` $\cdot$ `cross12` on the chart
$(x, z) \mapsto (x/4, (x + z)/4)$, with `certifyAffine 13` and the bound
$15837919/274877906944$ for `cross12` and `certifyAffine 1` with the bound
$0$ for `gap`. `cross12Undivided_ge_of_leaf` and
`cross12Undivided_ge_structural` recover `cross12Undivided_ge`, and
`cross12Undivided_diag` shows that `cross12Undivided` vanishes at every
real point with $s = t$.

`factorLeafNoId` is the factor leaf without its identity check. By
`factorLeafNoId_accepts` it accepts every $P$ with `gap`, `cross12` and
the same bound, among them `cross12Tampered`, `cross12Undivided` with the
constant term $-1/1000000$. By `cross12Tampered_fails`, at
$(s, t) = (0, 0)$ the factor is $0$, the polynomial is $-1/1000000$, the
bound $mG \le P$ fails, and the factor leaf rejects these data.

Each control variant drops exactly one check of its leaf, the shape scan
of a dropped certificate included. `factorLeafNoSign` drops the check of
$G$. By `signChange_noSign` it accepts $(x - 1/2)(1 + z)$ with
$G = x - 1/2$, $Q = 1 + z$ and the bound $1$ on the standard chart, and by
`signChange_fails` the polynomial is $-1$ at $(0, 1)$, where
$mG = -1/2$.

`factorLeafNoQuot` drops the check of $Q$. By `negZ_noQuot` it
accepts $-z = z \cdot (-1)$ with the bound $1$, and `negZ_fails` shows that
$z \le -z$ fails at $(0, 1)$. By `negZ_factorLeaf` the factor leaf itself
accepts the same data with the bound $-1$, so `factorLeaf_nonneg` needs
$m \ge 0$.

`squaresLeafNoId` drops the identity of the weighted-squares leaf and, by
`squaresLeafNoId_accepts`, accepts every $P$, for example the constant
$-1$. `squaresLeafNoSign` drops the sign check of the constant weights;
by `diffSquares_noSign` it accepts $x^2 - z^2$ with the weights $1$ and
$-1$, which is $-1$ at $(0, 1)$. `squaresLeafNoCert` drops the
certificates of the weights $g_j$; by `halfShift_noCert` it accepts
$x - 1/2 = (x - 1/2) \cdot 1^2$, which is $-1/2$ at $(0, 0)$.

`zeroWeight_den` shows that the zero-weight term $(0, 1/7)$ beside
$(1, 1)$ leaves the denominator of `squaresData` at $1$, and
`zeroTable_den` that a zero $R$ with the weight $1/3$ and an empty $S$ do
the same. `zeroWeight_twenty` and `zeroWeight_forty` decide that the leaf
accepts the target $1$ with the terms $(0, R)$ and $(1, 1)$ for the dense
`denseTable 10` and `denseTable 20`. In scratch runs the kernel decided
both in under 50 ms; when a zero-weight term was still squared, they took
about 3 s and 1.7 GB at degree $20$ and about 13 s and 3.4 GB at degree
$40$. `zeroFactor_skips` decides that the factor leaf with $G = 0$,
$P = 0$ and $Q$ = `denseTable 15` is `true` without computing a
certificate of degree $30$ for $Q$. The shape scans still apply to zero
witnesses. On the chart with forms $x$ and $z$, `zeroFactor_shape` decides
that the factor leaf with $G = 0$ and $P = 0$ accepts $Q = z$ with
$d_Q = 1$ and $e = 1$, rejects it with $d_Q = 0$, and rejects $Q = 1$ with
$e = 0$. `zeroTerm_shape` decides that the weighted-squares leaf with
$P = 0$, no pair and the one triple $(d, z, 0)$ is `true` for $d = 1$ and
$e = 1$, `false` for $d = 0$, and `false` for $d = 1$ and $e = 0$.

`squaresLeaf_false_of_neg` shows that a negative constant weight makes the
weighted-squares leaf `false` through its sign scan, for all other data.
`negWeight_rejects_twenty` and `negWeight_rejects_forty` decide this
rejection for the target $-R^2$ with the witness $(-1, R)$, where $R$ is
the dense table `denseTable 10` or `denseTable 20`, so a square of degree
$20$ or $40$. In scratch runs the kernel decided both in under 50 ms;
with the identity tested first, the same checks took about 5 s and 2.1 GB
at degree $20$ and about 89 s and 7.2 GB at degree $40$.

`vertexQuad` is $x^2 - xz + z^2 = (x - z/2)^2 + 3z^2/4$, which vanishes
only at the vertex $(0, 0)$ (`vertexQuad_eq_zero_iff`). For every $d$ its
homogeneous table has the entry $-1$ at $(1, 1)$ (`vertexQuad_entry`), so
`certify d vertexQuad 0` is `false` for every $d$ (`vertexQuad_certify`),
while `vertexQuad_squaresLeaf` accepts it with two squares. The face-zero
lemmas do not explain this failure: the entry at $(0, 0)$, the only one
indexed in the vertex, is zero for every $d$ (`vertexQuad_entry_zero`).

Nor do they explain `edgeZero_certify`, since `edgeZero` vanishes on its
whole zero edge. The division by $z$ does: `edgeZero` is `shiftZ` of
$(2x - 1)^2 + z$, which vanishes at $(1/2, 0)$ but not at $(0, 0)$, and
`edgeZero_certify_of_slice` shows again that `certify d edgeZero 0` is
`false` for every $d$. `edgeZero_squaresLeaf` accepts `edgeZero` as
$z(2x - 1)^2 + z^2$, with the weight $z$ certified by `certifyAffine 1`.

`centerZero` is $(x - 1/3)^2 + (z - 1/3)^2$, zero at the interior point
$(1/3, 1/3)$ and $2/9$ at $(0, 0)$. `centerZero_squaresLeaf` accepts it.
`centerZero_certify` shows that `certify d centerZero m` is `false` for
every $d$ and every $m \ge 0$, and `centerZero_factorLeaf` that the factor
leaf on the standard chart rejects it for all degrees, all $G$ and $Q$ and
every $m > 0$. By `centerZero_factorId`, `factorId centerZero G Q` is
`false` for every $Q$ and every $G$ that vanishes at a vertex, as $x$,
$z$, $1 - x - z$ and their nonconstant products do.

The identity checks multiply integer tables in the kernel. In scratch runs
on the development machine, with fixtures computed in the same check, a
dense identity $P = (t - s)Q$ of degree $40$ took about 2 s of kernel time
and a dense square of degree $20$ about 2 s, half of it for the fixture. A
dense square of degree $40$ took about 24 s and 6 GB, half of it for the
fixture, so it does not fit a 3 GB module.

`repeatedSquares` is one square of a dense cubic and 1000 squares of $1$,
all with the weight $1/2^{32}$. `repeatedSquares_den` shows that
`squaresData` keeps the denominator $2^{32}$ for this list, and
`repeatedSquares_squaresLeaf` that the leaf accepts their sum
`repeatedTarget` on the triangle.

In one run on the development machine, each module built alone after its
dependencies, `Max.Remeshing.SimplexBernsteinLeaves` took about 5 s of CPU time and
1.7 GB of resident memory, and `Max.Remeshing.SimplexBernsteinLeavesControls` about
5 s and 1.8 GB; under load the wall time of each was 4 to 13 s.

From `proofs/`, run

```sh
lake build Max.Remeshing.SimplexBernsteinLeaves Max.Remeshing.SimplexBernsteinLeavesControls
```

#### Maximum-norm charts and semidefinite block tests

`Max.Frontiers.PositivityCover` covers the pairs $(s, t)$ of real planar points by
four charts of the maximum norm. For the displacement $d = t - s$, `rad d`
is $\max(|d_1|, |d_2|)$. The closed sectors `east`, `west`, `north` and
`south` have the leading coordinates $d_1$, $-d_1$, $d_2$, $-d_2$ and the
free coordinates $d_2$, $d_2$, $d_1$, $d_1$; $d$ lies in a sector when the
free coordinate $f$ and the leading one $\ell$ satisfy $f \le \ell$ and
$-f \le \ell$. The directions are $(1, u)$, $(-1, u)$, $(u, 1)$,
$(u, -1)$, and `chart σ s r u` is $(s, s + r\,\omega_\sigma(u))$, read on
$r \ge 0$, $|u| \le 1$.

On its sector the radius is the leading coordinate (`rad_eq_lead`), an
affine function of the pair, and a chart point has its displacement in the
sector with radius $r$ (`mem_dir`). `mem_range_chart_iff` shows that the
image of a chart is exactly the set of pairs whose displacement lies in its
sector, `exists_mem` that every displacement lies in a sector, and
`chart_surjective` that the four charts are onto all pairs, with
$r$ = `rad (t - s)`. Every chart sends $(s, 0, u)$ to $(s, s)$ for every
$u$ (`chart_zero`), and off $r = 0$ a chart is injective on its domain
(`chart_injective`). Opposite sectors meet only at $d = 0$, adjacent ones
exactly on the ties $|d_1| = |d_2|$ with the matching signs
(`mem_east_north_iff` and its companions), and the corner directions
$u = \pm 1$ of adjacent charts coincide (`dir_corner`). For pairs in a box
$[lo, hi]^2$, `chart_surjective_box` gives a preimage with
$0 \le r \le hi - lo$.

Division by the radius. Let $f(s, d) = \sum_{k \le n} f_k(s, d)$, where
$f_k(s, \cdot)$ is homogeneous of degree $K + k$, so that no term of
degree below $K$ in $d$ occurs. On every chart, `radial_division` gives
$f(s, r\omega) = r^K q(s, r, \omega)$ with
$q = \sum_{k \le n} r^k f_k(s, \omega)$, and `quotient_zero` gives
$q(s, 0, \omega) = f_0(s, \omega)$. So the quotient is positive at $r = 0$
exactly when the lowest normal part is positive in the chart direction
(`quotient_zero_pos_iff`), and a lower bound for the quotient on the face
$r = 0$ bounds that part (`le_lowest_of_le_quotient`).

Eight boxes. `slot neg w a` is the coordinate pair
$(1/4 + a(1/2 - w),\ 1/4 + w + a(1/2 - w))$ for `neg = false` and
$(1/4 + w + a(1/2 - w),\ 1/4 + a(1/2 - w))$ for `neg = true`. The box map
of $(i, \varepsilon, \sigma)$ puts `slot ε (R / 2)` on the leading
coordinate and `slot σ (R * v / 2)` on the other, so $v = |u|$ and the
sign of $u$ is the flag $\sigma$. With $K = [1/4, 3/4]$, `boxMap_mem` shows
that every point of $[0, 1]^4$ maps into $K^2 \times K^2$, and
`boxMap_surj` that every pair in $K^2 \times K^2$ is the image of a point
of $[0, 1]^4$ in one of the eight boxes, also where an interval of $s$ has
length zero (`slot_surj`).

In `Max.Frontiers.PositivityCoverControls`, `corner_needs_closed` shows that with
$|u| < 1$ no chart reaches the corner pair $(s, s + (1, 1))$, for every
$s$, so the ties need the closed domains.

`mem_dir_needs_bound` shows that without $|u| \le 1$ the east chart with
$r = 1$, $u = 2$ gives the displacement $(1, 2)$, outside its sector and of
radius $2$, and `chart_needs_nonneg` that with $r = -1$ it reaches
$(-1, 0)$, outside its sector.

`chart_zero_not_injective` shows that on the fiber $r = 0$ the chart does
not determine $u$, so `chart_injective` needs $r \ne 0$ for $u$.

`degenerate_pair` shows that the pair $s = (1/4, 1/2)$, $t = (3/4, 1/2)$
is the image of $(1, 0, a_1, 1/2)$ in the box $(false, false, false)$ for
every real $a_1$. The interval of $s_1$ has length zero, so a version that
recovers $a_1$ by dividing by that length, or asserts that the box map is
injective, fails there, while `boxMap_surj` still covers the pair.

`unsplit_leaves` shows that without the sign split of $u$ the positive
slot with $w = Ru/2$, $R = 1$, $u = -1$ and $a = 0$ gives $t = -1/4$,
outside $K$.

`quartic` lists the components $d_1^2$, $0$, $d_2^4$ of $d_1^2 + d_2^4$,
so $K = 2$. On the north chart the quotient is $u^2 + r^2$ at every base
point (`quartic_north`, `quartic_radial`). It vanishes at
$(r, u) = (0, 0)$, the vertical direction, so for every $m > 0$ it is not
at least $m$ on the closed north chart (`quartic_no_margin`), and
`quartic_not_cubic` shows that $r^2 + r^4$ along the corner direction is
not bounded by $C r^3$ on $0 < r \le 1$ for any real $C$, so the power $2$
is the largest.

`denEx` is $r u^2/(u^2 + r^2)$. `denEx_le` shows $|denEx| \le r$ for
$r \ge 0$, while by `denEx_div` and `denEx_no_limit` its quotient by $r$,
$u^2/(u^2 + r^2)$, has no limit at $(0, 0)$ from $r > 0$: a bound $O(r)$
alone gives no regular quotient when a denominator vanishes on $r = 0$.

`Max.Frontiers.PositivityMatrixLeaves` works with real matrices on a finite index
type and Mathlib's `PosSemidef`. `block_posSemidef_iff` shows that for
every $q > 0$ the matrix $\begin{pmatrix} qA & B \\ B & A \end{pmatrix}$ is
positive semidefinite exactly when $\sqrt q A + B$ and $\sqrt q A - B$ both
are. No symmetry or commutation hypothesis is needed, since each side
forces $A$ and $B$ to be symmetric. If $B$ is positive semidefinite,
`block_posSemidef_iff_of_posSemidef` reduces the test to $\sqrt q A - B$.

`bordered a h D` is the matrix on `Unit ⊕ ι` with corner $a$, border $h$
and block $D$. For $a > 0$, `bordered_posSemidef_iff` shows that it is
positive semidefinite exactly when $aD - hh^\top$ is, and for $a = 0$,
`bordered_zero_posSemidef_iff` exactly when $h = 0$ and $D$ is positive
semidefinite.

In `Max.Frontiers.PositivityMatrixLeavesControls`, `oneSided` shows, for every
finite index type and every index $i_0$, that with $A = 1$, $q = 1$ and
$B$ diagonal with $-2$ at $i_0$ and $0$ elsewhere, $\sqrt q A - B$ is
positive semidefinite while $\sqrt q A + B$ and the block matrix are not.
On `Fin 2` this is $B = \mathrm{diag}(-2, 0)$. So the second test alone
does not give the block test without $B \succeq 0$.

`block_zero` shows that with $q = 0$, $A = -1$ and $B = 0$ both
$\sqrt q A \pm B$ are positive semidefinite and the block matrix is not,
so `block_posSemidef_iff` fails at $q = 0$.

`bordered_zero` shows that with $a = 0$, $h = 0$ and $D = -1$ the matrix
$aD - hh^\top$ is positive semidefinite and the bordered matrix is not, so
`bordered_posSemidef_iff` fails at $a = 0$.

`rankOne x` is $\begin{pmatrix} 1 & x \\ x & x^2 \end{pmatrix}
= (1, x)^\top (1, x)$, positive semidefinite for every real $x$
(`rankOne_posSemidef`). `rankOne_not_combination` shows that no finite
family of positive semidefinite $2 \times 2$ matrices $C_i$ with weights
$\varphi_i$ positive at two distinct points $x_0 \ne x_1$ gives
`rankOne x` $= \sum_i \varphi_i(x) C_i$ at both points. Hence, by
`rankOne_not_bernstein`, for every degree $n$ and every interval
$[\alpha, \beta]$ with $\alpha < \beta$, no positive semidefinite
$C_0, \dots, C_n$ give `rankOne x` $= \sum_k b_{n,k}(x) C_k$ on
$[\alpha, \beta]$, where $b_{n,k}$ = `bern n k α β` is the Bernstein basis
there; this holds on every piece of any finite subdivision.

In one run on the development machine, each module built alone after its
dependencies, `Max.Frontiers.PositivityCover` took about 10 s of CPU time and
1.7 GB of resident memory, `Max.Frontiers.PositivityCoverControls` about 4 s and
1.6 GB, `Max.Frontiers.PositivityMatrixLeaves` about 4 s and 2.2 GB, and
`Max.Frontiers.PositivityMatrixLeavesControls` about 4 s and 2.2 GB; under load the
wall time of each was 6 to 13 s.

From `proofs/`, run

```sh
lake build Max.Frontiers.PositivityCover Max.Frontiers.PositivityCoverControls \
  Max.Frontiers.PositivityMatrixLeaves Max.Frontiers.PositivityMatrixLeavesControls
```

#### Diamond order sign certificates

`proofs/simplex-bernstein-diamond.py` uses only the Python standard
library. Its formulas are stated in doubled coordinates $Y \in [0, 1]$,
$w \in [-1, 1]$, which in the derivation describe the lower half of the
diamond; Lean checks neither this geometry nor the integrals below. The
script takes the columns $F = [(1, 0), (0, 1), (-Y, wY)]$, the moments
$M(a) = \int_a^1 \int_0^1 Y F^\top F \, dY \, dw$ and
$r(a) = \int_a^1 \int_0^1 Y F^\top (wY, 0) \, dY \, dw$,
$N_a = [[1, 0], [-a, 0], [0, 1]]$ and, for $s \le t$,
$G(s, t) = N_s^\top (M(t) - M(s) M(-1)^{-1} M(t)) N_t$ with
$G_a = G(a, a)$. The frame is $U_a = [u_a, v_a]$ with
$u_a = (-41/60 + a^2/8, -1)$ and $v_a = R(G_a u_a)$,
$R(x, y) = (-y, x)$, and the fields are $h_a = (4 + 10a^2, -6 + 11a^2)$
and $h^-_a = h_a - (5/4, 0)$. The script rebuilds in exact rational
arithmetic the moment polynomials, the four entries of $G$, the frame,
the fields, the load $f_a = N_a^\top (r(a) - M(a) M(-1)^{-1} r(-1))$ and
every polynomial below from these formulas, and divides by $t - s$
exactly where stated. It checks that $u_a^\top G_a v_a = 0$, that the
diagonal Gram is symmetric, the start values at $a = 0$, the load
identity, that each divided polynomial vanishes at $s = t$, and that the
least Bernstein coefficient of each certified polynomial is positive.
`--check-lean` compares `Max.Remeshing.SimplexBernsteinDiamondData` byte for byte.
The real-valued theorems of `Max.Remeshing.SimplexBernsteinDiamond`, including the
start-shift bounds and the negative controls, are checked only by the Lake
build below, not by the script or by `verify.sh`.

`Max.Remeshing.SimplexBernsteinDiamondIdentities` and
`Max.Remeshing.SimplexBernsteinDiamondComparisons` check by kernel reduction that
the literal polynomials are the stated expressions in the moment data:
each entry of $G$, $v_a$, the entries of $U_s^\top G(s, t) U_t$, the
forward differences $U_t^\top (G_t k_t - G(s, t)^\top k_s)$ and the
reverse differences $U_s^\top (G_s k_s - G(s, t) k_t)$ for $k = h$ and
$k = h^-$, the forms $u_a^\top G_a u_a$, $v_a^\top G_a v_a$ and
$U_a^\top G_a k_a$, and the load identity below. The off-diagonal cross
entries and the eight differences are checked to be $t - s$ times literal
quotients. `Max.Remeshing.SimplexBernsteinDiamondPositive`,
`Max.Remeshing.SimplexBernsteinDiamondComparisonBounds` and
`Max.Remeshing.SimplexBernsteinDiamondCross` check `Fits` and the least entry of
`bernsteinAffine d 4 (-1, 2, 0) (-1, 2, 2)` for each certified
polynomial, which `le_eval_signed_of_bernstein` turns into a lower bound
on $-1/4 \le s \le t \le 1/4$. Lean checks the generated data, these
identities and these signs. It does not check the integrals behind $M$
and $r$, nor the geometric meaning of the Gram formula.

`Max.Remeshing.SimplexBernsteinDiamond` states the results over the reals.
`gram s t` is the matrix of the four data polynomials at $(s, t)$, and
`gram_eq` shows that it equals
$N_s^\top (M(t) - M(s) M(-1)^{-1} M(t)) N_t$ for all real $s$ and $t$,
with `moment` the stated closed form of $M$ and `momentInverse` its
inverse at $-1$ (`moment_mul_momentInverse`). `frameU`, `frameV`,
`weight` and `weightMinus` are $u$, $v$, $h$ and $h^-$, `frame a` has
columns `frameU a` and `frameV a`, and `mixedWeight θ a` is
$(1 - \theta) h_a + \theta h^-_a$ for all real $\theta$ and $a$.
`crossGram a b` is `gram a b` for $a \le b$ and the transpose of
`gram b a` otherwise; `crossGram_swap` shows that `crossGram b a` is the
transpose of `crossGram a b` for all real $a$ and $b$.

For all real $a$, `gram a a` is symmetric, and `frameU a` and `frameV a`
are orthogonal for it. For $-1/4 \le a \le 1/4$,
`frameU a ⬝ᵥ (gram a a *ᵥ frameU a)` is at least
$69389627/2684354560$ and the same form for `frameV a` is at least
$11657804284135/72057594037927936$.

For $-1/4 \le s \le t \le 1/4$, the diagonal entries of
`crossFrame s t`, the matrix `(frame s)ᵀ * gram s t * frame t`, are at
least $47502981/2684354560$ and $6692669761023/72057594037927936$, and
both off-diagonal entries are at least
$9463113/274877906944 \, (t - s)$. On the same triangle the two forward
and the two reverse differences are at least
$1301317/100663296 \, (t - s)$ and $8805422863/206158430208 \, (t - s)$
for $k = h$, and at least $593183639/31708938240 \, (t - s)$ and
$7429428823/206158430208 \, (t - s)$ for $k = h^-$. For every
$0 \le \theta \le 1$ they are nonnegative for `mixedWeight θ`. The
off-diagonal entries and all differences vanish at $s = t$, for every
real value (`crossFrame_offDiag_diag`, `forwardDiff_diag`,
`reverseDiff_diag`).

`step_nonneg`, `step_forward` and `step_backward` restate these for a
step from any center $a$ to any center $b$ in $[-1/4, 1/4]$, with
`crossGram` and `mixedWeight θ` for $0 \le \theta \le 1$; the case
$b < a$ uses only `crossGram_swap`. `frameVec_cross`,
`frameVec_forward`, `frameVec_reverse`, `frameVec_orthogonal` and
`frameVec_pos` give the same facts as dot products of the frame vectors
`frameVec a`, with the same ranges.

At $a = 0$, $U_0^\top G_0 h_0 = (2/15, 9/160)$ and
$U_0^\top G_0 h^-_0 = (133/960, 137/2880)$, and for $-1/4 \le a \le 1/4$
the entries of $U_a^\top G_a h_a$ and $U_a^\top G_a h^-_a$ are at least
positive constants. For all real $a$, `load_eq` gives
$f_a = ((1 - a^2)/6, -(1 - a^2)/8)$, `load_identity` gives
$d_a \cdot 12 f_a = G_a (4(1 - a^2)(9a^2 + 8), -24(3a^4 - a^2 + 2))$ with
$d_a = a^6 + 4a^4 + 3a^2 + 8$, and $d_a > 0$ and $3a^4 - a^2 + 2 > 0$.
For $|a| \le 1/4$ and
$z_a = a^2 (81a^4 + 77a^2 + 178)/(6(3a^4 - a^2 + 2))$, `startShift_le`
and `startShift_nonneg` give $0 \le z_a \le 5/4$, and `load_eq_mixed`
writes $f_a$ as a positive multiple of $G_a$ applied to
`mixedWeight (4 z_a / 5) a`.

The controls in the same module mark the limits of these statements. For
all real $s$ and $t$ the cross entry $(0, 1)$ is $t - s$ times a
polynomial whose value at $(1/2, 1/2)$ is $-1427/838860800$, and
`crossFrame_01_neg` gives `crossFrame (499/1000) (1/2) 0 1 < 0`, so the
sign conditions fail on the doubled triangle $-1/2 \le s \le t \le 1/2$.
No positive constant bounds the forward difference $0$ below on
$-1/4 \le s \le t \le 1/4$, and the check
`certifyAffine d 4 (-1, 2, 0) (-1, 2, 2)` of the undivided difference
with any bound $m > 0$ is `false` for every $d$. At $a = 1/4$, $z_a > 0$
and $f_a$ is not a multiple of $G_a h_a$, so the field $h$ alone does not
match the load there.

In one run on the development machine, each module built alone after its
dependencies, the data module took about 4 s and 1.4 GB of resident
memory, each check module at most about 9 s and 2.5 GB, and
`Max.Remeshing.SimplexBernsteinDiamond` about 10 s and 2.1 GB.

From `proofs/`, run

```sh
lake build Max.Remeshing.SimplexBernsteinPoly Max.Remeshing.SimplexBernsteinDiamondData \
  Max.Remeshing.SimplexBernsteinDiamondIdentities \
  Max.Remeshing.SimplexBernsteinDiamondComparisons \
  Max.Remeshing.SimplexBernsteinDiamondPositive \
  Max.Remeshing.SimplexBernsteinDiamondComparisonBounds \
  Max.Remeshing.SimplexBernsteinDiamondCross Max.Remeshing.SimplexBernsteinDiamond
```

From the repository root, run

```sh
python3 proofs/simplex-bernstein-diamond.py --check-lean
```

#### Diamond order sign certificates on the wider interval

`proofs/simplex-bernstein-diamond-wide.py` uses only the Python standard
library. It rebuilds the cross Gram $G(s, t)$ and the load $f_a$ from the
moment formulas and asserts that they equal the tables that
`proofs/simplex-bernstein-diamond.py` emits as `gram00`, `gram01`,
`gram10`, `gram11`, `load0` and `load1` of
`Max.Remeshing.SimplexBernsteinDiamondData`; it runs that script from source and
compares the tables in memory. The modules below import those tables
instead of restating them. The frame is $U_a = [u_a, v_a]$ with
$u_a = (-139/200 + a^2/8, -1)$ and $v_a = R(G_a u_a)$,
$R(x, y) = (-y, x)$. The fields are
$h_a = (1, -7271/500 + 10141/1000\,a^2)$ and
$hp_a = (1 - 1671/1000\,a^2 + 4123/1000\,a^4,
-749/500 + 1789/500\,a^2 - 1037/125\,a^4 + 7269/1000\,a^6)$, and
$q_a = ((1 - a^2)(9a^2 + 8), -6(3a^4 - a^2 + 2))$. The script derives
the entries of $U_s^\top G(s, t) U_t$, the forward differences
$U_t^\top (G_t k_t - G(s, t)^\top k_s)$ and the reverse differences
$U_s^\top (G_s k_s - G(s, t) k_t)$ for $k = h$ and $k = hp$, the forms
$u_a^\top G_a u_a$ and $v_a^\top G_a v_a$, the start forms
$U_a^\top G_a k_a$, the brackets $\det[h_a, q_a]$ and $\det[q_a, hp_a]$,
and the quotients by $t - s$ of the entries that vanish at $s = t$. It
asserts that the diagonal Gram is symmetric, that
$u_a^\top G_a v_a = 0$, that $G_a q_a = 3 d_a f_a$ with
$d_a = a^6 + 4a^4 + 3a^2 + 8$, that each divided polynomial vanishes at
$s = t$ and equals $t - s$ times its quotient, and that every Bernstein
coefficient of each of the twenty certified polynomials is positive on
each of its charts. `--check-lean` compares
`Max.Remeshing.SimplexBernsteinDiamondWideData` byte for byte.

A chart $(e, L_1, L_2)$ is the map
$(x, z) \mapsto (L_1(x, z)/e, L_2(x, z)/e)$ of the standard triangle,
read by `bernsteinAffine d e L1 L2` with $d$ the degree of the
polynomial. The main chart $(2, (-1, 2, 0), (-1, 2, 2))$ maps onto the
triangle $-1/2 \le s \le t \le 1/2$. Its midpoint subdivision has the
charts $T_1 = (4, (-2, 2, 0), (-2, 2, 2))$,
$T_2 = (4, (0, 2, 0), (0, 2, 2))$, $T_3 = (4, (-2, 2, 0), (0, 2, 2))$ and
$T_4 = (4, (0, -2, 0), (2, -2, -2))$. Fifteen polynomials are certified
on the main chart: the four cross polynomials (`cross00`, the quotients
of `cross01` and `cross10`, `cross11`), the four quotients of the
differences for $h$, the two frame forms, the four start forms and
$\det[h_a, q_a]$. The four quotients of the differences for $hp$ are
certified on each of $T_1$ to $T_4$, and $\det[q_a, hp_a]$, read in the
first variable, on $T_1$ and $T_2$; that is 33 tables in all.

`Max.Remeshing.SimplexBernsteinDiamondWideIdentities` and
`Max.Remeshing.SimplexBernsteinDiamondWideComparisons` check by kernel reduction
that the literal polynomials are the stated expressions in `gramAt` and
`gramDiag` of `Max.Remeshing.SimplexBernsteinDiamondIdentities`, the frame and the
fields: $v_a = R(G_a u_a)$, the entries of $U_s^\top G(s, t) U_t$, the
eight differences, the frame forms, the start forms, the two brackets
and $4 q_a$ = `loadTarget`, the vector of the existing load identity.
The off-diagonal cross entries and the eight differences are checked to
be $t - s$ times literal quotients.
`Max.Remeshing.SimplexBernsteinDiamondWidePositive`,
`Max.Remeshing.SimplexBernsteinDiamondWideCross`,
`Max.Remeshing.SimplexBernsteinDiamondWideComparisonBounds` and
`Max.Remeshing.SimplexBernsteinDiamondWideSplit` check `Fits` and the least entry
of `bernsteinAffine` on every chart named above.

`Max.Remeshing.SimplexBernsteinDiamondWideBounds` turns these checks into real
lower bounds through `le_eval_affine_of_bernstein`.
`le_eval_main_of_bernstein` reads the main chart on
$-1/2 \le s \le t \le 1/2$. `le_eval_split_of_bernstein` covers that
triangle by the four charts: the points with $t \le 0$ lie in the image
of $T_1$, those with $0 \le s$ in that of $T_2$, and those with
$s \le 0 \le t$ in that of $T_3$ when $1/2 \le t - s$ and of $T_4$ when
$t - s \le 1/2$. A polynomial of one variable read through `liftS` is
bounded on $-1/2 \le a \le 1/2$ from the main chart, or from $T_1$ and
$T_2$. For $-1/2 \le s \le t \le 1/2$ each of the twelve polynomials of
two variables, and for $-1/2 \le a \le 1/2$ each of the eight of one
variable, is at least a positive rational: the declared bound of the
main chart, or for a split polynomial the least of its declared chart
bounds (`bounds_pos`). Lean checks the generated data, these identities
and these signs. It does not check the integrals behind $M$ and $r$, nor
the geometric meaning of the Gram formula.

In one run on the development machine, each module elaborated alone
after its dependencies, the data module took about 2 s and 1.4 GB of
resident memory, the identity modules about 4 s and 2.4 GB each,
`Max.Remeshing.SimplexBernsteinDiamondWidePositive` about 5 s and 2.3 GB,
`Max.Remeshing.SimplexBernsteinDiamondWideCross` about 8 s and 2.5 GB,
`Max.Remeshing.SimplexBernsteinDiamondWideComparisonBounds` about 15 s and 2.6 GB,
`Max.Remeshing.SimplexBernsteinDiamondWideSplit` about 29 s and 2.7 GB, and
`Max.Remeshing.SimplexBernsteinDiamondWideBounds` about 4 s and 1.6 GB.

From `proofs/`, run

```sh
lake build Max.Remeshing.SimplexBernsteinDiamondWideData \
  Max.Remeshing.SimplexBernsteinDiamondWideIdentities \
  Max.Remeshing.SimplexBernsteinDiamondWideComparisons \
  Max.Remeshing.SimplexBernsteinDiamondWidePositive \
  Max.Remeshing.SimplexBernsteinDiamondWideCross \
  Max.Remeshing.SimplexBernsteinDiamondWideComparisonBounds \
  Max.Remeshing.SimplexBernsteinDiamondWideSplit \
  Max.Remeshing.SimplexBernsteinDiamondWideBounds
```

From the repository root, run

```sh
python3 proofs/simplex-bernstein-diamond-wide.py --check-lean
```

#### Diamond order sign certificates on [-3/4, 3/4]

`proofs/simplex-bernstein-diamond-three-quarters.py` uses only the Python
standard library. It rebuilds the cross Gram $G(s, t)$ and the load $f_a$
from the moment formulas and asserts that they equal the tables that
`proofs/simplex-bernstein-diamond.py` emits as `gram00`, `gram01`,
`gram10`, `gram11`, `load0` and `load1` of
`Max.Remeshing.SimplexBernsteinDiamondData`; it runs that script from source and
compares the tables in memory. With $d_a = a^6 + 4a^4 + 3a^2 + 8$ and
$q_a = ((1 - a^2)(9a^2 + 8), -6(3a^4 - a^2 + 2))$ it asserts
$G_a q_a = 3 d_a f_a$, and it writes $G_a = (1 - a^2) K_a$ and
$G(s, t) = (1 + s)(1 - t) F(s, t)$ with polynomial $K$ and $F$. The frame
is $U_a = [u_a, v_a]$ with $u_a = (-k_a, -1)$,
$k_a = 3461/5000 - 283/2500\,a^2 - 33/2500\,a^4 + 193/10000\,a^6$,
$v_a = R(K_a u_a)$ and $R(x, y) = (-y, x)$; the scale is
$c_a = 1 - 341/250\,a^2 + 71/20\,a^4 - 2709/1000\,a^6$. The script derives
the entries of $U_s^\top F(s, t) U_t$, the forward differences
$U_t^\top (3 d_s c_t f_t - c_s G(s, t)^\top q_s)$, the reverse
differences $U_s^\top (3 d_t c_s f_s - c_t G(s, t) q_t)$ and the form
$u_a^\top K_a u_a$. It asserts that $u_a^\top K_a v_a = 0$, that
$u_a^\top G_a u_a = (1 - a^2) u_a^\top K_a u_a$ and
$v_a^\top G_a v_a = (1 - a^2) d_a u_a^\top K_a u_a / 1152$, that the
off-diagonal cross entries are $t - s$ times their quotients, that the
forward differences are $(t - s)(1 - t)$ and the reverse differences
$(t - s)(1 + s)$ times theirs, and that every Bernstein coefficient of
each of the ten certified polynomials is positive on each of its charts.
`--check-lean` compares `Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData`
byte for byte.

A chart $(e, L_1, L_2)$ is read by `bernsteinAffine d e L1 L2`, as in the
wider interval. Write $A = (-3/4, -3/4)$, $B = (3/4, 3/4)$,
$C = (-3/4, 3/4)$, $O = (0, 0)$, $M_1 = (-3/8, -3/8)$ and
$M_2 = (3/8, 3/8)$. The main chart $(4, (-3, 6, 0), (-3, 6, 6))$ maps
onto $ABC$, the triangle $-3/4 \le s \le t \le 3/4$. The charts
$H_1 = (4, (-3, 3, 0), (-3, 3, 6))$ and $H_2 = (4, (0, 3, -3), (0, 3, 3))$
map onto $AOC$ and $OBC$; $F_1 = (8, (-6, 3, 0), (-6, 3, 12))$,
$F_2 = (8, (-3, 3, -3), (-3, 3, 9))$, $F_3 = (8, (0, 3, -6), (0, 3, 6))$
and $F_4 = (8, (3, 3, -9), (3, 3, 3))$ map onto $AM_1C$, $M_1OC$, $OM_2C$
and $M_2BC$. Four polynomials are certified on the main chart: `cross00`,
`cross11`, `frameUK` and `scale`. The quotients of the cross entries
$(0, 1)$ and $(1, 0)$ are certified on $H_1$ and $H_2$, the forward
quotient $0$ and the reverse quotient $1$ on $F_1$, $F_2$ and $H_2$, and
the forward quotient $1$ and the reverse quotient $0$ on $H_1$, $F_3$ and
$F_4$; that is 20 tables on 7 charts. The degrees are 16 for `cross00`
and `frameUK`, 17 for the cross quotients, 18 for the comparison
quotients $0$, 22 for `cross11` and the comparison quotients $1$, and 6
for `scale`.

`Max.Remeshing.SimplexBernsteinDiamondThreeQuartersIdentities` and
`Max.Remeshing.SimplexBernsteinDiamondThreeQuartersComparisons` check by kernel
reduction that the literal polynomials are the stated expressions in
`gramAt`, `gramDiag`, `loadAt`, `loadScale` and `loadTarget` of
`Max.Remeshing.SimplexBernsteinDiamondIdentities` (with $q_a$ = `loadTarget` / 4),
the frame and the scale: $(1 - a^2) v_a = R(G_a u_a)$, $(1 + s)(1 - t)$
times each literal cross entry is the entry of $U_s^\top G(s, t) U_t$,
$u_a^\top G_a u_a$ and $v_a^\top G_a v_a$ are $1 - a^2$ and
$(1 - a^2) d_a / 1152$ times `frameUK`, and the four differences are the
expressions above. The off-diagonal cross entries are checked to be
$t - s$ times literal quotients, the forward differences
$(t - s)(1 - t)$ and the reverse differences $(t - s)(1 + s)$ times
theirs. The modules with the prefix
`Max.Remeshing.SimplexBernsteinDiamondThreeQuarters` and the suffixes `Positive`,
`Cross`, `CrossDiag`, `ComparisonBounds`, `ForwardH1`, `ForwardF3`,
`ForwardF4`, `ReverseH2`, `ReverseF1` and `ReverseF2` check `Fits` and
the least entry of `bernsteinAffine` on every chart named above; each
module with a table of degree 22 has only that one table.

`Max.Remeshing.SimplexBernsteinDiamondThreeQuartersBounds` turns these checks into
real lower bounds through `le_eval_affine_of_bernstein`.
`le_eval_main_of_bernstein` reads the main chart on
$-3/4 \le s \le t \le 3/4$, `le_eval_halves_of_bernstein` the charts
$H_1$ and $H_2$ (points with $s + t \le 0$ and with $0 \le s + t$),
`le_eval_left_of_bernstein` the charts $F_1$, $F_2$, $H_2$ and
`le_eval_right_of_bernstein` the charts $H_1$, $F_3$, $F_4$. A polynomial
of one variable read through `liftS` is bounded on $-3/4 \le a \le 3/4$
from the main chart. For $-3/4 \le s \le t \le 3/4$ each of the eight
polynomials of two variables, and for $-3/4 \le a \le 3/4$ `frameUK` and
`scale`, is at least a positive rational: the declared bound of the main
chart, or the least of the declared bounds of its charts (`bounds_pos`).
Lean checks the generated data, these identities and these signs. It
does not check the integrals behind $M$ and $r$, nor the geometric
meaning of the Gram formula.

In one run on the development machine, each module elaborated alone
after its dependencies, the data module took about 3 s and 1.4 GB of
resident memory, `Identities` about 9 s and 2.3 GB, `Comparisons` about
16 s and 2.3 GB, `Positive` about 4 s and 2.2 GB, `Cross` about 20 s and
2.3 GB, `CrossDiag` about 12 s and 2.8 GB, `ComparisonBounds` about 76 s
and 2.7 GB, `ForwardH1` about 32 s and 3.0 GB, `ForwardF3` about 33 s
and 2.8 GB, `ForwardF4` about 27 s and 3.1 GB, `ReverseH2` about 25 s and
2.8 GB, `ReverseF1` about 25 s and 2.9 GB, `ReverseF2` about 10 s and
3.0 GB, and `Bounds` about 5 s and 1.6 GB.

From `proofs/`, build one module at a time, in this order, so that no
two certificate modules elaborate at once; the command returns the status
of the first build that fails:

```sh
(for m in Data Identities Comparisons Positive Cross CrossDiag \
  ComparisonBounds ForwardH1 ForwardF3 ForwardF4 ReverseH2 ReverseF1 \
  ReverseF2 Bounds; do
  lake build "Max.Remeshing.SimplexBernsteinDiamondThreeQuarters$m" || exit "$?"
done)
```

From the repository root, run

```sh
python3 proofs/simplex-bernstein-diamond-three-quarters.py --check-lean
```

#### Diamond order bound

`Max.Remeshing.RemeshingProjectionDiamondOrder` instantiates
`Max.Remeshing.RemeshingProjectionGramOrder` with the data `gram`, `frameVec`,
`mixedWeight` and `load` of `Max.Remeshing.SimplexBernsteinDiamond`, on the centers
$[-1/4, 1/4]$ (`centers`, doubled coordinates). Let $b_{s,j}$,
$j \in \{0, 1\}$, be fields of a real inner product space and $P_t$
projectors, with `Realizes centers b gram`, `Fixes centers P b` and
`Into centers P b`. Let `Visits centers P τ w` hold, let $\tau_m = a$ for
the length $m$ of $w$, let
$\langle g, b_{a,j}\rangle = c\,\mathrm{load}(a)_j$ for both $j$, and let
$x$ lie in the span of $b_a$. Then `diamond_closed_read_le` gives
$|\langle g, Wx - x\rangle| \le \|\Pi_a g\|\sqrt{2L(x)}$, where $W$ is the
word map, $L$ the loss and $\Pi_a$ the orthogonal projection onto the span
of $b_a$. The proof applies `closed_read_le_of_gram_projection` with the
frames `frameVec` and the field `mixedWeight` $\theta_a$, where
$\theta_a = 4\,\mathrm{startShift}(a)/5$ (`startWeight`) is fixed by the
start; `diamond_signs` gives `OrthogonalFrames`, `PositiveFrames`,
`CrossNonneg`, `Rise` and `Fall` on `centers` for every fixed
$\theta \in [0, 1]$, and `load_mixed` writes $\mathrm{load}(a)$ as
$\mathrm{startScale}(a)/12$ times
$G_{a,a}\,\mathrm{mixedWeight}(\theta_a, a)$ with $0 \le \theta_a \le 1$ for
every center $a$.

For a center $a$, `gram_det_ne` shows that $G_{a,a}$ is invertible. Under
`Realizes centers b gram` and the read condition at a center $a$,
`diamond_constant_sq` gives
$\|\Pi_a g\|^2 = c^2\,\mathrm{load}(a)^\top G_{a,a}^{-1}\,\mathrm{load}(a)$,
and equally $(c\,\mathrm{startScale}(a)/12)^2$ times $m^\top G_{a,a} m$ with
$m = \mathrm{mixedWeight}(\theta_a, a)$. `diamond_constant_zero` gives
$\mathrm{load}(0)^\top G_{0,0}^{-1}\,\mathrm{load}(0) = 17/144$.

By `read_eq_zero_of_fixed`, a field fixed by every target of a word has zero
signed read for every input. `diamond_closed_read_le_commuting` assumes
`Realizes centers b gram`, `Fixes centers P b`, `Visits centers P τ w`,
$\tau_m = a$ and the read condition, but not `Into`. It also assumes a
projector $Q$ that commutes with every $P_t$ for every center $t$ and fixes
every $b_{s,j}$ for every center $s$, such that every field fixed by both
$P_t$ and $Q$ lies in the span of $b_t$ for every center $t$, that every
target of $w$ fixes $g - Qg$, and that $P_a x = x$. It gives the bound of
`diamond_closed_read_le`. `diamond_closed_read_le_odd` assumes $Qg = g$ in
place of the condition on $g - Qg$, with the other hypotheses unchanged.

For fields $b_{t,j}$ indexed by any finite type and every parameter set $S$,
`spanProjection_fixes_into` shows that the projectors onto the spans of
$b_t$ satisfy `Fixes` and `Into`. Under `Realizes centers b gram`, with
$K(\sigma, \sigma')$ = `crossGram σ σ'`, `crossGram_psd_of_realizes` gives
$\sum_{k,l} c_k c_l\,K(\sigma_k, \sigma_l)_{\iota_k \iota_l} \ge 0$ for
every finite family of centers $\sigma_k$, indices $\iota_k$ and real
coefficients $c_k$.
This module does not exhibit fields with
`Realizes centers b gram`; its bounds are conditional on them.

`Max.Remeshing.RemeshingProjectionDiamondOrderControls` contains two controls. In
`garbled_lower_entries`, the line fixture of
`Max.Remeshing.RemeshingProjectionGramOrderControls` is used with `garbleGram`, which
equals `gramOf rays` for $s \le t$ and the constant matrix $(37)$ for
$t < s$, so that the entry of `garbleGram 1 0` differs from
$\langle r_{1,0}, r_{0,0}\rangle$ for $r$ = `rays`. `Certificate` holds on
$\{0, 1, 2\}$ with `garbleGram`, `unitFrames` and the field $1$, the word
$[P_2, P_1, P_0]$ satisfies `Visits` for `loop 2 1` and ends at $0$, the
read $e_0$ satisfies the read condition with $c = 1$, and
`closed_read_le_of_gram` gives the bound for every input in the span of
`rays 0`; the last two steps of the word descend.

`weight_read_zero` gives
$\mathrm{load}(0) = \frac{1}{12} G_{0,0}\,\mathrm{weight}(0)$. For every
center $a \ne 0$, `weight_read_fails` shows that no real $c$ gives
$\mathrm{load}(a)_j = c\,(G_{a,a}\,\mathrm{weight}(a))_j$ for both $j$.

In one run on the development machine, each module built alone after its
dependencies, `Max.Remeshing.RemeshingProjectionDiamondOrder` and
`Max.Remeshing.RemeshingProjectionDiamondOrderControls` took about 4 s and 5 s of CPU
time and 2.9 GB of resident memory each.

From `proofs/`, run

```sh
lake build Max.Remeshing.RemeshingProjectionDiamondOrder \
    Max.Remeshing.RemeshingProjectionDiamondOrderControls
```

#### Diamond strip model

`Max.Geometry.DiamondStripModelFields` and `Max.Geometry.DiamondStripModel` construct fields
that realize the Gram data of `Max.Remeshing.SimplexBernsteinDiamond`, so the bound
of `Max.Remeshing.RemeshingProjectionDiamondOrder` holds without hypotheses on the
fields. All parameters are doubled coordinates. `Model` is $L^2(\mu)^4$,
four copies of $L^2$ of Lebesgue measure $\mu$ on $[-1, 1]$ with the sum of
the four inner products.

The densities `massDensity` $m(w)$ and `readDensity` are the stated closed
forms of $\int_0^1 Y F^\top F\,dY$ and $\int_0^1 Y F^\top (wY, 0)\,dY$ for
$F = [(1, 0), (0, 1), (-Y, wY)]$. For every real $r$,
`moment_eq_integral` and `readMoment_eq_integral` show that every entry of
`moment r` and of `readMoment r` is the integral $\int_r^1$ of the entry of
the density; the Bernstein modules stated those closed forms without the
integral. For every real $w$ the rational matrix $\Lambda(w)$ =
`factor w` satisfies $\Lambda(w)^\top \Lambda(w) = m(w)$
(`factor_transpose_mul`) and $\Lambda(w)^\top g(w)$ = `readDensity w` for
$g(w) = (w/3, w/3, -w/6, 0)$ (`factor_transpose_readProfile`). Lean does
not check the $Y$ integrals; $\Lambda$ represents the $Y$ integration.

For every real $r$ and $n \in \mathbb{R}^3$, `tail r n` is the class of
$w \mapsto 1_{w \ge r}\,\Lambda(w)\,n$, and for $r, s \in [-1, 1]$
`inner_tail` gives
$\langle \mathrm{tail}_r n, \mathrm{tail}_s n'\rangle =
n^\top M(\max(r, s))\,n'$ with $M$ = `moment`. `read` is the class of $g$,
with $\|\mathrm{read}\|^2 = 1/6$ (`read_norm_sq`). `common` is spanned by
`tail (-1)` of the three unit vectors. For every real $a$, `jumpField a j`
is `tail a` of column $j$ of $N_a$ = `jump a` minus `tail (-1)` of
$M(-1)^{-1} M(a) N_a e_j$, and `mesh a` is the orthogonal projection onto
`common` plus the span of the fields $b_{a,j}$ = `jumpField a j`.
`realizes` gives $\langle b_{s,i}, b_{t,j}\rangle$ = `gram s t i j` for
all $-1 \le s \le t \le 1$, through `moment_bridge` and `gram_eq`, and
`inner_jumpField` gives `crossGram s t i j` for all $s, t \in [-1, 1]$.
For $a \in [-1, 1]$, `read_jumpField` gives
$\langle \mathrm{read}, b_{a,j}\rangle$ = `load a j`, and `read` and every
$b_{a,j}$ are orthogonal to `common`.

Let `Visits centers mesh τ w` hold, with `centers` $= [-1/4, 1/4]$, let
$\tau_m = a$ for the length $m$ of $w$, and let `mesh a` fix the input
$x$. Then `closed_read_le` gives
$|\langle \mathrm{read}, Wx - x\rangle| \le
\|\Pi_a \mathrm{read}\|\sqrt{2L(x)}$, where $W$ is the word map, $L$ the
loss and $\Pi_a$ the orthogonal projection onto the span of $b_a$. No other
hypothesis remains. The proof applies `diamond_closed_read_le_odd` with
`uncommon`, the projection onto the orthogonal complement of `common`, in
the role of $Q$.

For $a \in [-1, 1]$, `activeNorm_sq` gives
$\|\Pi_a \mathrm{read}\|^2 = (1 - a^2)(9a^4 - 7a^2 + 34) /
(36(a^6 + 4a^4 + 3a^2 + 8))$. This value is $17/144$ at $a = 0$
(`activeNormSq_zero`), it decreases strictly in $|a|$ on $[-1, 1]$
(`activeNormSq_lt`), and it is at most $17/144$ for every real $a$
(`activeNormSq_le`), below $\|\mathrm{read}\|^2 = 1/6$
(`activeNorm_sq_lt_read`). In the physical normalization Grams carry a
factor $1/2$ and loads a factor $1/4$, so squared read norms are $1/8$ of
these values, $17/1152$ at $a = 0$; Lean does not check that conversion.
Lean also does not check the tie from this model to the Whitney projectors
of the physical diamond: the doubling of coordinates, the reduction by the
reflection across the seam, and the identification of `mesh a` with the
even part of the Whitney mass projector at center $a/2$.

`Max.Geometry.DiamondStripModelControls` contains three controls. In
`base_needed`, the fixture is the word with targets `mesh` at $-1/4$,
$1/4$, $-1/4$ and $1/4$, all in `centers`, closing at $1/4$, and the input
`read`, which `mesh (1/4)` does not fix. For this fixture the absolute
signed read exceeds $\|\Pi_{1/4} \mathrm{read}\|\sqrt{2L}$, so the bound
of `closed_read_le` fails without its hypothesis on the input.

In `into_fails_enlarged`, `enlarged t` projects onto `meshSpace t` plus the
span of `read`. For this fixture the image of $b_{0,0}$ under
`enlarged (1/8)` is not in the span of $b_{1/8}$, so `Into` fails on
$\{0, 1/8\}$.

In `lower_entries_matter`, for the fixture $(s, t) = (1/8, 0)$,
$\langle b_{1/8,i}, b_{0,j}\rangle$ equals `crossGram (1/8) 0 i j`, and it
differs from `gram (1/8) 0 i j` by the entry $(i, j)$ of the matrix with
rows $(-1/16, 43/1024)$ and $(1/24, -193/6144)$. The formula of `gram` is
the cross Gram only for $s \le t$.

In `Max.Geometry.DiamondStripModelOutsideControls`, `outside_bound_holds` takes the
word with targets `mesh` at $499/1000$, $0$ and $1/2$, closing at $1/2$;
the centers $499/1000$ and $1/2$ lie outside `centers`. The frame entry
`crossFrame (499/1000) (1/2) 0 1` is strictly negative, so the
nonnegativity condition of the certificate fails for the pair
$(499/1000, 1/2)$, and for this fixture every input fixed by `mesh (1/2)`
satisfies the bound of `closed_read_le`. The interval is a hypothesis of
the certificate; it is not known to be needed for the bound.

In `Max.Geometry.DiamondStripModelSpecificControls`, `read_specific` takes the word
with targets `mesh` at $7/8$, $-7/8$, $-3/8$ and $-7/8$, closing at
$-7/8$, and the input $x = b_{-7/8,0} + (10/9)\,b_{-7/8,1}$, which
`mesh (-7/8)` fixes. For this fixture
$\langle Wx, x\rangle < \|Wx\|^2$, so the return is not firmly
nonexpansive at $x$, and the bound of `closed_read_le` with the read
$Wx - x$ in place of `read` fails.

In `Max.Geometry.DiamondStripModelFirmControls`, `retraces s a n` is the list of
$n$ copies of the targets `mesh s`, `mesh a`. `wordMap_retraces` writes its
word map on the span of $b_a$ as the $n$-th power of the transfer matrix of
one retrace, and `visits_retraces` gives `Visits` and the closure at $a$
for `retraces s a n ++ retraces t a m`. In `firm_fails_inside`, the fixture
is the word `retraces (-1/4) (1/4) 10 ++ retraces 0 (1/4) 5`, of length
$30$ with every center in `centers`, closing at $1/4$, and the input
$x = 5\,b_{1/4,0} + 3\,b_{1/4,1}$, which `mesh (1/4)` fixes. For this
fixture $\langle Wx, x\rangle < 0$, so $\langle Wx, x\rangle < \|Wx\|^2$
and the return is not firmly nonexpansive at $x$, and the bound of
`closed_read_le` with the read $Wx - x$ in place of `read` fails. So the
bound of `closed_read_le` does not extend to every read, even with every
center in `centers`. Outside Lean, exact rational arithmetic gives the ratio
of the squared read of `read` to the squared bound on this word as about
$0.72385$ at $x$ and about $0.99990$ at the worst input in the span of
$b_{1/4}$.

The docstring of `Max.Geometry.DiamondStripModelControls` records one open
statement as a Lean proposition: the bound of `closed_read_le` for every
word with centers in $(-1, 1)$. Lean does not prove it.

In one run on the development machine, each module built alone after its
dependencies, `Max.Geometry.DiamondStripModelFields` and `Max.Geometry.DiamondStripModel`
took about 15 s of CPU time each and 3.0 GB and 3.2 GB of resident memory,
and `Max.Geometry.DiamondStripModelControls`,
`Max.Geometry.DiamondStripModelOutsideControls`,
`Max.Geometry.DiamondStripModelSpecificControls` and
`Max.Geometry.DiamondStripModelFirmControls` took about 26 s, 16 s, 22 s and 13 s
of CPU time and 3.4 GB, 3.3 GB, 3.4 GB and 3.3 GB. Their imports alone take
3.1 GB.

From `proofs/`, run

```sh
lake build Max.Geometry.DiamondStripModelFields Max.Geometry.DiamondStripModel \
    Max.Geometry.DiamondStripModelControls Max.Geometry.DiamondStripModelOutsideControls \
    Max.Geometry.DiamondStripModelSpecificControls Max.Geometry.DiamondStripModelFirmControls
```

#### Diamond strip model on the wider interval

`Max.Remeshing.SimplexBernsteinDiamondWide` states the certificate of
`Max.Remeshing.SimplexBernsteinDiamondWideData` over the reals. The cross Gram
`gram s t`, `crossGram`, the load `load a` and `load_identity` are those
of `Max.Remeshing.SimplexBernsteinDiamond`. The frame vectors are
$u_a$ = `wideU a` $= (-139/200 + a^2/8, -1)$ and
$v_a$ = `wideV a` $= R(G_a u_a)$; `wideFrame a` has columns $u_a$ and
$v_a$, and `wideVec a` lists them. The fields `fieldH` and `fieldHp` are
$h_a$ and $hp_a$, `qDir a` is $q_a$, `detHq a` $= \det[h_a, q_a]$,
`detqHp a` $= \det[q_a, hp_a]$ and `fieldDet a` $= \det[h_a, hp_a]$. Each
sign statement reads a bound of `Max.Remeshing.SimplexBernsteinDiamondWideBounds`
through the kernel identities of the wider interval.

For every real $a$, $u_a$ and $v_a$ are orthogonal for $G_a$
(`wideU_gram_wideV`). For $-1/2 \le a \le 1/2$, the forms
$u_a^\top G_a u_a$ and $v_a^\top G_a v_a$, the start forms
$U_a^\top G_a h_a$ and $U_a^\top G_a hp_a$, `detHq a` and `detqHp a` are
at least positive constants. For $-1/2 \le s \le t \le 1/2$, every entry
of `wideCross s t` $= U_s^\top G(s, t) U_t$ is nonnegative
(`wideCross_nonneg`), and the forward and reverse differences
`wideForward k s t` and `wideReverse k s t` are nonnegative for
$k = h$ and $k = hp$. For every real $a$, `bracket_combination` gives
$\det[q_a, hp_a]\, h_a + \det[h_a, q_a]\, hp_a = \det[h_a, hp_a]\, q_a$
and `gram_qDir` gives $G_a q_a = 3 d_a f_a$ with
$d_a = a^6 + 4a^4 + 3a^2 + 8$. For $-1/2 \le a \le 1/2$,
$\det[h_a, hp_a] \ne 0$ (`fieldDet_ne`, from the start forms and the
brackets), $\theta_a$ = `startTheta a`
$= \det[h_a, q_a] / (\det[h_a, q_a] + \det[q_a, hp_a])$ satisfies
$0 < \theta_a < 1$, and `load_eq_wideMixed` writes $f_a$ as
`wideScale a` times $G_a ((1 - \theta_a) h_a + \theta_a\, hp_a)$.

`Max.Remeshing.RemeshingProjectionDiamondOrderWide` works on the centers
$[-1/2, 1/2]$ (`wideCenters`). `wide_signs` gives `OrthogonalFrames`,
`PositiveFrames`, `CrossNonneg`, and `Rise` and `Fall` for both fields,
for `gram` and `wideVec` on `wideCenters`. `wide_read` rewrites
$\langle g, b_{a,j}\rangle = c\,f_{a,j}$ for a center $a$ as the read
condition of `Max.Remeshing.RemeshingProjectionGramOrder` for the field
$(1 - \theta_a) h + \theta_a\, hp$ with the constant $c$ times
`wideScale a`. Assume `Realizes wideCenters b gram`,
`Fixes wideCenters P b`, `Into wideCenters P b`,
`Visits wideCenters P τ w`, $\tau_m = a$ for the length $m$ of $w$,
$\langle g, b_{a,j}\rangle = c\,f_{a,j}$ for both $j$, and $x$ in the
span of $b_a$. Then `wide_closed_read_le`, through
`closed_read_le_of_two_fields`, gives
$|\langle g, Wx - x\rangle| \le \|\Pi_a g\|\sqrt{2L(x)}$, where $W$ is
the word map, $L$ the loss and $\Pi_a$ the orthogonal projection onto
the span of $b_a$. `wide_closed_read_le_odd`, through
`closed_read_le_of_gram_commuting`, gives the same bound without `Into`
and without $x$ in the span of $b_a$. It assumes instead a projector $Q$
that commutes with every $P_t$ for every center $t$, fixes every
$b_{s,j}$ for every center $s$, and such that every field fixed by both
$P_t$ and $Q$ lies in the span of $b_t$ for every center $t$, together
with $Qg = g$ and $P_a x = x$.

`Max.Geometry.DiamondStripModelWide` uses the model of `Max.Geometry.DiamondStripModel`.
`realizes_wide` restricts `realizes` to `wideCenters`. Let
`Visits wideCenters mesh τ w` hold, let $\tau_m = a$ for the length $m$
of $w$, and let `mesh a` fix the input $x$. Then `closed_read_le_wide`
gives
$|\langle \mathrm{read}, Wx - x\rangle| \le
\|\Pi_a \mathrm{read}\|\sqrt{2L(x)}$. No other hypothesis remains. The
proof applies `wide_closed_read_le_odd` with `uncommon` in the role of
$Q$. A word whose centers lie in $[-1/4, 1/4]$ has its centers in
$[-1/2, 1/2]$ (`visits_wide_of_centers`), and `closed_read_le_of_wide`
derives the conclusion of `DiamondStripModel.closed_read_le` from
`closed_read_le_wide`. As in the strip section above, Lean does not
check the $Y$ integrals behind $m(w)$ and the read density, nor the tie
from this model to the Whitney projectors of the physical diamond.

Two controls in `Max.Remeshing.SimplexBernsteinDiamondWide` mark the reach of
this certificate. At the step $(499/1000, 1/2)$, where the old frame
gives `crossFrame (499/1000) (1/2) 0 1 < 0`, `wideCross_01_old_step`
gives `0 < wideCross (499/1000) (1/2) 0 1`. `wideForward_fieldHp_fails`
gives `wideForward fieldHp (-51/100) (-1/2) 0 < 0`: for these frames and
fields the forward condition for $hp$ fails for the pair
$(-51/100, -1/2)$, so the sign conditions of this certificate fail on
every parameter set that contains both. This is a limit of the
certificate, not of the bound.

In one run on the development machine, each module elaborated alone
after its dependencies, `Max.Remeshing.SimplexBernsteinDiamondWide` took about
8 s and 1.9 GB of resident memory,
`Max.Remeshing.RemeshingProjectionDiamondOrderWide` about 7 s of wall time and
2.9 GB, and `Max.Geometry.DiamondStripModelWide` about 10 s of wall time and
3.1 GB; the imports of the last two account for most of the memory.

From `proofs/`, run

```sh
lake build Max.Remeshing.SimplexBernsteinDiamondWide \
    Max.Remeshing.RemeshingProjectionDiamondOrderWide Max.Geometry.DiamondStripModelWide
```

#### Diamond strip model on [-3/4, 3/4]

`Max.Remeshing.SimplexBernsteinDiamondThreeQuarters` states over the reals the data
of `Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData`, with the cross Gram
`gram s t` and the load `load a` of `Max.Remeshing.SimplexBernsteinDiamond` and the
direction `qDir a` with `gram_qDir` of `Max.Remeshing.SimplexBernsteinDiamondWide`.
`tqU a = (-frameK a, -1)` with
$k_a = 3461/5000 - 283/2500\,a^2 - 33/2500\,a^4 + 193/10000\,a^6$, the
entries of `tqV a` are the data polynomials `frameV0` and `frameV1` at
$a$, `tqFrame a` has columns `tqU a` and `tqV a`, `scaleC a` is
$c_a = 1 - 341/250\,a^2 + 71/20\,a^4 - 2709/1000\,a^6$,
`loadD a` is $d_a = a^6 + 4a^4 + 3a^2 + 8$, and the one field is
`tqField a = (scaleC a / loadD a) • qDir a`. For every real $a$,
`oneSubSq_smul_tqV` gives $(1 - a^2)\,v_a = R(G_a u_a)$ with
$R(x, y) = (-y, x)$, `tqU_gram_tqV` gives $u_a^\top G_a v_a = 0$,
`tqU_gram_tqU` and `tqV_gram_tqV` give $u_a^\top G_a u_a$ and
$v_a^\top G_a v_a$ as $1 - a^2$ and $(1 - a^2) d_a / 1152$ times the
polynomial `frameUK` at $a$, and `gram_tqField` gives
$G_a\,\mathrm{tqField}(a) = 3 c_a f_a$. For $-3/4 \le a \le 3/4$, both
frame forms are positive (`tqVec_pos`, from `frameUK_ge`),
$c_a \ge 10119647/20480000$ (`scaleC_ge`), and `load_eq_tqField` writes
$f_a$ as $(3 c_a)^{-1} G_a\,\mathrm{tqField}(a)$.

For all real $s$, $t$, the diagonal entries of
`tqCross s t = (tqFrame s)ᵀ * gram s t * tqFrame t` are $(1 + s)(1 - t)$
times `cross00` and `cross11` (`tqCross_00_eq`, `tqCross_11_eq`), and its
off-diagonal entries are $(1 + s)(1 - t)(t - s)$ times the quotients
`cross01Quotient` and `cross10Quotient` (`tqCross_01_eq`,
`tqCross_10_eq`); these entries vanish at $s = t$, and only the quotients
have positive lower bounds. `loadD_smul_tqForward` and
`loadD_smul_tqReverse` give $d_s$ times the forward difference of
`tqField` and $d_t$ times its reverse difference as `forwardPoly s t` and
`reversePoly s t`, whose entries are $(t - s)(1 - t)$ and
$(t - s)(1 + s)$ times the comparison quotients of the data
(`forwardPoly_eq_gap`, `reversePoly_eq_gap`). For
$-3/4 \le s \le t \le 3/4$, every entry of `tqCross s t` and of the two
differences is nonnegative (`tqCross_nonneg`, `tqForward_nonneg`,
`tqReverse_nonneg`).

`Max.Remeshing.RemeshingProjectionDiamondOrderThreeQuarters` works on the centers
`tqCenters` $= [-3/4, 3/4]$. `tq_signs` gives `OrthogonalFrames`,
`PositiveFrames`, `CrossNonneg`, `Rise` and `Fall` for `gram`, the frames
`tqVec` and the field `tqField`; `PositiveFrames` is `tqVec_pos`.
At a center $a$, `tq_read` writes the read condition
$\langle g, b_{a,j}\rangle = c\,\mathrm{load}(a)_j$ as the read condition
of `Max.Remeshing.RemeshingProjectionGramOrder` with the constant $c (3 c_a)^{-1}$.
`tq_closed_read_le` assumes `Realizes`, `Fixes` and `Into` on
`tqCenters`, `Visits tqCenters P τ w`, $\tau_m = a$ for the length $m$ of
$w$, the read condition and $x$ in the span of $b_a$, and gives
$|\langle g, Wx - x\rangle| \le \|\Pi_a g\|\sqrt{2L(x)}$ through
`closed_read_le_of_gram_projection`. `tq_closed_read_le_odd` replaces
`Into` and the span condition by a projector $Q$ as in
`wide_closed_read_le_odd`, with $Qg = g$ and $P_a x = x$, through
`closed_read_le_of_gram_commuting`.

`Max.Geometry.DiamondStripModelThreeQuarters` applies `tq_closed_read_le_odd` to
the strip model, with `uncommon` as $Q$. `closed_read_le_three_quarters`
assumes `Visits tqCenters mesh τ w`, `τ w.length = a` and `mesh a x = x`,
and gives the same bound for the read `read`. Words with centers in
$[-1/2, 1/2]$ or $[-1/4, 1/4]$ have their centers in $[-3/4, 3/4]$, so
`closed_read_le_wide_of_three_quarters` and
`closed_read_le_of_three_quarters` give the conclusions of
`closed_read_le_wide` and of `DiamondStripModel.closed_read_le`. As for
those, Lean checks the `w` integrals but not the `Y` integrals behind
$m(w)$ and the read density, and not the tie from this model to the
Whitney projectors of the physical diamond.

Controls. `cross01_diagonal_neg` gives `cross01Quotient` at
$(19/25, 19/25)$ as
$-30451026338493688530644759747/12572854757308959960937500000000000$,
`tqCross_01_neg` gives `tqCross (19/25) (761/1000) 0 1 < 0`, and
`tq_crossNonneg_fails` shows that `CrossNonneg S gram tqVec` fails on
every set $S$ that contains $19/25$ and $761/1000$.
`Max.Geometry.DiamondStripModelThreeQuartersControls` gives
`(gram 0 0)⁻¹ = !![20, 24; 24, 36]` (`gram_zero_inv`). In
`markov_defect`, the defect
$G(-1/2, 1/2) - G(-1/2, 0)\,G(0, 0)^{-1} G(0, 1/2)$ of `gram` is
`!![-1/512, -1/3072; -1/3072, -1/18432]`, which is not zero
(`markov_defect_ne`).

In one run on the development machine, each module elaborated alone
after its dependencies, `Max.Remeshing.SimplexBernsteinDiamondThreeQuarters` took
about 6 s and 1.9 GB of resident memory,
`Max.Remeshing.RemeshingProjectionDiamondOrderThreeQuarters` about 5 s and 3.0 GB,
`Max.Geometry.DiamondStripModelThreeQuarters` about 4 s and 3.2 GB, and
`Max.Geometry.DiamondStripModelThreeQuartersControls` about 23 s and 3.3 GB.

From `proofs/`, after the modules of the sign certificates on
$[-3/4, 3/4]$, build the modules one at a time, since several of them
peak above 3 GB; the command returns the status of the first build that
fails.

```sh
(for m in Max.Remeshing.SimplexBernsteinDiamondThreeQuarters \
    Max.Remeshing.RemeshingProjectionDiamondOrderThreeQuarters \
    Max.Geometry.DiamondStripModelThreeQuarters Max.Geometry.DiamondStripModelThreeQuartersControls
do
  lake build "$m" || exit "$?"
done)
```

#### Square fan tables: constant one fails

`Max.Whitney.FanConstantOne` shows that the bound with constant one fails for two
fixed words on any fields that realize two rational tables. The script
computes the tables from the square fan. `Max.WhitneyFanGeometry.tables`,
`block_20_inner` and `block_31_inner` tie the middle tables to the Whitney
fields below. The mesh is $[-1, 2]^2$ with the outer unit
squares split southwest to northeast and the patch $[0, 1]^2$ split into
four triangles from a center. For four centers and five patch edges $k$ in
the order $01, 04, 14, 24, 34$, the field $b_{i,k}$ is the Whitney field of
edge $k$ at center $i$ minus its orthogonal projection onto the common
space $X$ of the 28 edge fields that vanish on the patch and the three
global fields. `proofs/fan-constant-one-tables.py` computes the
$20 \times 20$ Gram of these fields and the load of the read $(x, 0)$ at
center $0$ in rational arithmetic and emits `Max.Whitney.FanConstantOneData`. It
asserts that its patch cross Grams at the centers $(1/3, 2/5)$ and
$(3/5, 1/3)$ equal `fanMassF`, `fanMassG` and `crossGF` of
`Max.Whitney.WhitneyDriftTableData`, that its exterior Schur complement and
boundary load equal those computed from `fullMass`, `fullLoad`,
`squareMassA` and `startSection` there, and that the outside block equals
`outsideMass`. The corner tables have a separate geometry obligation.

`Tables G f b g` says that fields $b_{i,k}$ of a real inner product space
and a read $g$ realize the diagonal blocks of the table $G$, its blocks
$(i + 1, i)$ for every $i$ modulo four, and the load $f$ against the
fields of center $0$. For a finite-dimensional subspace $X$, `mesh X b i`
is the orthogonal projector onto $X + \mathrm{span}(b_i)$. Write $P$ and
$Q$ for the orthogonal projections onto $X + \mathrm{span}(b_0)$ and onto
$X$, $W$ for the word map and $L$ for the loss.

In `constant_one_fails`, $b$ and $g$ realize the middle tables, with
centers $(1/2, 1/2)$, $(1/4, 3/4)$, $(1/4, 1/4)$ and $(3/4, 3/4)$, and
every $b_{i,k}$ is orthogonal to $X$. For the word with targets `mesh` at
the centers $1, 2, 3, 2, 3, 0$ and the input
$x = b_{0,0} + b_{0,1}/2 - b_{0,2}/16 + 7 b_{0,4}/16$, which `mesh X b 0`
fixes, $|\langle g, Wx - x\rangle| > \|Pg - Qg\|\sqrt{2L(x)}$. In
`constant_one_fails_corner`, $b$ and $g$ realize the corner tables, with
centers $(1/4, 1/4)$, $(3/4, 1/4)$, $(1/4, 3/4)$ and $(3/4, 3/4)$, and
every $b_{i,k}$ is orthogonal to $X$. For the targets
$1, 2, 3, 0, 3, 0, 3, 0$ and the input $x = Pg - Qg$, which `mesh X b 0`
fixes, $|\langle g, Wx - x\rangle| > \|x\|\sqrt{2L(x)}$. The proof is
`negative_return_refutes`: if $x$ is the orthogonal projection of $g$
onto a subspace $K$, $Wx \in K$ and $\langle x, Wx\rangle < 0$, then
$|\langle g, Wx - x\rangle| > \|x\|\sqrt{2L(x)}$. `starProjection_sup`
identifies $Pg - Qg$ with the projection of $g$ onto
$\mathrm{span}(b_0)$. The kernel checks the normal equations of every step
through orbit tables, the symmetry of both tables and the final rational
inequalities.

`Max.Whitney.FanConstantOneModel` constructs fields that realize both tables. The
space is `EuclideanSpace ℝ (Option (Fin r))`, with $r = 14$ for the middle
tables and $r = 16$ for the corner tables. The field $b_{i,k}$ has
coordinate $0$ at `none` and $L_{5i+k,m}\sqrt{d_m}$ at $m$, where
$L\,\mathrm{diag}(d)\,L^\top$ is the Gram and $d > 0$, both checked by the
kernel. $X$ is the span of the unit vector at `none`, and the read is the
projected read plus that unit vector. `model_constant_one_fails` and
`model_constant_one_fails_corner`
state the two theorems for these models with no hypothesis left. The
models realize the tables; they are not the Whitney fan.

`Max.Whitney.FanConstantOneControls` contains two controls. In
`corner_one_lap_holds`, for the first four targets $1, 2, 3, 0$ of the
corner word and the same input, the bound holds; it fails for the whole
word of eight targets at the same input. Lean does not examine the words
of five, six or seven targets.
`middle_eta_sq` gives $\|Pg - Qg\|^2 = 187/4788$ for the middle tables.
Computed outside Lean with rational arithmetic and not checked by Lean, the
ratio of $\langle g, Wx - x\rangle^2$ to $\|Pg - Qg\|^2\,2L(x)$ is about
$1.00758$ for the middle word at its input and about $1.03686$ for the
corner word at its input.

#### Fan centre instance: exact gain

`Max.Whitney.FanCenterGain` assumes fields $b_{i,k}$ and a read $g$ that realize
the middle tables of `Max.Whitney.FanConstantOneData`
(`Tables middleGram middleLoad b g`). Let $V$ be the span of the fields
$b_{0,k}$ of center $0$, $\hat g$ the orthogonal projection of $g$ onto
$V$, and `comb b i c` the combination $\sum_k c_k b_{i,k}$. The letters
are `centerV b`, the projection onto $V$, `centerY b`, the projection
onto the span of `aV b` and `a2V b`, and `centerY' b`, the projection
onto the span of `bV b` and `b2V b`. These four vectors are the
combinations of the fields of center $0$ with coefficients
$(-4, -1, 2, 1, 0)$, $(0, -1, 0, 1, 0)$, $(-4, -2, 1, 0, -1)$ and
$(0, 0, -1, 0, 1)$. By `facts`, `aV b` is orthogonal to `a2V b` and
`bV b` to `b2V b`, with squared norms $22/7$ and $76/99$. By
`centerY_span` and `centerY'_span` the two planes are also spanned by
the combinations with coefficients $(-2, 0, 1, 0, 0)$, $(0, -1, 0, 1, 0)$
and $(2, 1, 0, 0, 0)$, $(0, 0, -1, 0, 1)$. By `centerY_le` the first
plane lies in $V$ and in the span of the fields of center $3$, and by
`centerY'_le` the second lies in $V$ and in the span of the fields of
center $1$. Lean does not check that zigzag words of the square fan
converge to the projections onto these planes.

By `center_eta_sq`, $\|\hat g\|^2 = 187/4788$. `center_read_sq_le`: for
every word $w$ whose letters are `centerV b`, `centerY b` or
`centerY' b` and every $x \in V$,
$\langle g, Wx - x\rangle^2 \le (12033/10285)\,\|\hat g\|^2 \cdot 2L(x)$.
The proof deletes the letters `centerV b`, reduces the word by
`alternation_normal_form`, and applies `StorageCertificate.read_sq_le`
to `centerCertificate`. Its seven nodes are a start node, one node after
each first letter, two further nodes after the first letter
`centerY' b`, and a two-node cycle on the multiples of `aV b` and of
`bV b`; its storages are rational quadratic forms. `supply_line_a` and
`supply_line_b` give the supplies of the steps between the two lines.
By `center_sharp`, the bound is an equality for the word
$[$`centerY b`, `centerY' b`$]$ at `comb b 0 sharpY` and for
$[$`centerY' b`, `centerY b`$]$ at `comb b 0 sharpZ`, with read $573$
and $2L(x) = 7185420$ in both cases. By `center_even_refutes`, for every
$k \ge 1$ both alternations of $2k$ letters violate the bound with
constant one at the input $\hat g$. By `center_odd_one`, every
alternation of odd length satisfies it on $V$.
`model_center_read_sq_le` and `model_center_sharp` state the bound and
its equality case for `middleFields` and `middleRead` of
`Max.Whitney.FanConstantOneModel`.

In `Max.Whitney.FanCenterGainControls`, `start_storage_le_Y` and
`start_storage_le_Y'` show that the constants $3/440$ and $49/1320$
that `centerCertificate` stores after the first letter are the largest
that the step from the start storage $(191/4180)\lambda^2$ allows at
every input of $V$. `memory_two_impossible` shows that no nonnegative
quadratic storages on the two lines satisfy both steps of a two-node
cycle together with the steps that enter it right after two letters
from constant storages at most $3/440$ and $49/1320$. The cycle forces
the coefficients of $\lambda^2$ to agree, and the two entries force them
to be $13/2310$ and $1/990$. Lean does not derive these conditions from
a `StorageCertificate`.

`jump_two_letter` adds the projection `centerYpp b` onto the span of
`comb b 0 eC` and `a2V b`, where `eC` adds
$(\mathtt{middleProjection} + \mathtt{aC}/132)/100$ to the coefficients
`aC` of `aV b`. By `read_projection` and `centerY_read`, the
coefficients `middleProjection` and $-\mathtt{aC}/132$ give $\hat g$ and
its projection onto the first plane. For the word
$[$`centerY b`, `centerYpp b`$]$ at `comb b 0 jumpC` the squared read is
$27389451817/13757233017$ times $\|\hat g\|^2 \cdot 2L(x)$ with positive
loss, and by `jump_exceeds` this factor exceeds $199/100$. By
`jump_near` the squared cosine between `aV b` and `comb b 0 eC` is
$73568000/73568091$. This is a single fixture, and `model_jump_exceeds`
states `jump_exceeds` for the model.

#### Fan bridge alphabet: a bound for every word

`Max.Whitney.FanBridgeGain` uses the notation of `Max.Whitney.FanConstantOne`: fields
$b_{i,k}$ and a read $g$ that realize the middle tables, every field in
$X^\perp$ for a finite-dimensional subspace $X$, and the projector
`mesh X b i` onto $X + \mathrm{span}(b_i)$. The letters are the centers
$0 = (1/2, 1/2)$, $1 = (1/4, 3/4)$ and $3 = (3/4, 3/4)$. `Tables` carries
only the diagonal blocks and the blocks of cyclically adjacent centers;
centers $1$ and $3$ are not adjacent, so the theorems that use the direct
step between them take the block $(3, 1)$ of `middleGram` as the
hypothesis `cross31`. `model_cross31` proves it for the fields
`middleFields` of `Max.Whitney.FanConstantOneModel`.

The kernel computes the coordinate matrices of the steps from center $1$
to center $3$, directly and through center $0$, from the tracked tables
by Gauss-Jordan elimination over $\mathbb{Q}$, checks their normal
equations, and checks an exact factor $LDL^\top$ with positive $D$ of
$(10/13)^2 G_{11} - N^\top G_{33} N$ for both. So `direct_bound` and
`centre_bound` give $\|P_3 z\| \le (10/13)\|z\|$ and
$\|P_3 P_0 z\| \le (10/13)\|z\|$ for $z$ in the span of $b_1$, and
`direct_bound_back`, `centre_bound_back` give the same from the span of
$b_3$ to the span of $b_1$.

`bridge_contraction`: if every letter of $w$ is $0$, $1$ or $3$ and both
$1$ and $3$ occur, then $\|Wy\| \le (10/13)\|y\|$ for every
$y \in X^\perp$. `bridge_read_sq_le`: if moreover $x$ and $Wx$ lie in
$K = \mathrm{span}(b_s)$, every read $r$ has
$\langle r, Wx - x\rangle^2 \le (23/3)\|P_K r\|^2\,2L(x)$.
`bridge_read_sq_le_center`: for every word over $0$, $1$, $3$ and every
$x$ with $x$ and $Wx$ in the span of $b_0$,
$\langle g, Wx - x\rangle^2 \le (23/3)(187/4788)\,2L(x)$, where
$187/4788$ is the squared norm of the projection of $g$ onto that span
(`bridge_eta_sq`); words with letters $0$ and one other center use
`two_targets_bound`.

`bridge_constant_one_fails`: for the word with targets at the centers
$1, 0, 1, 0, 1, 0, 3, 0, 3, 0, 3, 0$ and the input
$x = b_{0,0} + b_{0,1}/2 + b_{0,4}/2$, which `mesh X b 0` fixes,
$\|P g - Q g\|\sqrt{2L(x)} < |\langle g, Wx - x\rangle|$, with $P$ and $Q$
the projectors onto $X + \mathrm{span}(b_0)$ and onto $X$. The kernel
computes the orbit of $x$ from the tables. The `model_` theorems state
`bridge_read_sq_le_center` and `bridge_constant_one_fails` for the fields
and read of `Max.Whitney.FanConstantOneModel`: the tables, `cross31` and the
orthogonality are proved there, and the conditions on the letters, on $x$
and on $Wx$ remain. The physical square fan instance below uses
`Max.WhitneyFanGeometry.tables` and `block_31_inner` to tie the middle Gram
and the cross block to the Whitney fields.

From `proofs/`, run

```sh
lake build Max.Whitney.FanBridgeGain
```

#### Square fan tables from the Whitney fields

`whitney-fan-geometry.py` uses only the Python standard library. Fan $i$
is the mesh of $[-1,2]^2$ with the eight outer unit squares split from
southwest to northeast and the unit square split into four triangles
from the center $s_i$ of the middle fixture, $s_0, \dots, s_3 =
(1/2,1/2)$, $(1/4,3/4)$, $(1/4,1/4)$, $(3/4,3/4)$; it has 20 faces and
36 edges. The common space is spanned by the Whitney fields of the 28
edges off the unit square and by $(1,0)$, $(0,1)$, $(-y,x)$, and the
representatives are the fields of the edges $01, 04, 14, 24, 34$. For
the overlays of fans $10$, $21$, $32$, $03$, $20$ and $31$ the script
intersects every pair of triangles by vertex enumeration and an exact
convex hull. It asserts that every child lies in its two parents, that
every two children and every two faces of a fan are separated by an edge
line of one of them, and that the children of every parent have its
area. With Whitney fields evaluated pointwise and the three edge-midpoint
rule it computes the projection coefficients `coef` and the affine
pieces of the active fields, asserts that the active fields are
orthogonal to the common fields, and asserts that the blocks
$(i,i)$, $(i+1,i)$, $(2,0)$, $(3,1)$ and the load equal the middle Gram
and load of `fan-constant-one-tables.py`, which it runs from source and
compares in memory. `--check-lean` compares
`Max.Whitney.WhitneyFanGeometryData` byte for byte.

`Max.Whitney.AffinePieceField` assembles fields from rational affine pieces on a
certificate: integrals of their dot products are rational sums over the
children, interpolants of equal vertex samples agree almost everywhere,
pieces with the vertex samples of a Whitney field give that field, and
classes in two copies of $L^2$ respect almost-everywhere linear
combinations.

In `Max.Whitney.WhitneyFanGeometryCertificates` the certificates come from
`Certificate.ofMesh` and `Certificate.ofEdgeChecks`, whose premises are
kernel-checked for these `Fin`-indexed meshes. The kernel also checks the
vertex samples of the common and active pieces
(`Max.Whitney.WhitneyFanGeometryTie`), the vanishing of the sum of dot-product
integrals over the overlay children for each pair of active and common fields
(`Max.Whitney.WhitneyFanGeometryOrthogonalLow`,
`Max.Whitney.WhitneyFanGeometryOrthogonalHigh`), and the rational blocks and
load (`Max.Whitney.WhitneyFanGeometryBlocks`). In `Max.Whitney.WhitneyFanGeometry`,
`center_eq`, `edge_oriented`, `repEdge_spec` and `extEdge_spec` state the
centers and the edges used, `common a` and `representative i k` are
classes of Whitney fields and of the global fields, `activeField i k` is
`representative i k` minus `∑ a, coef i k a • common a`,
`activeField_orthogonal` puts it in the orthogonal complement of
`commonSpace`, and `activeField_eq_projection` writes it as the
representative minus its projection onto `commonSpace`. `tables :
FanConstantOne.Tables middleGram middleLoad activeField read` with `read`
the class of $(x,0)$, and `block_31_inner` and `block_20_inner` give the
blocks $(3,1)$ and $(2,0)$.

The instances take `X = commonSpace`, `b = activeField` and `g = read`,
and finite dimension of `commonSpace` is an instance.
`whitney_constant_one_fails` and `whitney_bridge_constant_one_fails` are
`FanConstantOne.constant_one_fails` and
`FanBridgeGain.bridge_constant_one_fails`: `tables` and
`activeField_orthogonal` are supplied, and the statements fix their words
and inputs. `whitney_center_read_sq_le` is
`FanCenterGain.center_read_sq_le` with `tables` supplied; the letters of
the word must be the three projections of that file and $x$ must lie in
the span of `activeField 0`. `whitney_center_sharp` is
`FanCenterGain.center_sharp` with `tables` supplied.
`whitney_bridge_read_sq_le` and `whitney_bridge_read_sq_le_center` are
`FanBridgeGain.bridge_read_sq_le` and
`FanBridgeGain.bridge_read_sq_le_center` with `tables`, `block_31_inner`
as `cross31` and `activeField_orthogonal` supplied; the letters must be
$0$, $1$ or $3$ (for the first, both $1$ and $3$ must occur), and $x$
and $Wx$ must lie in the span of the fields of one center (center $0$ for
the second). By `perturbed_refuted` the inner product behind entry
$(0,0)$ of block $(1,0)$ is not that entry raised by $10^{-6}$, and by
`wrong_children` the faces of fan $1$ do not all lie in the faces of fan
$0$ with the same index.

`whitney-fan-space.py` solves for each edge unit vector in the 36
columns given by the exterior fields, the three global fields and the
five representatives. `Max.Whitney.WhitneyFanSpaceChecks` checks the resulting
rational coefficients against oriented edge integrals.
`Max.Whitney.WhitneyFanSpaceFields` relates these integrals to the assembled
Whitney fields on each fan. `Max.WhitneyFanSpace.whitneySpace_eq` then
identifies `commonSpace ⊔ span (activeField i)` with the span of the 36
Whitney edge fields of fan $i$. This identifies the projections used in
`FanConstantOne.mesh` on these four meshes. The Gram separator gives
`fan1_edge_not_mem`, which places the field of edge `01` of fan `1`
outside the Whitney space of fan `0`. The corner tables and the diamond
strip still have separate geometry obligations. An application to a
remeshing sequence needs the corresponding mesh, read and word.

From `proofs/`, build the modules one at a time in dependency order. The
subshell stops at the first failure and returns its status; one module
at a time because several modules peak near 7 GB and Lake elaborates
independent modules concurrently.

```sh
(for m in WhitneyFanGeometryData AffinePieceField \
    WhitneyFanGeometryCertificates WhitneyFanGeometryTie \
    WhitneyFanGeometryOrthogonalLow WhitneyFanGeometryOrthogonalHigh \
    WhitneyFanGeometryBlocks WhitneyFanGeometry WhitneyFanSpaceData \
    WhitneyFanSpaceChecks WhitneyFanSpaceFields WhitneyFanSpace; do
  lake build "Max.Whitney.$m" || exit "$?"
done)
```

From the repository root, check both generators against the Lean data.

```sh
python3 -E -S -B proofs/whitney-fan-geometry.py --check-lean
python3 -E -S -B proofs/whitney-fan-space.py --check-lean
```

Measured with `/usr/bin/time -l lake env lean` on each file (wall time,
peak memory, on a loaded machine): `Max.Whitney.WhitneyFanGeometryData` 10 s,
3.2 GB; `Max.Whitney.AffinePieceField` 4.3 s, 3.2 GB;
`Max.Whitney.WhitneyFanGeometryCertificates` 107 s, 4.7 GB;
`Max.Whitney.WhitneyFanGeometryTie` 130 s, 6.5 GB;
`Max.Whitney.WhitneyFanGeometryOrthogonalLow` 123 s, 6.7 GB;
`Max.Whitney.WhitneyFanGeometryOrthogonalHigh` 199 s, 6.6 GB;
`Max.Whitney.WhitneyFanGeometryBlocks` 160 s, 6.3 GB; `Max.Whitney.WhitneyFanGeometry`
12 s, 3.4 GB.

#### Whitney drift tables

`proofs/whitney-drift-tables.py` uses only the Python standard library. It
rebuilds every table of the generated module `Max.Whitney.WhitneyDriftTableData` in
exact rational arithmetic from the stated geometry: lowest-order Whitney edge
fields with every edge free, edges oriented from the smaller vertex
identifier to the larger and listed in lexicographic order, and exact
triangle moments on exact overlay polygons. It also asserts the solves,
residual orthogonality, squared norms, section ratio, diagonal dominance,
inverses and skew entry that the check modules state. With `--check-lean` it
compares the generated module byte for byte, and `verify.sh` runs that
comparison when the proofs are present. Lean checks identities among the
literal tables, not the geometry.

The centered diamond has vertices $(0,0)$, $(1/2,1/2)$, $(0,1)$,
$(-1/2,1/2)$, fan center $(0,1/2)$, and eight edges. In `diamond_residual`
the tabled representative plus a combination of five coarse columns solves
the diamond mass system for the load of $(x,0)$, and the representative is
mass orthogonal to those columns. The coarse columns hold the fan edge
integrals of the Whitney fields of the coarse split $(0,1,3)$, $(1,2,3)$.
`diamond_eta_squared` gives its squared mass norm $17/1152$, and
`diamond_mass_lower` gives the diamond mass the lower bound $I/6$, so the
representative is the mass orthogonal residual of the load solution from the
coarse columns.

The nine-square mesh on $[-1,2]^2$ has template A inside, 18 triangles and
33 edges. `start_section_eq` identifies the section table with the
coordinate injection of the five template A edges, `extension_mass_of_section`
identifies the extension table $E$ with the full mass pulled back through it,
and `extension_mass_split` writes $E$ as the template A mass $M_A$ plus the
outside-carrier table.
`section_norm_sq_le_three` checks $3M_A - E \succeq 0$, and
`section_norm_sq_attained` gives a field $q$ with
$q^\top E q = 3\,q^\top M_A q$ and $q^\top M_A q = 1/3$. With
$M_A \succeq I/6$ from `square_mass_lower`, $3$ is the largest ratio of the
two forms on nonzero fields. `full_mass_lower` checks $M \succeq I/6$ for
the full mass $M$. The registered columns are the unit columns of the 28 edges
outside template A and the edge integrals of $(1,0)$ and $(0,1)$. The
intersection columns are the same 28 unit columns and the section image of
the template A edge integrals of $(1,0)$, $(0,1)$ and $(-y,x)$. In
`registered_residual` and `intersection_residual`, the tabled representative
plus a tabled combination of the 30 registered columns, or of the 31
intersection columns, solves the full mass system for the load of $(x,0)$,
and the representative is mass orthogonal to each set of columns.
`exterior_eta_squared` gives its squared mass norm $1/5544$.

The square fans F and G have centers $(1/3,2/5)$ and $(3/5,1/3)$. For the
standalone word A → F → G → A, `solve_F`, `solve_G` and `solve_return`
check the three mass solves by multiplication. With the tabled masses
$M_A$, $M_F$, $M_G$ and cross Grams $B_{FA}$, $B_{GF}$, $B_{AG}$,
`return_unique` uses left-inverse witnesses to show that
$M_F X_F = B_{FA}$, $M_G X_G = B_{GF} X_F$ and $M_A R = B_{AG} X_G$ imply
that $R$ is the tabled return. `return_skew`
gives the $(0, 1)$ entry of $M_A T - T^\top M_A$ for the tabled return $T$
as
$3866672483526315677125509281036505/37921796618513381798332256731199012864$.
It is positive, so `return_not_self_adjoint` shows that $T$ is not
self-adjoint in $M_A$.

The identities are spread over `Max.Whitney.WhitneyDriftDiamondChecks`,
`Max.Whitney.WhitneyDriftSectionChecks`, `Max.Whitney.WhitneyDriftMassChecks`,
`Max.Whitney.WhitneyDriftSolutionChecks`, `Max.Whitney.WhitneyDriftResidualChecks` and
`Max.Whitney.WhitneyNonretracedReturnChecks`, which import no positive semidefinite
theory. `Max.Whitney.WhitneyDriftTableChecks` turns their symmetry and diagonal
dominance checks into the positive semidefinite statements. Each matrix
reads its entries from a literal list of rows. Built after its dependencies
on the development machine, each of these modules and the data module took
at most about 6 s and about 2.2 GB of resident memory.

From `proofs/`, run

```sh
python3 -E -S -B whitney-drift-tables.py --check-lean
lake build Max.Whitney.WhitneyDriftTableChecks Max.Whitney.WhitneyNonretracedReturnChecks
```

#### Diamond ledger fixture

`Max.Remeshing.RemeshingProjectionLedgerForm` gives sufficient conditions for the
static pair certificate of `Max.Remeshing.RemeshingProjectionLedger`. In
`pairCertificate_of_form`, a weight $a > 0$ and the inequality
$a\langle e, y - Py\rangle^2 + \lVert y\rVert^2/a \le 2c\lVert y - Py\rVert^2$
for every field $y$ fixed by the source and orthogonal to the common space,
with $P$ the target, give the certificate with coefficient $c$. In
`pairCertificate_of_coordinates`, a family $\psi$ whose combinations include
every such field, with Gram matrix $G$, Gram matrix $D$ of the target
residuals of $\psi$, and reads $h$ by $e$ of those residuals, gives the same
certificate when $a > 0$ and $2cD - a\,hh^\top - G/a$ is positive
semidefinite. `pairCertificate_mono` raises the coefficient, and
`pairCertificate_of_fixed_read` gives the certificate with every coefficient
$c \ge 0$ when the target fixes the read.

The former `whitney-diamond-ledger-tables.py` generator used the stated
geometry and exact rational arithmetic to produce the literal tables of
`Max.Whitney.WhitneyDiamondLedgerData` for the word $0 \to 1/16 \to 1/8 \to -1/16 \to 0$.
Mesh $k$ is the diamond fan with vertices $(0,0)$, $(1/2,1/2)$, $(0,1)$,
$(-1/2,1/2)$ and center $(t_k,1/2)$, $t_k = 0, 1/16, 1/8, -1/16$, with
lowest-order Whitney edge fields. The script computes the masses, the cross
Grams on exact overlay polygons, the loads of the observable $(x,0)$, the
coarse basis of the split $(0,1,3)$, $(1,2,3)$, and the certificates: reduced
row echelon active bases with coordinate splittings, target solves, step
Grams, residual Grams and read increments, step transfers, the return, a
return witness, and $LDL^\top$ factors. The step weights $41249/996$,
$41195/933$ and $48801/959$ and the step coefficients are declared constants,
and the script asserts that each weighted form has an unpivoted $LDL^\top$
factorization with positive pivots. It asserts every identity that the check
modules state, and `--check-lean` compares the data module byte for byte.
`Max.Whitney.WhitneyDiamondLedgerSteps`, `Max.Whitney.WhitneyDiamondLedgerCoarseChecks`,
`Max.Whitney.WhitneyDiamondLedgerTransferChecks` and
`Max.Whitney.WhitneyDiamondLedgerReturnChecks` check those identities with the kernel.

`Max.Whitney.WhitneyDiamondLedger` works in any real inner product space. `Tables φ g`
assumes that the fields `φ k i`, mesh $k$ and edge $i$, have the four literal
mesh Gram tables, the four literal cross Gram tables between consecutive
meshes $k + 1$ and $k$, with mesh 0 following mesh 3, and the literal mesh 0
to mesh 2 cross Gram table, and that the reads of `g` against the mesh 0
fields are the literal loads. The word $W$ projects onto the spans of meshes
1, 2, 3 and 0, and the common space is spanned by the mesh 0 combinations of
the coarse basis. For `Tables φ g` and `v ∈ span (φ 0)`, `closed_read_le`
gives $|\langle g, Wv - v\rangle| \le 2 \cdot (1247/10000) \sqrt{2L(v)}$,
with $L$ the loss of the word, through `closed_read_le_of_pairs` with $q = 0$.
The first three steps are certified by `pairCertificate_of_coordinates` with
coefficients $1247/10000$, $11/100$ and $397/10000$ and the tabled weights and
$LDL^\top$ factors, and `pairCertificate_mono` raises the second and third to
$1247/10000$. The last step, back to mesh 0, is certified by
`pairCertificate_of_fixed_read`, since its target fixes the projection of `g`
onto mesh 0. The common space lies in meshes 1, 2 and 3 because the distance
Gram of the coarse combinations vanishes.

For the tabled return $T$ in mesh 0 coordinates, with
$D = M_0 - T^\top M_0 T$ and defect covector $d = (T - 1)^\top f_0$,
`least_return_coefficient` shows that
$C_*^2 = 236966273225979319586406982289158133/44371057543447633752404805882360522912$
is the least nonnegative $C$ with $(d^\top x)^2 \le C\,x^\top D x$ for every
rational $x$. `sharp_lt_ledger` gives
$C_*^2 < (2 \cdot 1247/10000)^2 = 1555009/25000000$. For `Tables φ g`, the
word acts on mesh 0 combinations by $T$, the product of the four step
transfers, and `sharp_return` shows that $C_*^2$ is the least nonnegative $C$
with $\langle g, Wv - v\rangle^2 \le C \cdot 2L(v)$ for every $v$ in the span
of mesh 0. So the squared ledger coefficient exceeds the least coefficient on
this word. For `Tables φ g`, `word_skew` gives
$\langle φ_{0,0}, Wφ_{0,4}\rangle - \langle Wφ_{0,0}, φ_{0,4}\rangle = -12354048/70887928897$,
the $(0, 4)$ entry of $M_0 T - T^\top M_0$ in `return_skew`, so the word is not
self-adjoint on the span of mesh 0.

Lean constructs no fields that satisfy `Tables`, and the theorems about fields
assume it. The script, not Lean, computes the tables from the geometry. Lean
checks that the read coefficients $e$ in `representative` satisfy
$e^\top M_0 = f_0^\top$ (`representative_load`), so for `Tables φ g` they are
the mesh 0 coefficients of the projection of `g` (`base_read`). The script
asserts $X_0^\top f_0 = 0$ for the mesh 0 coarse basis $X_0$; for `Tables φ g`
this says that `g` has zero projection onto the common space. Lean does not
check it, and the certificates do not use it.
`WhitneyDriftTableChecks.diamond_eta_squared`, in
`Max.Whitney.WhitneyDriftDiamondChecks`, gives the squared mass norm $17/1152$ for the
tables `diamondRepresentative` and `diamondMass` of `Max.Whitney.WhitneyDriftTableData`,
whose entries are those of `representative` and `mass0`.

Each matrix reads its entries from a literal list of rows, and the four check
modules import no positive semidefinite theory. In one run on the development
machine, each module built alone after its dependencies, the data module took
about 3 s and 1.7 GB of resident memory, each check module at most about 6 s
and 2.1 GB, and `Max.Remeshing.RemeshingProjectionLedgerForm` and
`Max.Whitney.WhitneyDiamondLedger` about 4 s and 5 s and 3.0 GB each. Compiling their
dependency `Max.Remeshing.RemeshingProjectionLedger` alone peaks at about 3.0 GB.

From `proofs/`, run

```sh
lake build Max.Remeshing.RemeshingProjectionLedgerForm Max.Whitney.WhitneyDiamondLedger
```

#### Remesh step certificate replay

`crate::ledger_step::verify` admits one step of a projection word in active
coordinates. It takes the Gram table $G$ of the active fields, the Gram table
$D$ of their target residuals, the reads $h$ of those residuals, a weight
$a > 0$, a coefficient $c \ge 0$ and a factor $L$, $d$ with unit
lower-triangular $L$. Tables carry `i128` numerators over one positive `u64`
denominator, and the dimension is between 1 and 8. Replay accepts when every
pivot is nonnegative and every row of
$E = 2cD - a\,hh^\top - G/a - L\,\mathrm{diag}(d)\,L^\top$, cleared of
denominators, satisfies $E_{ii} \ge \sum_{j \ne i} |E_{ij}|$. It reports the
first failure in the order dimension, table lengths, symmetry of $G$ and then
of $D$, unit lower pattern of $L$, pivot signs, and rows of $E$. Signed
512-bit words hold the intermediates, and one of magnitude $2^{512}$ or more
is a refusal.

`Max.Arithmetic.LedgerStepModel` states `check`, a hand-written reference model of this
checker over the same integer encoding, with its declarations in the namespace
`Max.LedgerStepReplay`. Its `word` refuses at $2^{512}$, and `check` and its
helpers mirror the functions and loops of `src/ledger_step/kernel.rs`. In
`Max.LedgerStepReplay`, `posSemidef_of_check` shows that acceptance by `check`
makes the decoded $2cD - a\,hh^\top - G/a$ positive
semidefinite over every field with a linear order, a trivial star and a star
order, such as $\mathbb{Q}$ and $\mathbb{R}$. The decoded $E$ is symmetric and
diagonally dominant, and $L\,\mathrm{diag}(d)\,L^\top$ has nonnegative pivots;
the proof does not use the unit lower pattern. `pairCertificate_of_check`
passes the real case to `pairCertificate_of_coordinates`. The pair then has
the static certificate with coefficient $c$ when $G$, $D$ and $h$ are the Gram
table of a family $\psi$, the Gram table of its target residuals and their
reads, and the combinations of $\psi$ include every field fixed by the source
and orthogonal to the common space. These relations are hypotheses.

`first_accepted`, `second_accepted` and `third_accepted` check by kernel
reduction that `check` accepts the steps `first`, `second` and `third` of the
generated module `Max.Arithmetic.LedgerStepReplayData`, with weights $41249/996$,
$41195/933$ and $48801/959$ and coefficients $1247/10000$, $11/100$ and
$397/10000$. By `first_decodes`, `second_decodes` and `third_decodes`, their
decoded $G$, $D$, $h$, weights and coefficients are `gram0`, `residual0`,
`increments0`, `weight0` and `coefficient0` of
`Max.Whitney.WhitneyDiamondLedgerData` and the corresponding tables for steps 1
and 2. Their $L$ and $d$ are rounded to multiples of $2^{-24}$
from the exact factors of a shifted form, by the rule in the docstring of
`first`: the kernel takes 64-bit denominators, and the exact factors of these
steps need larger ones. The same integer literals are generated into
`src/replay/ledger_step/diamond.rs`, which `src/replay/ledger_step.rs`
includes as a module. `diamond_posSemidef` applies `posSemidef_of_check` to
the three steps over $\mathbb{Q}$. `first_low_pivot` rejects the generated
`firstLow`, the first step at $c = 623/5000$ with the factors that the
generator computes as the rounded exact factors of its $W$; their last pivot
is negative. Lean checks the refusal, not that $W$ is indefinite.
`first_raised_pivot` rejects the first step after raising its last pivot by
$1000 \cdot 2^{-24}$, through dominance in row 2. `full_accepted` accepts a
constructed step of dimension 8, and `full_last_row` rejects it in row 7
after lowering its last diagonal entry.

The `ledger-step` profile of `max-proof-extract` captures the implementation
`crate::ledger_step::verify`, the accessors of `Admitted` and everything they
call into `Max.Generated.LedgerStepSource`, which declares no axioms. The capture binds
each `NonZeroU64` read to the projection of a `u64` value that carries a proof
that it is nonzero, after checking the pinned getter, the inner niche layout
and that the only getter calls are the eight in `verify`. It reads `rust-src`
from the pinned nightly sysroot to check the transparent outer `NonZero`
declaration. The native extractor performs these checks. The binding remains
an assumption of the proof.

`Max.Arithmetic.LedgerStepCaptureWordsBase` reads extracted tables as a model step with
`decode`, which decodes a zero denominator as one, and maps extracted results
to model results with `verdict`. `Positive t` says that every denominator and
the weight numerator of `t` are nonzero, as the `NonZeroU64` fields of the
public `Step` guarantee. For such `t`, `check_spec` gives
`verdict (ledger_step.kernel.check t) = some (check (decode t))`: the extracted
kernel returns the model's verdict, error for error. `check_of_source` turns an
extracted acceptance into `check (decode t) = .ok ()`. In
`Max.Arithmetic.LedgerStepCaptureCertificate`, `posSemidef_of_source` and
`pairCertificate_of_source` combine this with `posSemidef_of_check` and
`pairCertificate_of_check`. The pair certificate keeps the span, Gram, residual
and read hypotheses of `pairCertificate_of_check`.

`Max.Arithmetic.LedgerStepCaptureVerify` reads an extracted public step `s` as the
kernel tables that `verify` builds with `tablesOf`, and as a model step with
`decodeStep`. `positive_tablesOf` derives `Positive (tablesOf s)` from the
nonzero fields, so `verify_spec` has no positivity hypothesis:
`publicVerdict (ledger_step.verify s) = some (check (decodeStep s))`, where
`publicVerdict` maps an accepted result to `.ok ()` and an error to the
decoded model error. `verify_admits_step` shows that an accepted result wraps
`s`, and `verify_accessors` that its `coefficient`, `dimension` and `step`
return `s.coefficient`, `s.dimension` and `s`. `check_of_verify` turns an
accepted result into `check (decodeStep s) = .ok ()`. In
`Max.Arithmetic.LedgerStepCaptureVerifyCertificate`, `posSemidef_of_verify` and
`pairCertificate_of_verify` combine this with `posSemidef_of_check` and
`pairCertificate_of_check`. Besides acceptance, the pair certificate keeps
only the span, Gram, residual and read hypotheses.

`Positive` cannot be dropped from `check_spec`, which is about the kernel
alone. In `Max.Arithmetic.LedgerStepCaptureControls`, `zeroPivot`
has $D = [[1, 2], [2, 1]]$, $G = 0$, $h = 0$, $a = 1$, $c = 1/2$, $L = I$ and
zero pivots over the pivot denominator $0$, so $W = [[1, 2], [2, 1]]$, which is
indefinite. `zero_pivot_accepted` shows that the extracted kernel accepts it:
the zero denominator makes the factor multiplier zero and the pivots are zero,
so every cleared residual entry is zero. `zero_pivot_model` shows that the
model, which decodes the denominator as one, rejects it in row 0. By
`positive_tablesOf`, `tablesOf` never yields a zero denominator.

The words are proved against integer arithmetic in
`Max.Arithmetic.LedgerStepCaptureWordsCore`, `Max.Arithmetic.LedgerStepCaptureWordsAdd` and
`Max.Arithmetic.LedgerStepCaptureWordsMul`, the kernel functions against the model in
`Max.Arithmetic.LedgerStepCaptureChecks`, `Max.Arithmetic.LedgerStepCaptureEntries` and
`Max.Arithmetic.LedgerStepCaptureRows`, with shared facts in `Max.Arithmetic.LedgerStepCaptureIndex`,
the composition in `Max.Arithmetic.LedgerStepCaptureSound`, and the public entry in
`Max.Arithmetic.LedgerStepCaptureVerify`.

Built alone after its dependencies on the development machine, each of these
modules took at most about 12 s. `Max.Arithmetic.LedgerStepModel` used about 1.5 GB of
resident memory, the generated source and each capture module at most about
2.3 GB, and `Max.Arithmetic.LedgerStepReplay`, `Max.Arithmetic.LedgerStepCaptureCertificate` and
`Max.Arithmetic.LedgerStepCaptureVerifyCertificate` about 3.2 GB. The generated
`Max.Arithmetic.LedgerStepReplayData` took about 2 s and 1.4 GB.

From the repository root, run, with the pinned tools for the first command,

```sh
max-proof-extract check ledger-step
cargo test --locked --lib replay::ledger_step::
```

From `proofs/`, run

```sh
lake build Max.Arithmetic.LedgerStepReplay Max.Arithmetic.LedgerStepCaptureControls \
    Max.Arithmetic.LedgerStepCaptureCertificate Max.Arithmetic.LedgerStepCaptureVerifyCertificate
```

The checked-in fixtures are [the Lean replay data](Max/Arithmetic/LedgerStepReplayData.lean)
and [the Rust diamond steps](../src/replay/ledger_step/diamond.rs). Their
original Python generators are no longer in this checkout. Use the Lean
build above and the Rust replay tests to check the stored values.

The tables $G$, $D$ and $h$ use reduced common denominators. The factors
$L$ and $d$ use the fixed denominator $2^{24}$. The first three steps use
a positive shift before rounding. In the negative control `firstLow`
(`FIRST_LOW`), step 0 at $c = 623/5000$, the unshifted matrix has a
negative last pivot that stays negative after rounding. The replay tests
check both admission and refusal.

#### Ledger step completeness

`Max.Arithmetic.LedgerStepCompleteness` records what acceptance by the model `check` of
`Max.Arithmetic.LedgerStepModel` forces beyond $W \succeq 0$, over $\mathbb{Q}$, for
$W = 2cD - a\,hh^\top - G/a$ and the residual
$E = W - L\,\mathrm{diag}(d)\,L^\top$ of the decoded step. Acceptance makes
$E$ symmetric and diagonally dominant and every decoded pivot nonnegative.
These rational properties are necessary, not sufficient: `check` also
validates the encoding and refuses a replay whose cleared integers reach
$2^{512}$, so steps with equal decoded tables can get different verdicts
(the zero read controls below). `Step.formAt s c` is the decoded form with
the coefficient replaced by $c$. `pairCertificate_mono` of
`Max.Remeshing.RemeshingProjectionLedgerForm` needs only $c \le c'$, so
`pairCertificate_of_check_of_le` gives the static pair certificate with
every real coefficient $c' \ge c$ under the span, Gram, residual and read
hypotheses of `pairCertificate_of_check`; no second replay is needed.
`formAt_posSemidef_of_le` carries positive semidefiniteness of the form from
$c$ to $c' \ge c$ when the decoded $D$ is positive semidefinite.

`kernel_of_check`: if `check s` accepts and $Wv = 0$ for a rational $v$,
then $Ev = 0$, $d_k (L^\top v)_k = 0$ for every $k$, a positive
off-diagonal $E_{ij}$ forces $v_i = -v_j$, a negative one forces
$v_i = v_j$, and $v_i \ne 0$ forces $E_{ii} = \sum_{j \ne i} |E_{ij}|$.
`excess_eq_zero_of_kernel`: if moreover no entry of $v$ is zero and the
$|v_i|$ are pairwise distinct, then $E = 0$ and
$W = L\,\mathrm{diag}(d)\,L^\top$ exactly. The proof splits $v^\top E v$
into row slacks weighted by $v_i^2$ and nonnegative gaps
(`quadratic_split`, `dominant_quadratic_zero`) and does not use the unit
lower pattern of $L$.

By `lower_square_of_check`, an accepted $L$ is the identity on and above
the diagonal, so `factor_first_row` gives
$(L\,\mathrm{diag}(d)\,L^\top)_{0j} = d_0 L_{j0}$. The first pivot is
$p/p_d$ with an integer $p \ge 0$ and the pivot denominator $p_d$, and it
is at most $W_{00}$. `row_dominant_of_check`: if $W_{00}\,p_d < 1$,
acceptance forces the first row of $W$ to be diagonally dominant, because
that pivot must vanish; `entry_le_of_check` keeps one entry,
$|W_{0j}| \le W_{00}$ for $j \ne 0$.

`Max.Arithmetic.LedgerStepCompletenessVerify` restates these through `verify_spec`
for the extracted public `verify`: `pairCertificate_of_verify_of_le`,
`kernel_of_verify`, `excess_eq_zero_of_verify`, and
`row_dominant_of_verify`, which needs only $W_{00}(2^{64} - 1) < 1$
because `decodeStep_denominators_lt` bounds the decoded factor
denominators by $2^{64}$. The model `Table` takes any positive
denominator; the public `NonZeroU64` fields do not.

In `Max.Arithmetic.LedgerStepCompletenessControls`, the refusal fixtures `tiny`,
`singular` and `order` have dimension 2 and weight 1. `tiny_tables`,
`singular_tables` and `order_tables` check the $2 \times 2$ criteria for
$0 \prec D \preceq G$, under which $G$, $D$ and $h$ can be realized as Gram
data of a family; that realization is not formalized. `tiny` decodes to
$W = 3^{-42}[[1, 2], [2, 5]]$, which is positive definite with a first row
that is not diagonally dominant (`tiny_definite`). `tiny_refused`: for every
lower table and every pivot table with denominator below $3^{42}$, `check`
does not accept the tables of `tiny` with that factor. `tiny_wide_accepted`
accepts `tinyWide`, whose exact factor, with $E = 0$, has the pivot
denominator $3^{42}$, which the public type cannot hold.
`tiny_multiple_accepted` accepts a step whose $W$ is $3^{42}$ times larger,
with $L = [[1, 0], [2, 1]]$ and $d = (1, 0)$, which leave
$E = [[0, 0], [0, 1]]$.

`singular` decodes to $W = [[s, 1], [1, 1/s]]$ with $s = 2^{64} + 1$,
singular with kernel vector $(1, -s)$ (`singular_kernel`).
`singular_refused`: for every factor whose lower denominator is below $s$,
`check` does not accept. Acceptance would force $E = 0$, hence $d_0 = s$ and
$L_{10} = 1/s$, which needs a lower denominator divisible by $s$.
`rounded_singular_accepted` is the counterpart: `roundedSingular` decodes to
a singular $W$ of dimension 3 with the exact factor $L_{10} = 1/4$,
$d = (3/2, 3/2, 0)$, and the rounded factor $L = I$, $d = (1, 1, 0)$ leaves
the nonzero residual $E = [[1/2, 3/8, 0], [3/8, 19/32, 0], [0, 0, 0]]$, with
row slacks $1/8$, $7/32$ and $0$, and is accepted. $W$ annihilates the third
coordinate vector, and its leading $2 \times 2$ block is positive definite,
so its kernel is spanned by that vector, which has zero entries, and
`excess_eq_zero_of_kernel` does not apply.

`order` decodes to $W = [[3^{-41}, 3^{-22}], [3^{-22}, 3^{-2}]]$, positive
definite by `order_definite`. `order_refused`: for every factor whose pivot
denominator is below $3^{41}$, `check` does not accept. `orderSwapped` has
the tables of `order` with the two coordinates exchanged
(`order_swapped_form`), and `order_swapped_accepted` accepts it with
$L = [[1, 0], [3^{-20}, 1]]$ and $d = (1/9, 0)$, which leave
$E = [[0, 0], [0, 2 \cdot 3^{-42}]]$.

`monoStep` has $G = [[2, 3], [3, 7]]$, $D = [[2, 3], [3, 6]]$,
$h = (1, 1)$, $L = [[1, 0], [2, 1]]$ and $d = (1, 0)$. For this fixture,
`mono_accepted` accepts it at $c = 1$ with $E = 0$, and `mono_raised`
rejects the same factor in row 0 at $c = 2$: the residual there is $2D$,
which is not diagonally dominant. `mono_refactored` accepts $d = (3, 2)$
at $c = 2$, which leaves $E = [[2, 2], [2, 2]]$.

`negativeResidual` has dimension 1, $D = -1$, $G = 0$, $h = 0$ and
$c = 0$. For this fixture, `negative_residual_accepted` accepts it with
$L = 1$, $d = 0$ and rejects it in row 0 at $c = 1$, and
`negative_residual_form` shows that its form at $c = 1$ is not positive
semidefinite, so `formAt_posSemidef_of_le` needs its hypothesis on $D$.

`zeroReadOne` and `zeroReadWide` differ only in the denominator of the
zero read, $1$ against $2^{64} - 1$, and decode to the same rational
tables (`zero_read_decodes`). For these fixtures, `zero_read_accepted`
accepts the first and `zero_read_overflow` refuses the second with
`overflow`: the read denominator enters the clearing multiplier squared.

`Max.Arithmetic.LedgerStepCompletenessRounding` states `dominant_of_rounding` for
rational matrices, apart from the word bounds. Let
$W - \tau I = L\,\mathrm{diag}(d)\,L^\top$ with $0 \le d_k \le \delta$ and
$|L_{ik}| \le \Lambda$, let $|L'_{ik} - L_{ik}| \le \eta$ with a last
column of $L'$ that vanishes off the diagonal, and let $d' \le d$ with
$d_k - d'_k \le \theta$ except in the last coordinate and $0 \le \theta$.
If $n^2(\delta(2\Lambda\eta + \eta^2) + (\Lambda + \eta)^2\theta) \le \tau$,
every row of $W - L'\,\mathrm{diag}(d')\,L'^\top$ is diagonally dominant.

`boundary_rows` and `boundary_family` show that a margin of $1/(256q)$ is
not enough for the dominance test alone. For every cap $q \ge 2$, let
$b = (2q + 1)/(4q)$ and $W = [[1, b], [b, b^2 + 1/(32q)]]$, positive
definite. Then $W - \tau I = L\,\mathrm{diag}(d)\,L^\top$ with
$\tau = 1/(256q)$, $L$ unit lower with $|L_{ik}| \le 1$ and $0 \le d \le 1$,
yet no unit lower $L'$ whose subdiagonal entry has a denominator at most
$q$, with any $d' \ge 0$, leaves a diagonally dominant residual. Hence, for
$n = 2$ and $\delta = \Lambda = 1$, the margin $\tau = 1/(256q)$ does not
guarantee a dominant residual with lower denominators at most $q$, while
`dominant_of_rounding` with $\eta = 1/(2q)$ and $\theta = 1/q$ guarantees
one from the margin $4((1/q + 1/(4q^2)) + (1 + 1/(2q))^2/q)$, about $8/q$.
The word bounds of the replay are not part of this statement.

At the fixed cap $N = 2^{64} - 1$, `boundary` decodes to
$W = [[1, b], [b, \gamma]]$ with $b = (2N + 1)/(4N)$ and
$1/(64N) < \gamma - b^2 \le 2/(64N)$ (`boundary_definite`).
`boundary_shifted` gives $W - \tau I = L\,\mathrm{diag}(d)\,L^\top$ with
$\tau = 1/(256N)$, $|L_{ik}| \le 1$ and $0 \le d \le 1$, and
`boundary_refused` shows, through `boundary_rows`, that `check` accepts no
factor whose lower denominator is at most $N$. `boundary_raised_accepted`
accepts the step with $\gamma - b^2$ raised to about $32/(64N)$, with
$L = [[1, 0], [1/2, 1]]$ and $d = ((N - 1)/N, 0)$, a factor that leaves a
nonzero residual.

Built alone after their dependencies on the development machine,
`Max.Arithmetic.LedgerStepCompleteness`, `Max.Arithmetic.LedgerStepCompletenessControls` and
`Max.Arithmetic.LedgerStepCompletenessVerify` took at most about 12 s of CPU time
and `Max.Arithmetic.LedgerStepCompletenessRounding` about 28 s. They used about
3.0 GB, 3.0 GB, 3.2 GB and 3.1 GB of resident memory;
`Max.Arithmetic.LedgerStepCompletenessVerify` imports the capture.

From `proofs/`, run

```sh
lake build Max.Arithmetic.LedgerStepCompleteness Max.Arithmetic.LedgerStepCompletenessControls \
    Max.Arithmetic.LedgerStepCompletenessRounding Max.Arithmetic.LedgerStepCompletenessVerify
```

#### Planar overlap certificates and Whitney overlap mass

`Max.Remeshing.AffineTriangleOverlap` is the planar form of the certificate of
`Max.Remeshing.AffineTetrahedralOverlap`. A `Tri` is a rational triangle with nonzero
signed determinant. Its `carrier` is the closed triangle
`WhitneyWriteHaloControlsGeometry.carrier`, and `realVolume` gives its
Lebesgue measure `areaQ`. `edgeLine t i` is the barycentric coordinate of
vertex $i$ as a rational affine function, and `mem_carrier_iff` describes
the carrier by the three inequalities $0 \le$ `edgeLine t i`. A
`Certificate left right child row col` asks that every child lie in the
carriers of its row and column parents, that distinct children meet in
null sets, and that the children of each parent have the parent's area.
`Certificate.ofEdgeChecks` builds one from rational premises: vertex
signs of edge lines, an edge line of one child of each pair that
separates the pair, and the two area sums. The children are indexed by a
finite type; the area sums are required for every parent label, so the
premises are finitely many checks only when both parent index types are
finite too. `Certificate.ofMesh` is the certificate of a
mesh with itself. From a certificate, `physicalOverlap` gives every
intersection of a row and a column parent as almost everywhere the union
of its children, and `leftDisjoint` and `rightDisjoint` show that the
parents of each side meet in null sets.

`Max.Geometry.PlanarMeshAssembly` assembles cellwise fields on a finite union of
planar cells, as the first part of `Max.Whitney.WhitneyPatchMeshAssembly` does in
space. `Max.Geometry.PlanarL2` defines `Plane Ω`, two copies of $L^2$ of Lebesgue
measure on $\Omega$, and `inner_toPlane` writes the inner product of two
classes as $\int_\Omega f \cdot g$.

In `Max.Whitney.WhitneyOverlapMass`, `field m i` assembles the affine Whitney
pieces of edge $i$ of a mesh of `WhitneyWriteHaloControlsGeometry` on its
face carriers. `integral_field_dot`: for a certificate between the faces
of meshes $A$ and $B$, the Lebesgue integral over the faces of $A$ of
`dot (field A i) (field B j)` is `overlapMass`, the rational sum over the
children of `affineMass` of the vertex samples of the two pieces.
`integral_affine_field` is the same for an affine field with rational
coefficients against `field A i`. The material tensor of a mesh plays no
role in these statements.

`Max.Whitney.WhitneyOverlapMassControls` splits the unit square along each
diagonal. The four triangles from its edges to the center form a
certificate checked by the kernel, and `star_physical` gives the cross
Gram table `starGram`. With the faces of the first split as children, each
assigned to the face of the second with the same index, the containment
checks fail (`wrong_cells_fail`), and their overlap mass at entry $(0,0)$
is $1/6$ against the integral $1/8$ (`wrong_cells_integral`). For the
non-affine field $(x^2, 0)$ against $(x, 0)$ on the unit right triangle,
the rule of `affineMass` with vertex samples gives $1/12$ while the
integral of $x^3$ is $1/20$ (`cubic_control`). These modules state nothing
about the remeshing tables, and Lean does not construct overlays: it
checks certificates supplied as data.

From `proofs/`, build each module with `lake build`, for example
`lake build Max.Whitney.WhitneyOverlapMassControls`. Measured with
`/usr/bin/time -l lake env lean` on each file (wall time, peak memory):
`Max.Remeshing.AffineTriangleOverlap` 3.9 s, 3.2 GB; `Max.Geometry.PlanarMeshAssembly`
3.1 s, 3.1 GB; `Max.Geometry.PlanarL2` 3.4 s, 3.1 GB; `Max.Whitney.WhitneyOverlapMass`
3.8 s, 3.2 GB; `Max.Whitney.WhitneyOverlapMassControls` 5.4 s, 3.5 GB. There is
no generator for these modules.

#### Diamond ledger tables from the Whitney fields

`proofs/whitney-diamond-geometry.py` uses only the Python standard
library. Mesh $k$ is the diamond
fan of `Max.Whitney.WhitneyDiamondLedgerData`, with vertices $(0,0)$, $(1/2,1/2)$,
$(0,1)$, $(-1/2,1/2)$ and center $(t_k,1/2)$, $t_k = 0, 1/16, 1/8, -1/16$.
For the overlays of mesh $k+1$ modulo four with mesh $k$ and of mesh $0$
with mesh $2$, the script intersects every pair of triangles by vertex
enumeration and an exact convex hull and splits each intersection into
triangles. It asserts that every child lies in its two parent triangles,
that every two children are separated by an edge line of one of them, and
that the children of every parent have its area. With Whitney fields
evaluated pointwise and the three edge-midpoint rule, it also asserts
that the cross Grams, masses and load equal the tables of
`whitney-diamond-ledger-tables.py`, which it runs from source and
compares in memory. `--check-lean` compares
`Max.Whitney.WhitneyDiamondGeometryData` byte for byte; that module holds only
the meshes, the children and their parent faces.

In `Max.Whitney.WhitneyDiamondGeometry` the overlay certificates come from
`Certificate.ofEdgeChecks` and `Certificate.ofMesh`, whose premises are
kernel-checked for these `Fin`-indexed meshes. The kernel evaluates the
rational overlap masses and the load to the literal tables
`mass0`..`mass3`, `step0`..`step3`, `startSecond` and `load` of
`Max.Whitney.WhitneyDiamondLedgerData`. So, with `diamond` the union of the faces
of mesh $0$, the Lebesgue integrals over `diamond` of the dot products of
the Whitney fields are those tables (`mass_physical`, `step_physical`,
`start_physical`), and so is the integral against the read $(x, 0)$
(`load_physical`). The classes `φ k i` and `g` of the fields and of the
read in two copies of $L^2$ on `diamond` satisfy
`WhitneyDiamondLedger.Tables φ g` (`tables`). Hence
`whitney_closed_read_le` is `WhitneyDiamondLedger.closed_read_le` for the
Whitney fields: for every $v$ in the span of the fields of mesh $0$, the
absolute read by `g` of the change of $v$ under the word of projections
onto the spans of meshes $1, 2, 3, 0$ is at most $2 \cdot 1247/10000$
times the root of twice the loss. By `perturbed_refuted`, the integral of
entry $(0,0)$ of `step0` is not that entry raised by $10^{-6}$; by
`wrong_children`, the faces of mesh $1$ do not all lie in the faces of
mesh $0$ with the same index.

Lean does not check that these meshes, this read and this word are the
ones relevant to remeshing. It does not tie the diamond strip model of
`Max.Geometry.DiamondStripModel` to these fields, and it states nothing here about
the square fan.

From `proofs/`, run `lake build Max.Whitney.WhitneyDiamondGeometry` and, from the
repository root,
`python3 -E -S -B proofs/whitney-diamond-geometry.py --check-lean`
(0.7 s). Measured with `/usr/bin/time -l lake env lean` on each file
(wall time, peak memory): `Max.Whitney.WhitneyDiamondGeometryData` 6.5 s,
3.1 GB; `Max.Whitney.WhitneyDiamondGeometry` 84 s, 7.0 GB.

#### Midpoint observation memory

`Max.Remeshing.RemeshingMidpointObservability` proves equality of the generator and
step observation kernels for unrestricted forward powers on a
finite-dimensional direction space over a characteristic-zero field.
The linear step must satisfy the midpoint equation at a nonzero
half-duration. For each endomorphism, its first `dim V` reads starting
at power zero determine the later reads. An invertible original
isometry and an invariant encoder kernel induce an invertible
charge-preserving advance on the reachable range. The charge uses a
stationary lift for the original positive semidefinite form.

`Max.Remeshing.RemeshingMidpointChainObservability` proves finite-prefix separation
for the weighted Maxwell path with nonzero adjacent couplings and zero
total magnetic flux. The global lower bound takes the reflection lift,
the full Gauss and flux identities, and the readout and coarse
projection factors as premises. With a rank-two coarse view on the
sector, `2n` reads require at least `2n − 2` additional linear
coordinates. The geometric embedding and the assembled identities
for the reflected meshes come from the midpoint-chain construction.

`Max.Remeshing.RemeshingWhitneyAnnulusMemory` checks the hidden oscillator against
the assembled annulus masses, curl, and Gauss equations. Its two
coordinates have original-energy weights `720/53` and `2`. The coarse
projection, current literal loop, and harmonic amplitude of the unit
hidden magnetic input vanish. Its next literal loop at duration one
is `−9/143`. The proof of insufficiency applies to deterministic
readouts of the current values on the homogeneous fine Gauss fiber.
The two hidden coordinates parametrize the entire physical kernel on
that fiber. Projection and injection carry midpoint pairs between the
two assembled equations at every rational duration. On the affine
Gauss fiber of the injected harmonic input, the difference between
that injection and the fine harmonic representative is stationary,
orthogonal to the homogeneous directions, and minimizes original
energy.

`Max.Remeshing.RemeshingScheduledObservation` composes exact factors indexed by
their source and target encoders. Its affine charge assumes a base
orthogonal to the full direction space and a stationary section for
the current encoder. The signed error bound uses a dual representative
of the original-history row on the encoder kernel and the remaining
total energy after the affine charge. For one original midpoint word
with nonnegative durations, a bound on the signed derivative at the
endpoints controls each readout window. The unit right-isosceles cell
estimate can supply this derivative bound when the same directed curl
is read and the original energy dominates that cell's quadratic form.
`Max.Remeshing.RemeshingMidpointModalWord` bounds the difference of scalar modal
word multipliers by frequency separation times total absolute duration.
In supplied orthonormal modal coordinates, a word of total absolute
duration at most `T` gives signed observation error at most
`(T δ ‖g‖ + ‖J g‖ / Λ) ‖x‖`. Here `g` is the energy-dual readout vector,
retained frequencies differ from their centers by at most `δ ≥ 0`,
and omitted frequencies have magnitude at least `Λ > 0`. For modes
sharing a center, the approximate read uses one complex amplitude per
bin and declared dual vector.

```sh
lake build Max.Remeshing.RemeshingMidpointObservability Max.Remeshing.RemeshingMidpointChainObservability Max.Remeshing.RemeshingWhitneyAnnulusMemory Max.Remeshing.RemeshingScheduledObservation Max.Remeshing.RemeshingMidpointModalWord
```

#### Joint loop observation capture

`Max.Remeshing.RemeshingAnnulusJointObservation` proves the joint residual bound
for zero or one retained coordinate in the original two-mode metric.
The one-row charge is the energy of the minimum lift. Its Schur
complement keeps the cross term between the current and future errors.
On the assembled unit-duration control with unit hidden energy, the
sharp squared tolerances are `81/30316` with zero extra coordinates,
`81/40898` with the current loop exact, and `9/5720` with the signed
difference retained. Rational hidden fields attain the corresponding
energy-normalized bounds. An opposite pair hidden from any single
linear row forces at least `9/5720` times its original hidden energy for
any shared prediction, so the signed difference is optimal among
one-coordinate captures in that control.

`Max.Remeshing.RemeshingAnnulusObservationCoordinates` computes the signed unit
child-curl wave in the original assembled electric mass. Every fine
input splits into the coarse injection, the stationary residual of the
midpoint nodal gradient, and the two oscillator coordinates. The
original energy is the sum of their energies. Fixing the fine midpoint
Gauss charge and coarse projection determines the stationary residual,
including its literal loop contribution. The oscillator contributes no
harmonic amplitude. The proof gives both signed loop reads of the same
original midpoint history for every rational duration.

The `whitney-observation` profile captures the Rust Schur term and
budget slack. `Max.Geometry.PlanarWhitneyObservation` proves their exact rational
values and reuses the captured two-by-two PSD check.
`Max.Whitney.WhitneyAnnulusObservationReplay` combines successful arithmetic
with the bound and checks the unit-duration acceptance and refusal
rows. The original-history theorem takes the decoded Gram and budget
identities for the assembled fixture as premises, and identifies the
checked lifted coarse endpoint by midpoint uniqueness. Native tests
exercise geometry, basis preparation, capture and replay.

```sh
merci capture check frozen-work ellipsoid-curl whitney-remesh whitney-observation --repo-root ..
lake build Max.Whitney.WhitneyAnnulusObservationReplay
```

#### Finite midpoint loop words

On the assembled annulus, `Max.Remeshing.RemeshingAnnulusLoopWord` proves existence
and uniqueness of the fine midpoint history given the complete initial fine
state and checked lifted coarse steps.
The stationary Gauss contribution is restored at each prefix and the
signed wave row uses the product of the declared fixed-generator Cayley
factors. Their commutation justifies appending a factor on the right of
the row. Intermediate prefixes still depend on the chronological order.

The joint error uses `B = Σ qᵀ q` on the two hidden coordinates, summed
over the requested prefixes. For zero extra coordinates each `q` is the
original pulled-back row. For one coordinate the row subtracts the
minimum-energy lift of that retained combination. The weighted
combination of full signed reads is recovered exactly, including the
visible offsets. The two-dimensional check is `τ H - L B ≥ 0` in PSD
order, with squared tolerance `τ`, original mass `H`, and remaining
energy `L`. At zero remaining energy or zero Gram the bound is exact.

The mixed word `[1, 53/90]` has final hidden map `-I`. Reversing changes
the middle read. One step of the elapsed duration gives a different final
read. Each singleton passes squared tolerance `9/4240` at unit remaining
energy, while the joint certificate refuses. The joint determinant
remains negative at `1/225` despite both diagonal slacks being positive.
It passes at `1/220`.

The `whitney-observation-word` profile captures the signed row advance,
Gram accumulation and weighted slack. `Max.Geometry.PlanarWhitneyLoopWord`
connects their exact decoded values and PSD verdict to the assembled
error theorem under the mass, row and budget bindings. Native regressions
exercise the registered plan, nonzero affine and hidden fields, sparse
prefix declarations, and a changing coarse trajectory with stale-arrival
refusals. Prefix and geometry validation remain on that native boundary.

```sh
merci capture check frozen-work ellipsoid-curl whitney-remesh whitney-observation-word --repo-root ..
lake build Max.Geometry.PlanarWhitneyLoopWord
```

#### Residual banks and actual coarse waypoints

`Max.Remeshing.RemeshingObservationResidualWord` derives the exact resolvent
identity for the generator defect `B J - A B` from the original and
reduced denominator-solve identities. The fixed-reference theorem takes
skew generators, a reconstruction residual bounded by `η`, and a PSD
majorant for the defect covariance that commutes with `A` and has observed
quadratic bound `δ²`. For centered original energy norm at most `R`, each
prefix has joint output error at most `R (η + Σ |h| δ)`. The rational
control has zero reconstruction residual, zero immediate read of the
generator defect, and a noncommuting covariance. Its one-step signed
error is `2/5`.

The waypoint theorem uses a crossing in the actual typed path and the
decoded coarse states from one original capture. It restores the affine
base and transports the joint coarse error bound through contractive
suffixes with bounded terminal row gain. Two duplicate suffix reads each
meet a unit tolerance and have joint squared error two. Applying the
theorems to a mesh requires physical mass, fiber, and transfer bindings.

```sh
lake build Max.Remeshing.RemeshingObservationResidualWord
```

#### Fixed PEC square residual bank

`Max.Geometry.PlanarPecSquareBankReference` assembles the eight-cell square with
unit material, consistent Whitney mass, relative electric incidence, and
three signed rows of the original-mass coarse projection. Its chart spans the zero
center-charge and zero-total-flux fiber. The chart mass is positive
definite, its inverse is exact, and the original generator intertwines
with the energy-skew chart generator.

The `pec-square-bank` extraction profile captures the inner product step,
identity entry test, covariance commutation test, and signed diagonal
margin. `Max.Geometry.PlanarPecSquareBank` decodes complete traces of the checked
products and uses symmetric row margins to certify the positive forms.
The terminal theorem consumes the trace for `H = Zᵀ M Z` and `H H⁻¹ = I`,
with the same inverse used in both original-energy Gram slacks. Its bound
compares the full physical midpoint trajectory with the two-coordinate
decoder in the prescribed three-component output norm at each prefix.
Native regressions check every signed projection column and compare the
chart energy and generator with the independent fixture. They also check
capture and chronological replay around the extracted arithmetic boundary.

For the archived two-row witness, the exact implementation gives `9/16`
at elapsed time one and `91/160` at `11/10`, at original energy radius
one. The published larger bounds include reserves for rounding. At
tolerance `3/5`, the exact word admits duration `8/5` at equality and
refuses duration two. Doubling the second covariance variance preserves
positivity yet fails commutation. Omitting the signed flux pair leaves
zero diagonal slacks on those rows and a negative antisymmetric mode.

```sh
merci capture check frozen-work ellipsoid-curl pec-square-bank --repo-root ..
lake build Max.Geometry.PlanarPecSquareBank
```

#### Boundary cutoff and local refinement

`Max.Remeshing.RemeshingBoundaryCutoff` takes a weighted orthogonality equation for a
nodal test, inner energy bounded by the plateau energy, transition energy
bounded by the shell energy, and a squared-potential bound on the transition.
It derives `E(r)^2 ≤ C (E(B r) - E(r)) E(B r)` and the contraction
`ζ = (C + 1) / (C + 2)`. Given that contraction at every allowed scale and
a total energy bound, iteration gives the power `-log ζ / log B` up to the
chart radius. A squared moment divided by the total energy inherits the power
when the squared moment is bounded by a uniform multiple of the innermost
energy. `Max.Remeshing.RemeshingCutoffInterpolation` proves the local product estimate
and the exact integral of the squared affine potential.
`Max.Remeshing.RemeshingCutoffSupport` proves the plateau, whole-cell support, and nodal
oscillation bounds for the metric cutoff.

For the planar application, let `T` be the split parent and `m` its split
midpoint. Center the nested boxes of a buffered polygon graph chart at `m`
in chart coordinates and center the metric cutoff at `m` in physical space.
Let `L` bound the Lipschitz constants of the shear map and its inverse.
Set `s = sin θ` for the minimum angle. Interpolate the largest incident diameter
at each vertex. This function lies between `h_K` and `σ h_K` on each triangle,
with `σ = s^(-ceil(2π/θ))` by comparison across shared edges, so its value at
`m` is at most `σ diam T`. Its broken gradient is bounded by `D = 2σ/s²`.
Lift straight half-box segments from `m` through the chart to apply that
bound along paths inside the polygon, including at reflex corners. For
`r ≥ diam T`, cells touching the inner box have diameter at most
`(σ + √2 L D) r`. Use the cutoff width `p r` with
`p = √2 L + σ + √2 L D`. Each cell with a positive cutoff vertex has
diameter at most `(σ + 2p L² D) r`. Choosing
`B > max(1, L (2p + σ + 2p L² D))` puts these whole cells inside the outer
box. Use scales within the chart buffer so that this construction and the
single-valued local affine potential both apply.

Use the local affine potential minus its mean on the full outer half-box.
The graph shear preserves area, and the rectangular Poincaré bound gives
`4L² B²/a₀` for the squared-potential bound after the factor `r²` is removed.
Here `a₀` is the lower material bound. The weighted barycentric gradients
give the oscillation factor `√a₁/(p s²)`, with `a₁` the upper material bound.
These inputs give `C = 2 + 288 (a₁/a₀) L² B²/(p² s⁴)` for the assembled test.
The chart construction, vertex fan comparison, and box Poincaré inequality
provide mathematical premises for the Lean cutoff test. The local conormal
estimate bounds the squared signed moment by `a₁/(2s²)` times the parent
energy given its conormal formula and the triangle area bound. Applying it
to the assembled Whitney transfer requires the original midpoint moment
identity and inclusion of the parent in the innermost chart. The full-release
gain bound also uses the exact period-floor identity and a uniform lower
bound on the two-detail Schur mass. The sharper straight-boundary rate
requires additional information about that signed moment.

```sh
lake build Max.Remeshing.RemeshingCutoffSupport Max.Remeshing.RemeshingBoundaryCutoff
```

#### Original-mass decay and the signed period

With every coarse row released, `Max.Remeshing.RemeshingWriteHaloPeriod` checks
the exact gain criterion for an admitted mass-adjoint projection and a
signed period inherited by signed edge agglomeration. In the closed
coarse space the harmonic representative of period one realizes the
least correction energy on each detail. The proposed nonnegative
squared-gain excess times the detail Schur energy must dominate that
harmonic energy times the square of the projected detail period.

`Max.Remeshing.RemeshingMassChebyshevTail` constructs an inverse approximation
of degree at most `n`. A real symmetric mass must have spectrum in
`[a,b]` with `0 < a < b`. The reach graph must include every
off-diagonal mass coupling. Given a seed-supported load, the theorem
bounds the entire squared coefficient tail outside graph reach `n`
by `4 q^(2(n+1))` times the squared coefficient norm of the solution,
with `q = (sqrt(b/a) - 1) / (sqrt(b/a) + 1)`.

When `0 < a < b` the same inverse polynomial bounds squared
error in the original mass energy by the squared reciprocal Chebyshev
denominator. The rational recurrence agrees with that real residual.
`Max.Remeshing.RemeshingObservableLocalization` derives each load from the
physical Gram registration. Given coverage of the mass couplings,
common retained fields, and zero load through the relevant depths for
each part of a physical split, it proves the weighted shell bound.
The subtracted offset must be fixed by both the starting and common
projections. For a closed word whose targets all fix that common space,
the signed drift on the full input ball is at most twice the input
radius times the shell bound. In a two-row control the
degree-zero bound is attained and omitting the off-diagonal coupling
gives a false degree-one bound. Run
`lake build Max.Remeshing.RemeshingObservableLocalizationControls`.

`Max.Remeshing.RemeshingPeriodObservation` assembles a cutoff row from the
arithmetic mean of the three vertex samples on each triangle and the
arithmetic mean of the two endpoint samples on each edge. The signed
boundary identity makes its difference from the specified cycle row a
weighted curl. On closed fields their observations agree. With a cutoff
of Lipschitz constant `L` and unit signed incidence entries, each
nonzero cell contribution has magnitude at most `L diam(T)/3`.
At most two cells per edge and three edges per cell, together with
`diam(T)^2 ≤ s area(T)`, give a squared row norm of at most
`(2/3) L² s` times the total area. Uniform bounds on `L`, `s`, and area
make this estimate independent of the edge count.

`Max.Remeshing.RemeshingMassTailGeometry` compares co-cell reach with physical
distance using edge and face carriers. The incident-face radius at graph
layer `n` is at most `Λ² t Λ^n / (Λ - 1)` when `t` bounds the source
and `Λ > 1` bounds the side ratios. `period_sq_le_geometric_tail` uses the
co-cell graph when it contains the mass couplings. For a bounded
observation row whose nonzero edges have incident faces reaching the
fixed observation distance, it checks a power for the squared period
with exponent `-log(q²)/log Λ`. The geometry module also checks the
reach and scale indices for saturated and radially graded collars.
Applying these results to a registered mesh requires the carrier and
signed incidence identities, an original-mass spectral enclosure, and
the local load and detail Schur bounds.

`Max.Remeshing.RemeshingMidpointLayer` assembles the exact Crouzeix–Raviart blocks
of a four-cell layer from rational coordinates. For all four diagonal
choices the extension of the section traces has injective cell means.
The homogeneous interior equations, zero wall traces, and zero cell
means force zero transmission even with a cell that fails the clipping
condition. The exterior consequence requires homogeneous Dirichlet
equations with injective stiffness. A lower family for an unrestricted
straight-side rate still needs compatible end caps and replay of the
original-mass projection and curl equations for every member.

The offset layer in the same module has vertices on rays through
`(343,0)`, `(245,35)`, and `(-150,0)` and their doubles. With the two
wall midpoints zero, its rational midpoint field has zero cell means
and zero residual on each of the three internal stiffness rows. Those
rows and means leave a one-dimensional real solution space. The inner
and outer midpoint traces are linearly independent as two-vectors, so
two copies of these rows joined in the same section order force zero.
For unit radial midpoint value, the outward section work is
`12860603088 / 717914435`. In the exterior application, a source-free
cap with zero values on its other boundary and matching conormals
would have energy equal to minus this work scaled by the squared
radial value. The Lean obstruction takes the resulting nonpositive
layer work as a premise.

```sh
lake build Max.Remeshing.RemeshingWriteHaloPeriod Max.Remeshing.RemeshingMassChebyshevTail \
    Max.Remeshing.RemeshingMassTailGeometry Max.Remeshing.RemeshingPeriodObservation Max.Remeshing.RemeshingMidpointLayer
```

### Scalar midpoint witnesses

`Max.Remeshing.RemeshingWhitneyScalarCR` checks the local Crouzeix–Raviart moment
and tangential identities. Assembling the cyclic moments cancels the common
interior midpoint values. With zero boundary midpoint values, assembly
leaves minus the transposed circulation applied to the triangle means.
Injectivity of transposed circulation makes vanishing of every mean
equivalent to vanishing of the assembled residual. The scalene control
checks a case where the inward median load differs from its constant mean
on the split edge.

`Max.Remeshing.RemeshingWhitneyScalarFan` verifies the constant-load reduction for the
isosceles parent in the contrast-16 fixture. It assembles both original
Whitney masses and proves exact radius two. Its midpoint controls include the
uniform-material solve with nonzero triangle means. The native regression
checks radius-one refusal, radius-two acceptance, and the original-curl
refusal on uniform material.
`Max.Remeshing.RemeshingScalarCycle` checks geometric and sign restrictions on active
scalar moments. The cycle assumes zero outer residual moments, shared
spoke matching, and at most one source sector. Under these equations, a
single turn has at most four sectors, and equal material on the source-free
run forces refusal. The rectangular family certifies alternating moments at
every contrast above one, with angle degeneration as contrast tends to one.
The production replay consumes the reconstructed original edge rows.

```sh
lake build Max.Remeshing.RemeshingWhitneyScalarCR Max.Remeshing.RemeshingWhitneyScalarFan Max.Remeshing.RemeshingScalarCycle
```

#### Affine rigidity in a two-cycle core

`Max.Remeshing.RemeshingScalarAffine` works with real affine pieces and their rotated
gradient traces. Zero mean gives the local vertex value as minus twice the
opposite midpoint value. On a source-free fan run with zero rim moments,
shared spoke midpoints give full endpoint agreement. The homogeneous spoke
traces then fuse the pieces. Disjoint triangle interiors imply disjoint
open sectors at the apex, so the two directions of a nonconstant affine
zero line can enter at most two active triangles.

`Max.Remeshing.RemeshingScalarThreeStar` takes three positively oriented cells around
one interior vertex. All three spokes must match both the midpoint and the
rotated trace, including any spoke with zero moment. Telescoping the gradients
and midpoint values proves that the three pieces are affine across the star.
If each cell has zero mean, the common piece vanishes.

`Max.Remeshing.RemeshingScalarRankTwo` gives the endpoint balance, the six-face midpoint
certificate, and the local obstructions for the two cores. The theta theorem
uses a fused remote run, its active size bound, and the three-cell star data
when the remote run has one cell. It forces both outer branch moments to
zero. A source-free terminal star forces a zero bridge moment, which
alternation propagates along the bridge. For a source fan the midpoint data
force the source piece to equal the fused run, contradicting its nonzero
spoke load. The embedded-disk classification and the implication from the
original two-column mass projection to these affine hypotheses are separate
proof steps. The Rust verifier checks the original mass rows,
signed circulation, copy mask, and gain slack for a supplied witness.

```sh
lake build Max.Remeshing.RemeshingScalarRankTwo
```

#### Affine rigidity in a rank-three core

`Max.Remeshing.RemeshingScalarRankThree` uses the four shared midpoint and
trace matches and the alternating sum of the four extrapolated apex
values. The gradient cycle becomes a relation between reciprocal-spoke
diagonals. Their determinant is positive from the four consistently
oriented faces. At a one-face remote run the apex values
`0, -2c, -2(a+c), -2a` supply that alternating sum, so the amplitudes
`a,c` vanish. An exact control retains all four positive faces, three
full matches, and a zero midpoint on the fourth spoke, where the trace
discrepancy is twelve.

`Max.Remeshing.RemeshingScalarRankThreeEven` uses the two-face affine runs, their
alternating endpoint values, positive face orientations and local
disjointness to get strict complementary-cone signs. With the branch
endpoint values and the two remote trace matches, those signs imply a
strict diameter-disk inequality and opposite remote amplitudes. For
the all-even collapse, normalize `B = (0,0)`, `C = (1,0)`,
`A = (x,y)`, and `V = (v,-τ)` with `y,τ > 0`. Take `b = 1`,
`c = -k`, and `a = k - 1` with `k > 0` and `k ≠ 1`.
The four endpoint triples, zero fused remote apex values, and seven
midpoint and trace matches then imply that the three boundary joins
coincide. The proof solves a two-by-two system after subtracting the
cleared equations of equal spoke length. An exact inactive-source
control with `k = 1` retains those value and trace equations and has
distinct joins.

`Max.Remeshing.RemeshingScalarRankThreeOdd` proves overlap from the endpoint
height and determinant signs by producing a common direction of the two
open cones and a point inside both triangles. It checks a symmetric
branch from the reflected joins and remote endpoint line, and
checks the asymmetric height and order signs given the normalized
polynomial data. An exact folded control has four positively oriented
faces and overlapping interiors. Deriving the odd normal forms
including their exceptional branches, the combinatorial core
classification, and the reduction from registered original-mass
projection to the affine premises are separate proof steps.

```sh
lake build Max.Remeshing.RemeshingScalarRankThree Max.Remeshing.RemeshingScalarRankThreeEven \
    Max.Remeshing.RemeshingScalarRankThreeOdd
```

#### Complete passive scalar fans

`Max.Remeshing.RemeshingScalarCompleteFan` derives the assembled spoke rows from
the affine cell means, shared midpoints, and matching conormals. For a
finite fan with positive oriented sectors, the bound
`|a · b| ≤ min(a · a, b · b)` on each pair of consecutive rays gives a
trivial kernel of the complete reduced matrix. At a weak row attaining
the maximum absolute radial value, one incident sector forces a strict
neighbor to attain the same maximum. Under the same affine hypotheses,
a supplied nonzero determinant also forces the pieces to vanish.

The right-angle control has an asymmetric zero neighboring coefficient
and a weak row. The algebraic obtuse five-fan has a nonzero homogeneous
mode with a nonzero rim midpoint. Its complete rows are singular, so
the vanishing theorem needs the local comparison or a determinant
certificate. The disk embedding, reduction of the physical split to
these local equations, and compatibility with the loaded source and
exterior remain separate proof obligations.

```sh
lake build Max.Remeshing.RemeshingScalarCompleteFan
```

### Pointwise write selection under an energy budget

`Max.Remeshing.RemeshingAdaptiveHaloObservations` gives the threshold for
preserving an ordered prefix of observations on a particular field.
The threshold is the energy of the minimum-mass representative in
the corresponding observation fiber. For a nonnegative budget and
observations of a common target, the selector preserves every prefix
whose threshold fits. Consecutive minimum lifts differ
in orthogonal directions. The allocator preserves an affordable
increment and scales an unaffordable one by the ratio of its remaining
budget to its energy. With positive definite mass `G`, equations `A u = A v` and
`G u = Aᵀ λ` certify a supplied minimum lift, including dependent
rows. The allocation uses field arithmetic and works over the
rationals. Over the reals, fixed observation kernels and continuous
target, preference, and pointwise nonnegative budget give a continuous
selector.

`Max.Remeshing.RemeshingWhitneyAdaptiveSelector` puts the original cell
circulations first on the assembled strip. It preserves those
circulations and the signed flux sums, reproduces injected coarse
fields, and contracts total physical energy on every input. It copies
all common electric coefficients exactly when there exists a coarse
electric field that copies them, preserves circulation, and fits the
input's electric energy budget. The magnetic transfer contracts its own
energy. Preparation of the minimum lifts and evaluation of the input
electric energy have separate costs.

`Max.Remeshing.RemeshingAdaptiveHaloStrip` gives a cheaper test restricted to
signed old-edge agglomeration. The input energy minus the candidate
energy is an exact quadratic of five original fine coefficients.
Every strip has a field of energy `13/2` where the candidate has
energy `1/2` and copies a nonzero far coefficient. The fine mass lift
of the far row gives another input whose far coefficient cannot be
copied within its electric energy budget. Switching between
agglomeration and the mass adjoint at
the exact threshold gives difference energies `ε²/2` before transfer
and `(1 − ε)²/2` after. The difference gain is unbounded.

`Max.Remeshing.RemeshingIncrementalContraction` shows that unit gain on all
field differences and exact coarse reproduction force the mass
adjoint, even for nonlinear maps. The continuous selector on the
strip also fails that unit difference bound. Absolute energy and
perturbation bounds need their own checks.

```sh
lake build Max.Remeshing.RemeshingAdaptiveHaloControls Max.Remeshing.RemeshingWhitneyAdaptiveSelector
```

### Signed defects on a transported neutral line

`Max.Remeshing.RemeshingNeutralForcing` applies when two consecutive edges send
every native field to a multiple of a common transported neutral field.
A scalar row at the first edge must give that multiple for every
possible second edge. The typed ledger stores the settled signed sum,
the most recent native arrival, and the previous arrival transferred
once with its pending scalar. At the next edge the pending scalar
settles. This readout agrees with the registered step and arrival
recursion on every path, including the empty and one-edge paths.

For longer paths the terminal field is the settled scalar times the
terminal neutral field, plus the penultimate defect acted on once and
the last defect as injected. A linear observation annihilating the
terminal neutral field sees exactly the latter two terms. The physical
norm bound on the Whitney menu charges the absolute settled sum with
`sqrt(25/8)` and the root of the last two native defect energies with
`sqrt(8271/896)`, using the existing one-edge gain bound. The scalar
row is half the retained electric amplitude minus the magnetic
amplitude on component zero after the first timed step and remap.

The exact controls inject opposite copies of a field that pairs to
zero with the neutral field in the full native mass. Each pair has
zero sum in the common read coordinates. Starting from zero, the same
defects give zero terminal output with fixed labels and physical
energy `n/24` with alternating labels after `n > 0` pairs and a final
zero-defect refinement. The total native defect energy is one in both
cases. An additional zero-defect coarsening preserves the neutral
result. Every linear observation detecting the neutral field on either
terminal mesh therefore has unbounded squared output at that fixed
input budget.

```sh
lake build Max.Remeshing.RemeshingNeutralForcing
```

### Coupled defects on the registered Whitney mesh

`Max.BackwardEuler.VariableStepDefect` evaluates separate first-kick, Ampère, and
second-kick residuals at the submitted snapshots. The first kick adds
`τ N(r₋, C·)` to the raw electric residual. Against the exact step from the
same start, an edge mass solve recovers the electric defect `δe`. The
magnetic defect is `r₋ + r₊ − (τ/2) Cδe`. The candidate ledger adds the
coupled electric residual paired with the electric endpoint sum and the
net kick paired with the submitted and corrected magnetic endpoint sum.
This ledger identity needs symmetric masses and `2 ≠ 0`. The step defect
certificate uses a left inverse of the edge mass.

`Max.Whitney.WhitneyTwoCellWave` assembles those forms on the shared directed edge
and two private edges of `WhitneyPatchTwoCellMesh.frame`. It identifies
both mass forms with volume integrals on the certified mesh at unit tick
and identifies the Cartesian curl on the two cells with the assembled weak
curl. The rational matrices certify the mass inverse and `K ≤ 48 M`.

`Max.Whitney.WhitneyTwoCellWaveReplay` checks steps `1/8` and `1/4` with a final
energy comparison at `1/8` and CFL margin `1/4`. The first step is exact.
In the second, raw Ampère is zero and the kick residuals cancel. The
coupled electric and magnetic defects have total squared mass `21/8192`.
The two-step modified energy change is `1183/8192`, including both switch
terms and the signed defect work. A separate final-kick control retains a
nonzero magnetic work term. Run `lake build Max.Whitney.WhitneyTwoCellWaveReplay`
from `proofs/`.

### Harmonic margins for an indefinite complement

`Max.BackwardEuler.DampedComplementMargin` proves a squared margin for the realification
of `H + i D` in the supplied mass metric. The real part has an absolute
gap `δ` and is symmetric in that metric. The loss pairing is symmetric
positive semidefinite and bounded above by `L M` for `L ≥ 0`. A positive
`b` with `b² + Lb ≤ δ²` then gives the energy inequality with lower factor
`b²`. The proof uses a shifted loss and squared Cauchy–Schwarz over an
ordered field. A positive definite mass makes this a singular margin.
The two-channel rational family attains equality with fixed real gap one
for every `0 < b ≤ 1`. Run `lake build Max.BackwardEuler.DampedComplementMargin`.

### Target gains on a closed frequency band

`Max.Contact.BandResidualTarget` evaluates an exact rational polynomial
certificate in the original residual and target coordinates. Weighted
polynomial row squares, with a second sum multiplied by `(t-l)(u-t)`,
prove a quadratic-form inequality on the closed band. Promoting it to
`HasGain` requires symmetry and positive definiteness of both forms.
The squared norm correction bound then uses the original residual.
A generic particular lift handles nonzero denominator values.
Compatible solutions at every in-band root, or a polynomial solution
modulo a verified covering factor, supply the remaining cases. The
validated gain and compatibility give a unique exact target.

`Max.Contact.BandResidualTargetRegressions` checks sharp equality, a compatible
load with an unbounded field lift, and an irrational incompatibility
despite a unit gain. It also exposes the failure of reversed
root coverage and of promoting pointwise kernel descent to a uniform
gain. Negative forms can have zero slack and fail metric admission.
Run `lake build Max.Contact.BandResidualTargetRegressions`.

### Supported targets on a closed frequency band

`Max.Contact.SupportedBandTarget` represents a polynomial factor with one fixed
set of original residual coordinates. It zero-extends the retained
columns and checks the interval-square certificate for `T − W D`.
Evaluation gives `LocalResidualTarget.HasTail` in the original residual
and target metrics. The correction contract checks compatibility of the
original load across the closed band. It accepts either covered exact
event solves or a covering power and a polynomial solve modulo the
covering factor. Each in-band frequency then has one exact target, and
the squared error of a corrected estimate is bounded by the certified
gain times the full original squared residual norm.

`Max.Contact.SupportedBandTargetRegressions` checks a varying factor on `[0, 1]`
with a correlated residual metric and rank loss at both endpoints. The
original squared tail gain is sharp at the midpoint. A separate load
solves on `[0, 1)` and satisfies the retained equation at `1`, where an
omitted equation makes the original load incompatible. The metric
controls check the cost of discarding measured residual coordinates or
using a gain certified in the Euclidean metric.

`Max.Contact.SupportedBandTargetCounterexamples` checks a compatible zero load
and a single supported factor with finite gain at each frequency. Any
factor on that mask fails a fixed band-wide gain because an invisible
weak direction needs squared gain at least `1/t²` for `t > 0`. A separate
polynomial factor passes support checks at both endpoints and leaks
through an omitted column at the midpoint. A nonzero interval-square
witness gives unit squared gain on `[0, 1]`, with a unit original residual
giving target amplitude three at `t = 2` outside that band.

```sh
lake build Max.Contact.SupportedBandTargetRegressions Max.Contact.SupportedBandTargetCounterexamples
```

### Common targets across passive exteriors

`Max.Whitney.ExteriorTargetRecord` checks `W₀ D₀ = T₀` on a finite directory of
original IDs. Model admission supplies the embeddings of those IDs
into each completion and establishes the retained set from the physical
ownership rule. A binding verifies membership and the actual coefficients,
including structural zeros outside the stencil, at the supplied IDs.
The same record factor gives the same prediction from equal registered
observations. The common-factor claim requires the admitted embeddings
to preserve the physical meaning of those IDs across completions.
For each binding, a successful replay gives `HasTail` at squared gain
zero and exact correction for every compatible load. The theorem admits
different ambient dimensions and residual metrics.

`exterior-cancellation` captures the Rust constructor and verifier
in `Max.Generated.ExteriorCancellationSource`. Admission checks the partition of the
flat original defect entries into row stencils, column order, owner ID
bounds, and the full target. The decoded factor supplies row IDs and
weights. The verifier resolves each ID in the admitted row directory and
checks its actual owner. It visits every nonzero column in the selected
original stencils and the target. All other columns are structural zeros
in those stencils. The replay tests at most 64 column occurrences,
counting overlap. Each test inspects at most 64 stencil terms and sums at
most 64 integer products, with prefix magnitude at most `2^68`.

`Max.Whitney.ExteriorCancellationAdmission` and `Max.Whitney.ExteriorCancellationIdentity`
relate those captured checks to the original rows and cleared integer
identity. `Max.Whitney.ExteriorCancellationSound` lifts acceptance to the exact
identity over the reals and to compatible-load correction in the full
original residual space. The model and witness may have different positive
denominators. `Max.Whitney.ExteriorCancellationControls` evaluates the two captured
entry points on the exact omitted-halo and seam-ownership controls.

Run both commands from the repository root.

```sh
merci capture check exterior-cancellation
(cd proofs && lake build Max.Whitney.ExteriorCancellationSound Max.Whitney.ExteriorCancellationControls)
```

`Max.BackwardEuler.PassiveExteriorFamily` assembles a path with six original
coordinates per vertex, two-way coupled seams, and a target of norm
`1/2`. The root `a` and `b` rows of the defect `D = I − A` sum to the target. For
`n > 1` the defect has attained least gain `δ` for `0 < δ ≤ 1/8`.
At zero, the remote weak coordinates span the kernel, and the surviving
gain is at least `1/8`. An endpoint load is compatible exactly when its
`n−1` exterior weak coordinates vanish. On a one-vertex path the defect
is independent of `δ` and has gain at least `1/8` on the whole state space.
At rank loss a remote swap changes the kernel in the same layout. The
switched direction first reaches the target with coefficient
`1/(16 · 256^v)` in the base completion, ruling out a common invariant
invisible quotient discarding all switchable weak directions. The root
identity gives a rank-one factorization with separate transports.

`Max.ExteriorTargetReplay.rootBinding` binds the rational record to the
assembled family and uses the path's vertex and seam ownership rule.
The radius-zero ball retains five rows when `n > 1` and all six rows
when `n = 1`. `packet_profile` checks fixed-width allocations assuming
all fields fit the report's layout. The two factor entries allocate
48 bytes in the 456-byte cancellation packet. The 904-byte template
allocation uses the actual 12 nonzero active coefficients and two
LDL witnesses of the active dimension, five. The path descriptor
allocates `n + 96` bytes.
`cancellation_fields_fit` checks the root rationals and tolerance.
Sparse replay that skips zero terms and seeds each nonempty sum with
its first term is budgeted at six products and three additions. The
Lean identity check uses finite matrix multiplication.

At tolerance `1/1000` the generic `7/8` quotient estimate requires 63
terms. The conservative common denominator `2 · 16^62` uses 250 bits.
Load compatibility and the norm of the full original residual have
separate costs. The whole unit-metric squared norm numerator is below
`2^94` for signed 32-bit words on one common scale and fewer than
`2^32` original rows.

`Max.Whitney.ExteriorTargetTransport` telescopes the assembled quadratic loss
and proves the supported block tail for residual-relative transport
and target errors. The error floor is attained by a scalar control.
`Max.Whitney.ExteriorTargetControls` checks the switching three-coordinate
pair, the passive omitted-stencil obstruction, coherent leakage, and
the weak target perturbation. The truncated record always passes the
matrix check. It binds to the actual stencil exactly at `δ = 0`, when
the omitted coefficient vanishes. The switching pair has optimal common
squared gain `1/18` at positive parameters and an exact common factor
at rank loss. `Max.Whitney.ExteriorTargetInformation` characterizes the common
scalar linear factor on a finite class by all balanced collections of
observed compatible residuals. The error budget sums their full
original norms. `Max.Whitney.ExteriorTargetInformationRegressions` gives exact
pairwise factors for three completions with sharp common norm-error
factor `1/12`, corresponding to squared `HasTail` gain `1/144`. A real
two-case fixture applies the criterion to a first-coordinate selector.
Its unit residuals balance on the observed coordinate and sum to `8/5`
on the omitted coordinate.

```sh
lake build Max.BackwardEuler.PassiveExteriorFamily Max.Whitney.ExteriorTargetReplay Max.Whitney.ExteriorTargetControls \
    Max.Whitney.ExteriorTargetTransportRegressions Max.Whitney.ExteriorTargetInformation \
    Max.Whitney.ExteriorTargetInformationRegressions
```

### Positive local tails on attenuating paths

`Max.Whitney.PositiveExteriorPathModel` keeps three physical state and residual
coordinates at every vertex. Each edge has nonzero signed attenuation
of magnitude at most `1/2`. A completion can swap the physical active
and weak ports away from the root. `Max.Whitney.PositiveExteriorPathPassive`
checks the signed seam transpositions, joint scattering passivity, and
the assembled original defect. At positive `δ ≤ 1/2`, with at least one
remote vertex, `Max.Whitney.PositiveExteriorPathClosingGap` proves least full
defect gain `δ` when the weak parameters through the halo are one and
all remaining weak parameters are `δ`. At zero it proves the physical
kernel and the original load-compatibility condition. An actual remote
swap changes the kernel. The switched axis can become target-visible
under another admitted return, ruling out a common invariant invisible
subspace that discards all such axes.

For a proper prefix of `h` vertices, `Max.Whitney.PositiveExteriorPathTail`
proves that the prefix factor attains the optimal squared gain
`(1/4) ∑_{h≤j<n} α_j²`, where `α_j` is the signed product of preceding
edges. The bound is positive and at most `4⁻ʰ/3` in the full original
residual metric. A compatible unit residual at the first omitted
vertex already rules out exact local recovery. The factor's squared
evaluation gain is at most `1/3`. `Max.Whitney.PositiveExteriorPathRecord`
fixes the factor before the completion is chosen. Its binding covers
all retained original rows and specifies the physical active column
in the halo. Equal recorded observations yield equal predictions even
across different ambient lengths. The uniform theorem assumes the
entire completion belongs to the checked attenuation grammar.

`Max.Whitney.PositiveExteriorPathBudget` checks the prefix cost profile. At
tolerance `1/1000`, ten half-attenuation terms suffice and nine fail in
the constant half-attenuation control. Ten vertices retain 30 original
rows and read one numerical halo column. Listing the full one-hop
blocks covers 33 state IDs and 261 coefficient slots. A signed product
recurrence builds the ten weights with nine products starting at `1/2`.
A seeded dot takes ten products and nine additions with those prepared
weights and an available residual. With a common weight denominator `2^10` and
signed 32-bit residual words on one scale, each accumulator prefix
has magnitude below `2^41`. Model admission, load compatibility,
forming the full residual, and measuring its norm are separate work.

The `exterior-cancellation` Charon/Aeneas capture also covers the Rust
path constructor, prefix replay, gain accessors, and integer evaluator.
`Max.Whitney.ExteriorPositivePathAdmission` refines the successful constructor
to the unit-metric path grammar on the original exterior CSR tables. It accounts for
every physical row, including empty weak rows, and binds the last
retained coupling to the actual active halo column.
`Max.Whitney.ExteriorPositivePathReplay` checks the exact signed recurrence and
refines the evaluator to a dot product on original row indices.
`Max.ExteriorPositivePathSound.public_sound` composes both captured
constructors and replay, giving the bounds on the admitted original
matrices. The tail bound applies to compatible loads and the evaluation
bound applies to arbitrary original residuals. `common_prefix` gives
equal gains and predictions on equal observations across completions.
`certify_completion` transports a successful replay to any admitted
completion with the same coefficient scale, prefix and halo switch.
`sharp_original` and `optimal_original` identify the exact positive
minimum tail gain for each completion in the original norm.

The runtime prefix has at most 16 vertices. Its witness has one vertex
record and one `i64` weight per retained vertex, one halo switch, and
two common scales. Once the full original model has been admitted,
replay uses constant scratch space and reads only the prefix and halo.
It checks `2 n₀ = q` and `s nᵢ = nᵢ₋₁ eᵢ₋₁`, where `q` is the weight
denominator and `s` is the common coefficient denominator. It returns
the squared upper bounds `1/(3 * 4^h)` and `1/3` as exact ratios. Evaluation uses
`h` wide products and `h` additions starting at zero. The evaluator
requires the full original row count and only reads the `h` selected
rows. Each intermediate magnitude is at most `2^98` in `i128`.

`Max.Contact.TargetedTraceTail` gives an alternative through two full-state
trace identities and a target adjoint. Its finite-dimensional
covariance theorem derives the original-residual adjoint from metric
positivity and a checked forcing block comparison. The control with a
singular trace equation attains squared gain `1/9` despite a lossless direction.
`Max.Contact.ReportedResidualControl` attains both surrogate-error charges
in `HasTail.reported_surrogate_error_le` with exact arithmetic.

```sh
lake build Max.Whitney.PositiveExteriorPathControls Max.Whitney.PositiveExteriorPathClosingGap \
    Max.Whitney.PositiveExteriorPathBudget Max.Contact.TargetedTraceTail Max.Contact.ReportedResidualControl \
    Max.Whitney.ExteriorPositivePathSound
```

### A rational threshold can force an irrational common vector factor

`Max.Contact.VectorTargetRationalThreshold` gives seven rational jointly passive
completions with five original coordinates, a two-dimensional compatible
residual range, three observed original rows, and two target coordinates.
The full residual metric lies between `3I/16` and `I`. Each original
defect is a rank-two Euclidean orthogonal projector. Its positive
Euclidean singular values are one, and its squared gain on the projector
range in the declared residual metric is at least `3/16`.

The projector identities transfer the common-factor inequality between
the reduced coordinates and the full original metric. The seven models
attain norm tolerance one at the unique factor `W(√2)`, where the rows
of `W(x)` are `(x, 0, x)` and `(0, x, −3x/4)`. A compatible unit residual
with zero observed coordinates proves the lower bound one. A rational
factor cannot certify equality. The explicit rational factor `W(181/128)`
passes the same seven inequalities at norm tolerance `1001/1000`.
The finite record lists the seven coefficient tables and their metrics.
It permits those tables to differ across the alternatives.

```sh
lake build Max.Contact.VectorTargetRationalThreshold
```

## Energy bounds for observation-preserving transfers

For source and destination observation maps `A` and `B`, a transfer `T`
preserves the registered rows when `BT = A`. The symmetric positive definite
state metrics `M` and `N` measure its energy. `Max.Whitney.ConservativeTransfer` assumes
a finite-dimensional destination, a budget `g ≥ 0` and a metric representative
for every observation covector on both spaces. It proves that a transfer with
`N(Tx, Tx) ≤ g M(x, x)` exists exactly when the source dual energy of every
observation covector is at most `g` times its destination dual energy. The
destination minimum lift from `PeriodLift` meets this budget. The proof uses
squared norms over an ordered field and permits dependent observation rows.
This is the finite algebraic counterpart to
[Douglas's factorization theorem](https://doi.org/10.1090/S0002-9939-1966-0203464-1).

`Max.Whitney.ConservativeTransferCertificate` checks rational solves `MU = Aᵀ` and
`NV = Bᵀ` and a weighted Gram factor for `g BV − AU`. The factor is on the
observation coordinates. A strict obstruction uses two vector solves for
one covector. A failed certificate gives no verdict on existence. The
checker assumes the state metrics are positive definite and the rows on
the two spaces describe the same physical observations. A mesh application
also needs registration of those data and a check of the transfer it applies.

`Max.Whitney.ConservativeTransferRegressions` replays a sharp budget of `1/2` with
duplicate observations. Two other rows each fit the unit budget when
checked alone. Together they require `g ε² ≥ 2` even though the destination
map is invertible for `ε ≠ 0`. An unchanged observation with unequal state
metrics fits a budget of `3/2` and exceeds the unit budget. Run
`lake build Max.Whitney.ConservativeTransferRegressions` from `proofs/`.

## All-cell steady admission

`CurrentState::check_steady` validates the tolerance, checks the stored face-current row for every original cell in order, and reports the rounded amperes of the first failure. Aeneas captures the entire allocation-free scan. The adapter gives `f64::to_bits` its word interpretation and preserves the source loop, indexing and comparisons. Run `max-proof-extract check steady --repo-root ..` with the pinned tools to compare the generated module byte for byte.

`Max/Heat/SteadyRow.lean` proves the result for exact net inflows of represented face-current words. The producer must supply equal-length slices, a finite nearest word for each row, and a bit recording whether the exact magnitude exceeds that rounded magnitude. The theorem also assumes a validated finite nonnegative tolerance. It includes gauge cells, both signs of zero, and values that round to the tolerance from above. The compact and wide comparison proofs supply the bit for each representation under their stated producer assumptions. The coupled fluid endpoint has its own proof obligations.

## Compact tolerance comparison

`Max/Generated/CompactSource.lean` is the generated semantics of the private Rust predicate used by `ExactSum::exceeds` on its two-word representation. `Max/Arithmetic/CompactBinary64.lean` decodes finite words in integer multiples of the minimum subnormal. `Max/Arithmetic/CompactAdmission.lean` proves that acceptance is equivalent to the exact magnitude being within the tolerance, assuming the high word is nearest to the sum of the high and low words. Both signs of zero are supported. The word-level arithmetic proof in `Max/Arithmetic/FastTwoSum.lean` models binary64 addition and subtraction with nearest-even rounding and gradual underflow. After the magnitude-ordered first addition rounds finite, its two recovery operations return a finite residual whose sum with the high word equals the exact input. For finite inputs, each successful update in this Lean model returns an exact pair, with a nearest-even high word and a subtotal strictly below the overflow midpoint. `Max/Arithmetic/CompactUpdate.lean` proves bitwise agreement with the captured Rust `two_sum` and `add_compact` control flow on finite inputs, including the decision to promote. The floating-point leaves use IEEE binary64 nearest-even arithmetic with gradual underflow. Run `max-proof-extract check compact-update --repo-root ..` to replay the capture. The proof checks its axiom dependencies because the pinned backend also imports unrelated slice and string-iterator declarations with proof placeholders.

From `proofs/`, run `merci capture check compact --repo-root ..` to compare the generated semantics of `compact::exceeds` with the tracked Lean module.

## Wide tolerance comparison

`Max/Arithmetic/WidePacking.lean` proves that the integer kernel encodes a finite binary64 magnitude in 34 little-endian limbs, in units of the minimum subnormal. `Max/Arithmetic/WideMagnitude.lean` proves that the captured comparison returns true exactly when the stored magnitude exceeds that threshold. Both signs of zero encode the same threshold. Run `merci capture check wide --repo-root ..` with the pinned tools to reproduce `Max/Generated/WideMagnitudeSource.lean`.

For a wide row, the limbs must represent the magnitude of the original signed current sum and the reported word must be finite and nearest to that sum. Under those assumptions the comparison supplies the pre-rounding bit required by the all-cell scan. The rounding result below supplies the nearest word for a given wide magnitude. The native update proof below establishes the represented magnitude for successful updates.

## Nearest-even wide rounding

The wide rounder reads a signed magnitude in units of the minimum binary64 subnormal. It returns positive zero for a zero magnitude. At an exact midpoint it returns the even significand, including carries into a new binade. At and beyond the overflow midpoint it refuses. An exact magnitude can exceed the largest finite value and still round to that value.

`Max/Arithmetic/WideNearest.lean` characterizes a finite result by its distance to every finite binary64 word and its parity on ties with distinct values. `Max/Arithmetic/WideRound.lean` connects this characterization to the captured 34-limb Rust rounder, including the scan for the highest nonzero limb and the discarded low bits. `round` reinterprets the returned bits as a binary64 word. Run `merci capture check round --repo-root ..` with the pinned tools to replay the extraction.

## Signed updates and promotion replay

`Max/Arithmetic/SignedUpdate.lean` proves the captured signed update adds a finite word exactly whenever the resulting magnitude fits in 34 limbs. It characterizes the stored limbs modulo $2^{2176}$ on carry. Replaying the original high word, low word, and incoming word from zero always fits, including when an intermediate binary64 sum would overflow. Run `merci capture check signed --repo-root ..` to reproduce the capture.

## Native accumulator lifecycle

`Max/Arithmetic/Accumulator.lean` follows a native accumulator from its compact zero through updates, promotion, clearing, rounding and tolerance queries. Successful updates retain exactly the sum of the represented input words. A nonzero physical contribution must leave a subtotal that rounds finite. Either sign of zero preserves the state and skips the range check. Constraint updates can cross the binary64 overflow midpoint and return to range after cancellation. A failed promotion leaves the old compact state intact. An already-wide update writes its limbs before reporting a range error.

`Max.Heat.CircuitOrdering` connects the exact rounding threshold to a three-face
circuit with finite completed totals. Every order overflows one represented
channel at the second prefix. The public Rust regression checks the first
refusal in all six orders and the same circuit at half conductance.

The model supplies the outcome of `Vec::try_reserve_exact`. The captured Rust helper maps reservation failure to `Error::Allocation` and, on success, resizes the vector to the requested length with the supplied value. Promotion requests 34 zero limbs. The compact and wide arithmetic operations link to their respective captures. A finite rounded total and its exact tolerance comparison together produce the row used by the steady scan. Run `max-proof-extract check accumulator --repo-root ..` to replay the control flow.

### Ordered physical chunks

`Max.Arithmetic.OrderedSumChunk` summarizes an ordered list of integer contributions
by its net sum and signed minimum and maximum prefix sums, including the
empty prefix. Concatenation translates the right prefix extrema by the
left net sum. An incoming value `x` passes the interval `[lo, hi]` exactly
when `lo - minimum ≤ x ≤ hi - maximum`, and then finishes at `x + net`.

For success and exact final sum observed at any integer start, distinct
summaries with nonempty admitted intervals are distinguishable. All
chunks with an empty admitted interval give the same observation.
At integer interval width `w`, the observation count is one plus
the sum of `(k + 1)²` for `0 ≤ k ≤ w`.

Equal summaries of equal length can have different first failing terms.
The ordered split theorem locates the first arithmetic refusal by skipping
only a left sublist whose prefixes are admitted. The native theorem applies
to one stage, finite binary64 words, an admitted represented start, and
successful allocation when requested. Success represents the exact sum.
Refusal reports the original stage and supplied term index. In the
maximum-finite control, the second positive maximum refuses at index
`7`. Moving the cancelling word before it gives an admitted sum.

From `proofs/`, run `lake build Max.Arithmetic.OrderedSumChunk`.

## Signed power-channel balances

`Max/Arithmetic/Combine.lean` connects the captured `ExactSum::combine` loop to the signed-update and wide-rounding kernels. The loop adds both compact words in high-then-low order and applies channel negation by flipping their sign bits. On the wide path it combines the stored sign with the requested negation by XOR. The read-only inputs are interpreted as the states their references denote. The adapter checks these reads and interprets the binary64 bit conversions as identities on words. The signed arithmetic and the final nearest-even rounding use their independently checked Rust captures.

The three-channel evaluator balance uses electrical minus mechanical minus ohmic power. The solver balance uses electrode plus boundary minus residual minus face electrical power. Each channel has a finite rounded total because the evaluator checks the totals and the power producers admit every running subtotal. Four such channels use an absolute budget of at most $2^{2101}$ minimum-subnormal units. This covers all signed prefixes, including between the two compact words, and fits the $2^{2176}$ limb capacity. The full result rounds once. Exact zero returns positive zero. A final magnitude at or above the binary64 overflow midpoint reports `Error::Arithmetic` at `Stage::PowerSum` index zero. The solver wraps a failed three-channel evaluator balance in `SolveError::Evaluation`. The four-channel trial fold maps its own overflow to `SolveError::Arithmetic`. The general loop report also covers a carry when the admitted-channel capacity bound does not apply.

The native and Lean regression `mixed_balance_cancels_an_unrepresentable_prefix_to_one_subnormal` uses compact $C=-\mathrm{MAX}-2^{969}$ and wide $W=C-2^{-1074}$. The prefix $C+C$ overflows binary64, and the solver order $C+C-W-C$ returns bits `1`. Run `max-proof-extract check compact compact-update wide round signed accumulator combine --repo-root ..` and `lake build Max.Arithmetic.Combine` from the proofs directory. The caller corollaries use the sign order shown above.

## Exact word emission

`Max/Arithmetic/WordExpansion.lean` proves that the captured `ExactSum::words` iterator terminates on every admitted accumulator and emits finite, nonzero words whose exact sum is the original value. Compact emission preserves high-then-low order, omitting either sign of zero. For a wide value, subtracting its nearest word strictly reduces the remaining magnitude, including when rounding reverses the sign of the remainder. Each prefix has magnitude below $2^{2099}$ in minimum-subnormal units. From `proofs/`, run `max-proof-extract check round signed words --repo-root ..` against the same Rust source. The `words` capture checks iterator construction, step control flow and the native `Iterator::next` forwarding of bits. The other two targets reproduce the rounding and signed-update kernels it calls.

## Native heat-witness rescan

`Max/Heat/Rescan.lean` proves the check that `build_witness` runs on its original face list. Given valid storage and shapes, finite ports, and represented face currents whose totals round finite, success implies that every original cell balances exactly. With storage available the converse holds. When endpoint ordering and ports match `CurrentCertificate.Circuit`, this is `Circuit.Feasible` in amperes, with one integer unit equal to $2^{-1074}$ A.

The check clears all rows, subtracts each prescribed port, then adds each face's emitted words at the tail and subtracts them at the head. Electrode endpoints have no cell row. A completed scan identifies the first imbalanced original cell, including a gauge. An earlier reservation failure or unrepresentable face total can stop replay before this diagnosis. The capacity proof bounds intermediate prefixes on 32-bit and 64-bit targets, including prefixes outside the finite binary64 range. It uses the actual face count and word-emission bound.

From `proofs/`, run `max-proof-extract check compact compact-update wide round signed accumulator words rescan --repo-root ..` to check the linked captures against the same Rust source, then run `lake build Max.Heat.Rescan`. The model admits a reservation outcome for each cell. A successful promotion retains its buffer, and an unsuccessful reservation terminates the check.

## Directed product and quotient bounds

`Max/Arithmetic/ProductOrder.lean` proves exact magnitude order for the extracted integer
kernel in `src/heat/enclosure/product.rs`. The statement uses the same integer
units of $2^{-1074}$ as compact admission. For finite input words it compares
the exact magnitude of the product with the magnitude of the target. Rust uses
that decision when choosing outward multiplication and positive-division
endpoints, including subnormal results. The theorem covers decoding,
normalization and comparison. `Max/Heat/EnclosureArithmetic.lean` follows the outward endpoint selection,
including both evaluation orders for a squared radius divided by conductance.
Finite native multiplication and positive division use the IEEE nearest-word
property on their exact operands. The integer comparator supplies the rounding
direction. An outward step past the largest finite word refuses the enclosure.

`Max/Heat/EnclosureSumExport.lean` proves that the leading residual word of an
admitted compact or wide sum selects the finite endpoint on the correct side
of its rounded total. Either sign of a subnormal residual is significant.

`Max/Arithmetic/RootOrder.lean` uses this comparator to check square-root endpoints. For finite words denoting a nonnegative radicand, acceptance by the extracted bracket predicate implies that the decoded interval contains the real square root. The floating square root proposes a candidate and the integer kernel checks the endpoints.

From `proofs/`, check the product and arithmetic captures together with the
accumulator and word iterator they use.

```sh
max-proof-extract check --repo-root .. compact compact-update wide round signed \
    accumulator words product heat-arithmetic
```

## Signed face normal

For each axis, `Axis::cross` forms the signed vector used by the motional voltage and Lorentz force. Run `max-proof-extract check axis --repo-root ..` with the pinned tools to reproduce `Max/Generated/AxisCrossSource.lean`. Charon captures the Rust method directly. Aeneas needs a word interpretation for the floating leaves. The adapter maps a positive-zero literal to its word and a negation to a sign-bit flip. It retains the emitted match arms, indices and operand order.

`Max/Geometry/AxisCross.lean` proves the result words for every axis. On finite binary64 inputs they decode to the positive coordinate normal crossed with the induction. On these decoded values, the velocity pairing gives the signed motional field and the opposite Lorentz work term. The native test checks signed zero and subnormal lanes by their bits. The motional dot product, the force scaling and the caller's transfer have separate rounding obligations.
