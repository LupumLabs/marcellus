# Signed-current replay

`ReplayModel::new` checks the immutable face order and all cell and owner
indices against explicit dimension limits. `verify` takes one signed `i64`
current mantissa per face and one closed heat interval per owner. The positive
duration and resistance mantissas are `u64`. A face retains two distinct cell
slots and two distinct owner slots even when their indices agree. Each owner
slot receives one half of the face heat.

The kernel checks conservation in amps and interval membership in joules by
comparing exact integers in common units. For current, duration, and resistance
exponents `j`, `d`, and `r`, each heat mantissa has unit `2^(2*j+d+r-1)` joules.
Replay visits each face once, with one 128-bit accumulator per declared cell
and owner. A count, allocation, or arithmetic refusal carries its own status.
An imbalance or heat mismatch rejects this candidate for the given model.
Overflow of a face product or owner sum proves that an exact owner total exceeds
every representable upper endpoint. The error reports where accumulation stopped.

The inputs identify the represented operands. Capturing and authenticating an
accepted step, encoding its binary64 words in the declared units, checking
potential and drive equations, and correcting an out-of-balance candidate are
separate from replay. The runtime ledger still has its own rounding semantics.

The checked-in extraction captures the production accumulator, the two verdict
scans, and the heat unit exponent. The Lean correspondence starts with the
shape and zero scratch established by the Rust wrapper. It relates the exact
prefix sums to `SingleCurrentEvidence.netInflow` and `ownerHeat` and checks the
comparison at every row before admission. The scan proofs also characterize
the first reported mismatch.

## Exact dyadic obstruction

`dyadic_obstruction::Problem::new` admits the original oriented edges with
positive integer resistances and signed integer source words. The caller
binds the immutable slice to the intended source and normalization. Replay
takes an odd u32 modulus of at least three, one canonical potential per
vertex, and strictly increasing edge indices with nonzero canonical residues.
`OddModulus::residue` encodes a signed word in the same modulus.

Replay checks the weighted current against the head-minus-tail potential
drop on every edge. It then accumulates the signed incidence and the sum of
resistance times modular current times signed source over the support, reducing
after each operation. An absent current is zero. Admission and replay enforce
edge, vertex, and support caps and use one u32 scratch row per vertex.

A nonzero detection returned in an `Obstruction` excludes every dyadic grid
for the exact correction of the borrowed graph and source. A valid zero
detection returns `Ok(None)` and leaves representability unresolved. Invalid
or over-cap evidence has a typed error. `DyadicObstructionReplay.accepted_iff`
relates the three generated computations after Rust admission to the modular
graph equations and exact signed detection. `accepted_no_zero_gap` transfers
that acceptance to the graph-native obstruction theorem at every dyadic
exponent.

## Periodic Hall reference

`hall::Shape` admits a nonempty periodic lattice under a u32 site cap.
`hall::evaluate` takes one signed i16 potential triple per site in x-fastest
order, a uniform guide field, and a signed i16 Hall coefficient. The reference
uses unit spacing and unit mass weights. Its centered curl forms the
magnetic field from the potential, adds the guide field, and forms current.

The same x stencil with weights `(1, 2, 1) / 4` gathers current and magnetic
field, and scatters their Hall cross product. Negating the curl of the
scattered electric field gives the magnetic tangent. Replay returns exact
energy and helicity rates. A nonzero guide field leaves total periodic
potential helicity unavailable. The result is a spatial tangent at the given
state.

The generated Hall replay covers the computation after shape admission and
buffer allocation. `HallReplay` relates the flattened neighbors to periodic
Cartesian wraps and decodes the assembled fields and the signed rate sums
at their dyadic units. It applies `HallAdjoint` to establish the two zero
rates where defined. Rust fixtures cover the public wrapper, including an
asymmetric periodic grid and a signed guide-field wave.

## Native staggered CT reference

`native_ct::evaluate` replays the periodic constrained-transport tangent on
the MAC grid. Each x-fastest row uses the lower primal vertex as its anchor.
The inputs are oriented face flux, face-normal velocity, cell pressure, and a
uniform signed guide field. The shape admits short axes and enforces a site
cap. The integer cell lengths are positive. The replay uses four output
fields and one scratch field, with work linear in the site count.

Let `V` be cell volume, `H = μV`, and `R = σV`. The current, ideal magnetic
rate, resistive magnetic rate, and Lorentz load have respective numerator
units `1/H`, `1/2`, `1/(HR)`, and `1/(2H)`. The signed work ledger keeps
exchange, Joule dissipation, pressure, and viscosity in their separate
units. The pressure unit comes from the input. Viscous work uses `ρVν/V²`.
The ledger uses the supplied pressure to form its adjoint load.

`NativeCtReplay.replay_spec` relates the complete generated stencil and
reductions to `NativeCt` after Rust shape and slice admission. It verifies
every returned row, the exact work measurements and their signed balance.
`NativeCt` proves incidence, dual charge, and preservation of divergence and
all three magnetic cut periods. The asymmetric `(2, 3, 2)` fixture checks
the native operator through translations and reflections. A separate
`(4, 8, 4)` oblique mode verifies both exchange directions, both transverse
polarizations, and both guide signs. `NativeCtFourier` proves the native
mode formulas including the face offsets and the transposed motional load.

To regenerate the `(2, 3, 2)` golden rows, use the input formulas and
anchor order in [the Rust fixture](../../src/signed_current_replay/native_ct/fixtures.rs).
For face normal `i`, take cyclic axes `j, k` and place the four entries
`+e_j(v) + e_k(v+j) - e_j(v+k) - e_k(v)` in the curl matrix row. Wrap every
anchor. Assemble the doubled motional matrix `T` from the backward face
pairs in [the integer model](../Mhd/NativeCt/NativeCt.lean). With `W = diag(4, 9, 25)`
acting by axis, multiply `q = Cᵀ W b`, `C T u`, `-C W q`, and
`-Tᵀ q`. Assemble the work totals by the pairings in
[`workTerms`](../Mhd/Replay/NativeCtReplayWork.lean). All of these operations use
integer arithmetic on the submitted numerators, including the doubled
pressure in the fixture.

## Standalone verification

Install `merci`, Elan, Git and curl. Use `rustup` to install Rust 1.98 or later for the
tests and `nightly-2026-06-01` for extraction. Check out Max and Navier as `../max` and
`../navier`. The extraction pins in [`capture.toml`](../capture.toml) are for Apple
silicon macOS. The `aeneas` binary also loads Homebrew's zstd and GMP libraries,
which must match the pins there. Set `MERCI_AENEAS_ROOT` to the pinned Charon and Aeneas
bundle, then run from the checkout root:

```sh
merci verify run replay --repo-root .
```

The suite runs the `signed_current_replay` Rust tests, extracts the Lean kernels
again in temporary storage, compares them with the checked-in files, and builds their
correspondence under the pinned Aeneas and Mathlib lock. After moving a captured kernel,
[refresh its capture](../README.md#refreshing-a-capture). The Lean package
uses Mathlib's official cache for the required imports. Use a checkout on a
volume with room for the dependencies and their build artifacts. Reuse trusts
the dependency checkouts, their repository-local Git settings and attributes,
and the existing build artifacts. Use a fresh checkout when that provenance is
uncertain.

## Accepted-step midpoint replay

`StepReceipt::midpoint_replay` snapshots the accepted signed currents, the exact
reciprocals of Max's stored conductances, and the original solve duration.
`StepReceipt::electric()` borrows the accepted electrical solution. The duration
and solution are fixed when the step is accepted.

The caller supplies an exact current exponent `j`. A nonzero signed current
must fit an `i64` mantissa in units of `2^j` A. Write each stored conductance as
`m_e * 2^s_e` with odd `m_e`. Replay uses the least common multiple `D` of the
`m_e` and resistance exponent `r = -max_e s_e`. Each exact resistance is its
`u64` coefficient times `2^r / D` Ω. The potential unit is `2^(j+r) / D` V.
The heat unit for the requested closed intervals is `duration * 2^(2j+r-3) / D` J.
The supported model and numbers must fit the dimension and word bounds.

For trial correction `f`, gradient `g`, and accepted current `j_current`, replay
checks the potential difference on every face and the signed incidence of
`f - j_current` at each cell. Both distinct endpoint owners receive the integer
term `r_e * (2*j_current - f - g)^2`. The shared squared heat radius word is
`sum_e r_e * (f - g)^2`, using the equal endpoint weight cap of one half.
The comparisons test both real square-root endpoints with signed margins and
full two-word products. Arithmetic exhaustion and an insufficient enclosure
give distinct refusals.

`MidpointReplayArithmetic` relates the extracted face terms and interval test
to exact integers and real endpoints. `MidpointReplayLedger` proves the actual
face fold and specifies the first rejected prefix. `MidpointReplay` composes
them with the physical face model and the unique minimum-energy correction.
The correspondence starts at the validated integer snapshot and ordered
witness slices. The workspace integration test exercises the binary64 snapshot
against an accepted step whose rounded clock difference differs from its duration.
