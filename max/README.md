# Max

Max is a Rust library for conservative electric currents in conducting media
with imposed magnetic induction. Use a `Circuit` to evaluate supplied
potentials or solve for steady potentials on an orthogonal finite-volume
network. Both paths reuse each signed face current for charge continuity,
Lorentz force, and Ohmic heating.

Max also provides checked mesh transfers and certificates for discrete heat,
work, curl, and other quantities. Each certificate applies to the inputs and
assumptions of its discrete model. Max requires Rust 1.98, uses the standard
library alone, and is licensed under **AGPL-3.0-only**.

## Getting started

Add the published release of Max to the dependencies of your Rust project.

```toml
[dependencies]
max = "0.1"
```

To build against a source checkout instead, use a path dependency such as
`max = { path = "../max" }`.

Here, an ideal port supplies 2 A to one cell. Current leaves through a 1 S
face connected to a grounded electrode. The steady potential is 2 V and the
face dissipates 4 W.

```rust
use max::{Axis, Circuit, Face, Limits, Node, PotentialInputs, SolveOptions};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let circuit = Circuit::new(
        vec![1.0],
        1,
        vec![Face {
            tail: Node::Cell(0),
            head: Node::Electrode(0),
            axis: Axis::X,
            distance: 1.0,
            area: 1.0,
            conductivity: 1.0,
        }],
        Limits {
            cells: 1,
            electrodes: 1,
            faces: 1,
        },
    )?;

    let checked = circuit.solve_potential_with_port_heat_certificate(
        PotentialInputs {
            electrode_potential: &[0.0],
            velocity: &[[0.0; 3]],
            magnetic_induction: &[[0.0; 3]],
            boundary_inflow: &[2.0],
        },
        SolveOptions {
            tolerance_amperes: 0.0,
            max_iterations: 4,
        },
    )?;

    let solution = checked.solution();
    assert_eq!(solution.cell_potential(), &[2.0]);
    assert_eq!(solution.continuity_residual(), &[0.0]);
    assert_eq!(solution.currents().faces()[0].current(), 2.0);
    let heat = checked.certificate()?.steady_heat();
    assert!(heat.lower() <= 4.0 && 4.0 <= heat.upper());
    Ok(())
}
```

The solve and certification have separate results. `checked.solution()`
remains available if `checked.certificate()` returns a certification error.
Generate the API reference for this source with `cargo doc --no-deps --open`.

## API guide

| Task | Entry points |
| --- | --- |
| Evaluate currents or solve for potentials | [`Circuit::evaluate`](#continuity-and-boundaries), [`Circuit::solve_potential`](#solve-for-steady-potential) |
| Bound total or marked-face heat | [`HeatCheckedSolution`, `BranchHeatProbes`](#certify-total-steady-heat) |
| Check an exact circuit edit or contact event | [`PreparedResistancePatch`](#verify-sparse-resistance-edits), [`CapacitorContactEvent`](#check-heat-at-an-ideal-capacitor-contact-event) |
| Check exterior covariance or cancellation | [`TwoBathFrame`](#certify-joint-covariance-from-two-baths), [`ExteriorCancellationModel`](#verify-exact-cancellation-across-exteriors) |
| Transfer between registered meshes | [`BoxTransfer`](#transfer-between-registered-box-meshes), [`TetraTransfer`](#transfer-between-affine-tetrahedra) |
| Check signed work, curl budgets, or remaps | [`WorkCurlSystem`](#verify-exact-work-and-curl), [`WhitneyPatchGraphCurlSystem`](#verify-whitney-curl-budgets-across-a-seam-graph), [`PlanarWhitneyRemap`](#verify-a-bounded-planar-whitney-remap), [`ledger_step::verify`](#admit-a-remesh-step-certificate) |
| Exchange currents, force, and heat with Navier | [Direct Navier interface](#direct-navier-interface) |

## Constitutive law and units

For each face, oriented from tail to head along a positive Cartesian normal `n`:

```text
G = sigma A / d                         conductance [S]
V = phi_tail - phi_head + d (u × B)·n   total driving voltage [V]
I = G V                                signed current [A]
J_n = I / A                            normal current density [A/m²]
F = I d (n × B)                        integrated Lorentz force [N]
H = I V = I²/G                         Ohmic heating [W]
P_e = I (phi_tail - phi_head)           electric input [W]
P_m = u·F                              mechanical work on fluid [W]
P_e - P_m = H                          face energy identity
```

`phi` is in volts, `u` in m/s, `B` in teslas, `sigma` in S/m, `A` in m²,
`d` in metres, and cell volumes in m³. Each face uses its own dual volume
`A*d`; force and heat are integrated over that segment. These are directional
contributions. One face's normal current is not a complete current vector.
Sum components using the orthogonal grid's face quadrature; Max does not
interpret arbitrary overlapping segments as a physical volume partition.
Conductivity is a supplied positive scalar face value. Choosing harmonic
averages, anisotropic materials, Hall terms, or composition-to-conductivity
laws is outside this package.

The circuit uses the low magnetic Reynolds number, electroquasistatic closure
`J = sigma(-grad phi + u × B)`. The caller supplies velocity, imposed magnetic
induction, and the grid. `Axis::Z` supports a third current orientation on that
grid. Evolution of the fluid, magnetic field, and charge belongs to the
application's model.

## Continuity and boundaries

Each `I` is scattered once with `-I` assigned to the tail and `+I` to the head.
`charge_rates()` rounds the exact per-cell sum of those binary64 currents to
nearest-even and reports net inflow in C/s. `charge_density_rates()` divides
that value by cell volume to give `-div J` in C/(m³ s). Charge density is an
electromagnetic quantity, distinct from alloy composition or a species amount.
These rates are diagnostics of supplied potentials.
Charge evolution and Gauss-law closure are outside this model.

Omit insulating exterior faces to prescribe zero normal current. Periodic
seams occur once with the same orientation and sampling distance as other
faces. For a prescribed-potential electrode, use `Node::Electrode` and the
separate electrode potential array. `electrode_supply()` reports the rounded
exact current sum, positive into the mesh. Every represented face must have
positive conductivity. Zero conductivity is represented by omitting the face.
Disconnected cells and parallel electrical paths are allowed. Max checks
endpoint indices and distinctness. The caller supplies valid embedding and
lists each physical face once.

`evaluate` uses the supplied potentials. `check_steady(tolerance_amperes)`
compares each cell's absolute current sum before rounding, so a reported
failing rate can round to the tolerance. In exact arithmetic, face electrical
input equals net electrode power minus the sum of cell potential times charge
rate. At zero net inflow in every cell, it equals net electrode power. Rounded
face voltage drops and power products can make the reported totals differ even
when `check_steady(0.0)` passes. The exact energy identity gives Lorentz work
equal to negative Ohmic heat for insulated or periodic boundaries with steady
cell continuity and no external electric input.

Electrode supply and face power totals sum the represented binary64
contributions exactly. `Power::balance_residual()` combines the complete
electrical, mechanical and heating sums, then rounds the signed balance once
after cancellation. Recomputing the balance from the rounded public totals
can give a different result. The face law and power products use binary64, so
these measurements carry no certified error bound.

## Solve for steady potential

Call `Circuit::solve_potential(PotentialInputs, SolveOptions)` with electrode
voltages, full velocity and imposed induction vectors in face order, and an
ideal `boundary_inflow` in amperes per cell. Positive enters the cell. Use zero
where there is no ideal port. Ideal ports contribute current and electrical work
`phi_cell * boundary_inflow`. Represented electrode faces also contribute
resistance, motional voltage, force and heat.

Matrix-free Jacobi-preconditioned conjugate gradients (CG) solve the free rows.
Electrodes anchor their components and can balance net inflow. Each floating
component, including an isolated cell, pins its lowest-index cell at zero volts.
Exact continuity there requires zero net prescribed inflow. The solver lets
opposing inflows cancel exactly before checking the completed net for finite
rounding and against the finite nonnegative absolute `tolerance_amperes`.

Before advancing from any iterate, the solver compares every cell's full
continuity residual, including at pins, with the ampere tolerance. A trial checks
finite rounding after summing binary64 face inflows and the ideal-port inflow
exactly, while full accounting still checks each running face-current subtotal.
CG can restart from measured free-cell residuals when its recursive residual
misses a failure. If only gauges fail, the solver checks each such component
using its recursive free-cell residuals and the implied gauge residual (net
inflow minus their sum). It can restart if these predictions all pass within
a failing component.

A trial within tolerance still needs finite full face and boundary accounting.
An arithmetic refusal there leaves any remaining `max_iterations` budget for a
measured free-cell correction or a usable CG direction, even at an intermediate
iterate with zero measured residual. A zero budget checks only the initial zero
potentials. Input and allocation errors return immediately. If the numerical
search ends without success, the latest accounting refusal takes precedence.

The immutable `PotentialSolution` borrows its circuit and exposes potentials,
gauge cells, iteration count and full continuity residuals in amperes, including
their maximum magnitude. `currents()` provides the accepted `evaluate` result
for currents, force and heat. Its `charge_rates()` and `check_steady()` cover
represented faces alone. `continuity_residual()` adds ports before rounding.
Adding a port to the rounded face rate can give a different result. A rounded
residual on refusal can equal the tolerance.

The solution reports `electrode_power()`, `boundary_current_power()` and
`continuity_residual_power()` in watts. In exact arithmetic, face electrical
power equals electrode and ideal-port input minus the residual work
`sum(phi_cell * continuity_residual)`, which is retained at finite tolerance.
Electrode and residual work weight every retained current word by voltage in
binary64. Each channel sums its products exactly and checks each subtotal for
finite rounding. `electrical_balance_residual()` subtracts face electrical
power using the unrounded channel totals, then rounds once. Recomputing from
independently rounded current or power readouts can differ. The diagnostics
carry no certified error bound.

## Verify sparse resistance edits

`Circuit::prepare_resistance_patch` borrows the circuit, an exact steady
replay load, and up to 64 cached unit responses. A response names an original
face and gives the cell potential increments for an extra positive volt on
that directed face. List the increments consecutively in original cell
order for each response. Face IDs may be in any order and must be distinct.
Preparation checks the base replay and each response against every original
cell row, including floating gauge cells. It checks the conductance counts
against the circuit's stored binary64 conductances.

Use a common conductance denominator `G = 2^q` with `q <= 31` and positive
counts up to `2^23`. All voltages use the positive `u32` denominator `V`.
Port inflow counts use `G * V`, with positive inflow entering a cell. The
electrode, motional voltage, and port arrays declare the exact load for this
certificate. The motional voltages are already in volts and oriented in
original face order.

Call `PreparedResistancePatch::verify` with one signed resistance increment
and one proposed current for each response, in the same order with the same
original IDs. Zero increments are allowed. Both sets of counts have their own
positive common `u32` denominator. Verification checks positive updated
resistances and the coupled equations on the edited faces. The returned
`VerifiedResistancePatch` reads exact currents on any original face and
exact potentials on any original cell as signed numerators over positive
denominators. Floating components, including isolated cells, inherit the
gauges chosen in the base and response columns. Shifting a floating
component by a constant in any column preserves all reconstructed currents.

For `k` responses, preparation uses one temporary row per cell and
`O((k + 1) * (cells + faces))` work. A repeated verification uses
`O(k²)` work and a read uses `O(k)`. Both reuse the borrowed data without
allocating. See the exact examples in `tests/resistance_patch.rs`.

## Certify total steady heat

Call `Circuit::solve_potential_with_heat_certificate` with the same inputs and
options as the ordinary solve. A successful solve returns a
`HeatCheckedSolution`. Its `solution()` is the accepted measured result.
Its `certificate()` reports either an enclosure or a separate certification
error. Every ideal port must be zero. Prescribed electrode voltages and motion
may drive current.

The target is the steady circuit in which the stored conductances, the computed
motional voltage words and the prescribed electrode voltage words denote exact
numbers. The candidate uses the accepted cell potential words. For each oriented
face the checker replays the exact law `i₀ = g (φ_tail − φ_head + motion)`.
It retains measured currents on off-tree faces, determines tree currents by
balancing cell injections, then checks every cell again from the original
faces. The witness can retain more than one binary64 word per current. Face
order breaks forest ties and can affect the interval width or a range refusal.

A feasible witness `f` gives an upper bound on the squared current error in
watts. Outward rounding gives `U ≥ Σ (f − i₀)²/g`. With zero ideal ports, the excess
replay heat over steady heat equals `Σ (i₀ − i★)²/g`, where `i★` is the exact
steady current. This excess is at most `U`.
`steady_heat()` encloses that steady heat and `reported_error()` encloses
the actual reported heat word minus that steady value. All endpoints are
inclusive and expressed in watts. A heat budget is met when the steady upper
endpoint is at most the budget. An interval spanning the budget leaves that
decision open. Run `cargo run --release --example heat_certificate` to compare
certifying a loose potential with one more solve iteration on a circuit with
known steady heat.

For nonzero ideal ports, call `Circuit::solve_potential_with_port_heat_certificate`.
This entry point uses the same measured solve and interval types. Each floating
component must have exactly balanced inflow when the supplied binary64 words
are interpreted as exact numbers. The solver's ampere tolerance can admit a
candidate that fails this additional check. In that case the certificate
returns `IncompatiblePorts` and the measured solution remains available.

With nonzero ports the replay can *underestimate* steady heat. For example,
1 A through a 1 S face gives 1 W at steady state. A candidate carrying ½ A
reports ¼ W, for a signed error of −¾ W. The first feasible current bounds
the distance to the steady current in the resistance norm. A second feasible
flow carrying just the ports also bounds the signed work. An exact replay
with zero gap needs only the first flow. If optional port-flow tightening
exceeds the available scratch space or arithmetic range, the norm can still
give a finite certificate. The steady interval and signed error cover all
represented faces.

### Infer marked-face heat from two conductance probes

Call `baseline.certify_marked_branch_heat(BranchHeatProbes, limit_watts,
options)` with the marked face index, two probe circuits, and one prescribed
electrode voltage slice. Cell volumes, electrode count, ordered face geometry,
and all unmarked materials must match the baseline. The marked conductance
must strictly increase from the baseline to the weaker and then the stronger
probe. The checker uses the exact differences of the conductance words stored
by `Circuit::new` to determine the two increases.

All three solves use those same voltages with zero motion and zero ideal
ports. Their certified total steady heat intervals enclose the corresponding
electrode powers. If the increases are `t1` and `t2`, the two power changes
have the form `p(t) = t U / (1 + t ρ)` for the same original squared branch
drop `U` and nonnegative compliance `ρ`. The checker encloses the original
marked heat `g0 U`, using the direct difference of the two probe totals to
avoid carrying the baseline interval into that denominator.

`marked_heat()` returns a closed interval in watts. `AtOrBelow` means its
upper endpoint meets the limit, including equality. `Above` requires its
lower endpoint to exceed the limit. `Inconclusive` returns a usable interval
that leaves the limit decision open. If the totals force an exact tie, the
checker certifies zero heat. An unresolved probe difference instead refuses
the inversion. Solver and certificate failures identify the failing run.

For an electrode drive with values in `{0, V}` and a positive level `V`
present, call `baseline.decide_marked_branch_heat(probes, limit_watts,
cutoff, options)` to compare the heat even when the probe intervals overlap.
Construct the supplied rational compliance cutoff with
`BranchHeatCutoff::new(numerator, denominator)`, which reduces the fraction.
The decision reuses the three certified totals. When interval inference
cannot decide, the checker splits compliance at the cutoff and checks a
power-gap bound below it and a physical drop bound above it. It uses exact
products of the stored conductance, electrode, and heat words and accepts
equality. Either completed comparison can reject the cutoff and yield
`Inconclusive`.
Exhausting the exact arithmetic budget before a verdict yields
`ArithmeticRange`.

## Check heat at an ideal capacitor contact event

`CapacitorContactEvent::new` registers the prestate and ordered contacts of
one connected, source-free capacitor network. Each capacitor connects its
contact node to the same reference conductor. Voltages are measured relative
to that conductor, and contacts join only the other terminals. Capacitance
and voltage use separate positive common denominators. The event returns the exact
capacitance-weighted final voltage and the total loss of capacitor energy in
joules. The reset assumes full relaxation with no external work.

Named-contact heat requires an explicit `ContactClosingLaw::SimultaneousConstant`
with positive relative conductance words in the registered order. A common
scale of the rates changes relaxation time and leaves the heat unchanged.
Timing that only coalesces on the simulation clock is unresolved. It can
support the ideal reset and total heat, while `prepare_heat` refuses
named-contact attribution.

`SimultaneousContactHeat::contact_heat` checks a symmetric rational matrix
`W` on the centered capacitor charges. With capacitance matrix `C`,
rate Laplacian `L`, and signed incidence column `b` of the named contact,
it checks `L W C + C W L = r b bᵀ`. The verified quadratic form evaluated
at the centered prestate gives the named contact's exact joules. A witness
for different rates or a different contact must satisfy this event's
equations to be accepted. The checker uses at most 16 capacitors and 64
contacts and accepts distinct parallel contacts. The matrix uses signed
64-bit numerators over a positive 64-bit denominator. A reset and heat
value can fit while every exact witness requires wider words. Submitted
symmetric candidates then fail the dissipation equation. The checker
cancels heat denominator factors before multiplying them. An oversized
numerator intermediate or reduced denominator gives a separate arithmetic
refusal.

## Certify joint covariance from two baths

`TwoBathFrame::register` checks a real-rational orthogonal four-port
reference in a fixed power-normalized basis. Supply signed column numerators
over a positive common denominator. Both row and column order are exterior 0,
exterior 1, cold bath, hot bath. Registration requires an invertible
bath-to-exterior block `L0`.

Supply ordered bath variances and a symmetric hot Gram `P` in the
reference bath coordinates to `TwoBathFrame::certify`. The checker
requires trace one and determinant zero. The receipt borrows the frame
and binds the original words. It returns both exterior Grams
`L0 (I - P) L0ᵀ` and `L0 P L0ᵀ` and their variance-weighted
covariance as exact signed `[00, 01, 11]` entries.

Every receipt admits a real orthogonal completion and a complex unitary
completion with Gaussian-rational amplitudes. Both retain the signed
exterior-input columns of the reference. The receipt decides separately
whether a real orthogonal completion with rational entries exists. This
requires the first diagonal of `P` to be a rational square, including zero.
The covariance model assumes centered, uncorrelated bath inputs. Applying
the model to a specific device requires evidence of its bath coupling,
normalization, and input statistics.

## Transfer between registered box meshes

`BoxTransfer::new(conductor, field)` registers two Cartesian box partitions of
one rectangular conducting region. Each argument gives three strictly
increasing knot slices in x, y, z order, in common integer ticks. Both
partitions must have the same outer endpoints. The operator admits up to
64 knots per coordinate and 262,144 candidate face-edge pairs. When it fits
in a `u64`, the common coefficient denominator is the product of the
three axis denominators. Each axis denominator is twice the product of the
least common width multiples of its two knot grids. If that scale overflows
and the two knot grids are identical on every axis, the constructor uses
denominator 8. On matching grids each nonzero coefficient is exactly `1/8`.

`faces()` and `edges()` specify the vector order. Both use the positive
coordinate orientation, with x entries first, then y and z, and lexicographic
lower knot indices within each group. At a conduction face the normal knot
locates its plane. On a field edge the transverse knots locate its line.
Use current positive along the face normal and voltage positive along the
edge tangent. A minimum-side positive current enters the conductor and a
maximum-side positive current exits it.

Supply `voltage()` with signed 32-bit edge-voltage integers and `weak_load()`
with signed 32-bit integrated face-current integers. Each returns signed
128-bit numerators in the other grid's order. If the input has `s` counts per
physical unit, preserve each result as the exact fraction with that numerator
and denominator `D * s`, where `D = transfer.denominator()`. For input in
centivolts, the pair `(numerator, u128::from(transfer.denominator()) * 100)`
represents volts. Widen both factors to `u128` when multiplying two `u64` scales.

The current dot product with the voltage numerators equals the voltage dot
product with the weak-load numerators. Either integer dot product can exceed
`i128`. To compute exact work in watts, use arbitrary-precision arithmetic
for the products, sum, and denominator `D * s_current * s_voltage`, then keep
the exact fraction.

Each coefficient pairs the box face-flux reconstruction with the field's
unit-line-integral tensor edge basis. The reconstruction uses the same
axis-affine face-flux interpolant as the registered-box heat model. To use
both models on a circuit, register its oriented currents to these face
slots. The heat comparison also assumes each represented face's conductance
equals the reciprocal of the sum of the physical half-link resistances on
its occupied sides.

The `nonmatching_affine` integration test uses eight conductor cells and
twelve independently registered field cells, with distinct interior cuts
on every axis. It feeds the forward action into the steady solve and applies
the transpose to the returned currents. Exact integration on the common
refinement checks every weak load. The two electrode drive signs give signed
fluid work of 53/8 and −91/8 W, with point certificates for steady circuit
heat of 1171/8 and 1459/8 W. The affine reference current adds 1/8 W of
transverse variance to heat and subtracts the same amount from fluid work.
Run `cargo test --locked --test nonmatching_affine` to replay the fixture.

## Transfer between affine tetrahedra

`TetraTransfer::new` takes two meshes and a candidate common refinement in
shared `i16` Cartesian ticks. Each refinement tetrahedron names a parent in
each mesh. Registration checks exact containment, a separating facet for
each pair within a mesh or within the refinement, and exact volume coverage
for every parent. Either vertex orientation is accepted. The limits are 64
cells per mesh and 128 refinement pieces. A parent pair without a separating
facet requires a different parent mesh or a stronger geometric certificate.
An unseparated piece pair can also be addressed by changing the refinement.

`integrate_field` takes three affine rows per field cell, with coefficients
of `1, x, y, z` in tick coordinates. It returns the component integrals in
conductor order. `weak_load` takes constant Cartesian current densities in
conductor order and returns their integrals against each of the four affine
terms in field order. Both return exact signed numerators over 24. Divide by
the input count scale and multiply by the cube of the physical tick length when
converting tick integrals to physical units.

The `nonmatching_tetrahedra` fixture independently bisects the same solid
along crossing planes. Its pairwise overlap volumes in cubic metres are
`[[12, 6], [6, 12]]`. Two conserved current modes have disjoint supports and
physical resistance 4/9 Ω each. Their checked volume pairings drive two
series branches in the public steady heat solve. Reversing the electrode
drive gives signed fluid work of −756 and 207 W and point heat certificates
of 2106 and 180 W, respectively. Run
`cargo test --locked --test nonmatching_tetrahedra` for the public replay.
For Rust capture checks, follow the setup in the “Rust capture tools”
section of `proofs/README.md` in a source checkout. From the checkout root,
`merci capture check tetrahedral` checks the determinant, moment and action
kernels. Run
`cd proofs && lake build Max.Remeshing.AffineTetrahedralCertificate` from the checkout root
to check the physical work and heat theorems.

### Orientation during affine motion

`TetrahedronMotion::new` takes two tetrahedra in the same Cartesian ticks
and a nonzero `u16` subdivision count. The caller pairs the material
vertices by array position. A successful receipt retains the endpoints
and certifies that their affine interpolation has the starting sign of
the determinant throughout the closed unit time interval.

The checker tests both endpoints, then visits each uniform interval in
time order. It uses scaled integer edge coordinates and checks the mixed
determinants needed for strict positivity after accounting for the
starting sign. `OrientationAtGridPoint` locates a definite failure.
`UncertifiedInterval` identifies the first grid interval that lacks
the required signs. A finer grid can certify more paths, and some
strictly oriented paths need more intervals than the `u16` profile
supports. A moving mesh also needs evidence for collisions between cells.

Run `cargo test --locked --test tetrahedron_motion` for the public
controls and `merci capture check tetrahedral-motion` for the
captured arithmetic and scan.

## Verify exact cancellation across exteriors

`ExteriorCancellationModel::new` borrows the complete original defect and
scalar target from an assembled model. Each original row has a vertex or
seam owner and an exclusive end in the flat array of nonzero coefficients.
The row ends partition the array, including empty rows. Every stencil is
in strictly increasing original column order. The model and the proposed
factor have independent positive common denominators and signed 32-bit
numerators.

`verify_cancellation` takes decoded factor weights keyed by original row
ID. It checks the actual row owners against the admitted region and the
identity `W D = T` on every column used by the selected stencils or target.
In particular, a retained row can read an original state column outside
the retained region. A successful check makes `T y_hat - W (D y_hat - b)`
exact for every `y_hat` and every compatible load `b = D y`, including at
rank loss. The caller supplies the original equation and preserves the
meaning of its row IDs when reusing a witness across exteriors.

Each model stencil has at most 64 nonzero entries. A replay accepts up to
64 factor entries and at most 64 nonzero entries across the selected
stencils and target, counting each stencil separately. Replay borrows
its inputs and reads the selected rows directly. Model admission visits
the whole supplied model. Run `cargo test --locked --test exterior_cancellation`
for the public controls and `merci capture check exterior-cancellation`
from a source checkout for the Charon/Aeneas capture check.

## Verify local tail bounds on attenuating exterior paths

`ExteriorPositivePath::new` uses the same original stencil tables to
admit the entire path. Each vertex has three physical coordinates in
both directories. The constructor checks the owner and complete stencil
of every row, the retained prefix, and the scalar target. A signed edge
of magnitude at most `1/2` leads to the next active coordinate. Active
and weak coordinates can exchange places away from the root. A weak
coefficient can reach zero, changing the physical kernel.

At model scale `s`, the active row has diagonal `s` and numerator
`-edge` at the next active column, with just the diagonal at the last
vertex. The dummy row has diagonal `s`. The weak row has diagonal
`weak` when nonzero and is empty at zero. Every row is owned by its
vertex. The root is unswapped and has `weak = s`, and the target reads
half the original root a coordinate.

`verify_prefix` checks a prepared witness for one to sixteen retained
vertices. It reads one vertex record and one weight per retained vertex,
plus the active port switch at the first omitted vertex. The same
witness can be replayed on any admitted completion with that prefix,
halo switch, and coefficient scale. The weights start at `1/2` and
follow the signed edge recurrence. For `h` retained vertices the receipt
gives certified squared upper bounds of `1/(3 * 4^h)` for the tail and
`1/3` for evaluation, both in the full original Euclidean residual norm.
The exact gains for a particular path can be smaller.
The tail bound concerns corrections to the target for compatible loads.

Replay requires exact weights that fit as `i64` numerators over one
positive `u64` denominator. Admission can succeed for a prefix whose
weights need a wider denominator. For example, at coefficient scale 32
with unit edge numerators the minimum weight denominator is `2^61` for
13 retained vertices and `2^66` for 14.

`evaluate` takes numerators in full original row order and reads only
the retained active rows. Its exact integer result uses the product of
the witness weight denominator and the residual denominator.
Run `cargo test --locked --test exterior_positive_path` for the replay
controls. The `exterior-cancellation` extraction includes path admission,
prefix replay, gain accessors, and evaluation.

## Verify sparse rotation and reset polygons

`RotationResetPolygon::register` checks the complete rotation, reset,
and squared energy matrices in `(x, y, t)` coordinates. The rotation
damps the planar block by `1 - 2^-b` and preserves `t`. The reset sends
the state to `(0, 0, t + x/4)`. The admitted energy is `x² + y² + t²`.

`verify` takes decoded vertices and one sparse convex row per vertex
at the registered damping precision. Each row uses one to three vertex
IDs. For a vertex `(x, y)` at precision `b`, its row must reproduce
`(1 - 2^-b) * (3x + 4y, -4x + 3y) / 5`, the transpose of the registered
damped planar rotation applied to that vertex. Exact arithmetic checks
both coordinates, the convex weights, the reset anchor, and the
radius-1/4 disk. Success certifies a sharp squared energy gain of `17/16`
for every finite word of the two actions.

The profile covers precision through 32, up to 4096 vertices, and
up to 128-bit vertex words and 320-bit weight words. Replay uses fixed
scratch space. Run `cargo test --locked --test rotation_polygon` for
the public controls. In a source checkout, the Registered sparse polygon
replay in Rust section of `proofs/README.md` describes the Charon/Aeneas
capture and the Lean soundness theorem.

## Verify exact work and curl

`WorkCurlSystem::new` registers borrowed work equations `T v = b` and
curl equations `C v = c` in the same column order. Pass each block as
row-major `i32` coefficients and one `i32` right-hand side per row.
Multiply each rational equation and its right-hand side by the same
positive denominator before registration. Each block accepts up to 64
rows with up to 64 shared columns. Empty blocks and zero columns are valid.
The caller assembles the tables in its physical mesh and orientation.

`check_primal` verifies every row for a vector of `i64` numerators
over one positive `u64` denominator. `check_dual` verifies two sets
of signed `i64` row weights on the registered equations. The combined
column sum must be zero and the combined right-hand-side pairing must be
nonzero. A successful dual check proves that the registered equations
have no rational solution. An error identifies a shape or the failed
witness check. Both actions use exact `i128` arithmetic without allocation.

The bipyramid tests independently split the axial edge of an affine
tetrahedral mesh. At source and target fractions `5/8` and `7/8`, the two
axial probes admit a curl-free one-third gradient. The signed axial
difference and one equatorial probe admit an exact dual obstruction for
the same target curl. Run `cargo test --locked --test work_curl` for the
public replay and `python3 verification/work_curl_bipyramid.py` to check
the saved Rust fixture by exact integration. From a source checkout,
`python3 verification/work_curl_bipyramid.py --check-lean` also checks the
Lean fixture data. With the pinned tools, `merci capture check work-curl`
replays the captured verdict kernels and
`cd proofs && lake build Max.Whitney.WorkCurlBipyramid` checks their fixture verdicts.

Regenerate the fixture files from the source checkout root with these commands.

```sh
python3 verification/work_curl_bipyramid.py --emit-rust > tests/fixtures/work_curl_bipyramid.rs
python3 verification/work_curl_bipyramid.py --emit-lean > proofs/Max/Whitney/WorkCurlBipyramidData.lean
```

## Verify a quantitative curl budget

`CurlBudgetSystem::new` registers signed work `T v = b` and a factored
curl Gram `C^T diag(w) C / m` in one edge order. The work table uses
positive row clearing. Each curl component is an integer row with a
positive weight numerator `w[i]` over the common positive denominator
`m`. When clearing a curl row by `h`, divide its weight by `h^2`.
The supplied measure and orientation define the physical units.

`check_primal` checks `T x = d b` and the image `p = C x` of a
rational candidate `x / d`. It admits the witness at equality with the
squared budget. `check_adjoint` checks `r = C q` and
`C^T diag(w) r = T^T y` on every edge for an integral lift `q` and
signed multiplier `y`. With `E = sum(w[i] r[i]^2) > 0`, it excludes the
budget only if `(y^T b)^2 / (m E)` strictly exceeds the squared limit.
This bounds all fields satisfying the registered work, including any
kernel correction. A refused witness leaves that conclusion uncertified.

The system borrows up to 64 rows per table and 64 common columns.
Coefficients and curl image numerators use `i32`. Edge and multiplier
numerators use `i64`. Weight numerators and positive scales use `u32`.
Unrepresentable cross products return `ComparisonOutOfRange`.

On the axial bipyramid split at `1/3` and `2/3`, the two signed work
rows force minimum squared curl `3920400/345989`. The verifier excludes
curl budget `3` and admits `7/2`. Run
`cargo test --locked --test curl_budget` for the public API and
`python3 verification/curl_budget_bipyramid.py --check-lean` for the
geometry-to-Gram regression in a source checkout. With the pinned tools,
`merci capture check curl-budget` recaptures both verdict kernels,
and `cd proofs && lake build Max.Whitney.CurlBudgetBipyramid` checks their physical
conclusions.

## Freeze signed work across transfers

`FrozenWorkSource::new` borrows the original source coefficients `a` and
the signed cross Gram `G` for a fixed, ordered test basis. The caller
supplies the physical assembly and orientation. Register up to 64 source
coordinates and 64 tests, with row-major `i32` Gram numerators and `i64`
source and moment numerators. Each table or vector has its own positive
`u32` denominator.

`check_receipt` verifies every entry of `m = G a`. The receipt borrows the
checked moments and the original registration. Carry that receipt with
each new native field. Evaluation requires its originating registration
and takes `i32` test coefficients in the declared order over a positive
`u32` denominator. It returns exact signed work `d^T m` as an unreduced
`i128/u64` fraction. Every bound and evaluation uses the supplied basis
and units.

The bipyramid fixture changes the split from `1/3` to `1/2` to `2/3`.
It checks both sides of each native mass equation and keeps evaluating
the same receipt across the chain, including a signed test whose native
work reverses sign. Run `cargo test --locked --test frozen_work` and
`python3 verification/frozen_work_bipyramid.py --check-lean` from the
source checkout. With the pinned tools, `merci capture check frozen-work`
checks the captured kernels and `cd proofs && lake build Max.Fracture.FrozenWorkBipyramid`
checks their physical replay.

## Check a curl budget against frozen work

`ReceiptCurlBudgetSystem::new` uses a checked receipt from the expected
original registration to set the target work. Supply integer coefficients
in the receipt's declared test order, with each physical row already
multiplied by its positive integer scale. The constructor applies those
same scales to the original moments and reports the first fractional or
out-of-range RHS. The curl metric uses the same target trial columns. The
caller supplies both physical assemblies.

The three-split bipyramid keeps all five original signed work rows. The
final native projection fails the first of them. A target that realizes
the frozen work meets squared curl budget `212`, and an equilibrated
adjoint excludes `211` for every target realizing that work. The trial
basis uses the curl-free all-ones edge vector divided by fifteen as its
first vector and keeps the other four inward edge vectors. This keeps
the exact witnesses within the existing word widths.

Run `cargo test --locked --test receipt_curl` and
`python3 -B verification/receipt_curl_bipyramid.py` in the packaged crate or
source checkout. In a source checkout, add `--check-lean` to compare the
Lean fixture too. From the checkout root with the pinned tools,
`merci capture check frozen-work curl-budget receipt-curl` recaptures the receipt, RHS clearing,
and budget kernels. Run `cd proofs && lake build Max.Whitney.ReceiptCurlBipyramid`
from the checkout root to check their physical composition.

## Check a rational ellipsoid of frozen work

`ReceiptEllipsoidCurlSystem::new` checks that the original signed receipt
belongs to the declared source and equals `b₀ + Lz` at a supplied parameter
inside `zᵀDz ≤ 1`. Rows follow the source test order. The caller supplies
the physical work map `T` and the curl component map `C` with its positive
diagonal weights `W`. The parameter metric uses a unit upper triangular
factor and positive diagonal weights.

`check_reachability` checks an affine lift of the whole frame through
`T`. The checked lift supports admission by a weighted-square factor,
strict exclusion by an equilibrated direction and support solve, or mixed
feasibility by witnesses at two parameters. A range obstruction certifies
that some datum is unreachable. Budget values bound squared
curl in the supplied physical metric.

Supply each row-major table or vector as nonempty chunks of signed
`i64` numerators with local positive `u64` denominators. The dimension
limit is 64, with one extra column for the center and up to 65 rows in
its augmented upper factor. Checked 128-bit arithmetic can return
`ArithmeticOutOfRange` even for a mathematically valid certificate.

Run `cargo test --locked --test ellipsoid_curl` and
`python3 -B verification/ellipsoid_curl_fixtures.py --check-rust`.
The Whitney controls check the original oriented edge work, closed
admission, strict exclusion, and mixed feasibility. At the rank-three
sharp budget `17/6`, Rust rejects two proposed rational upper witnesses
and accepts a rational witness at budget `3`. The Lean hard-case theorem
shows why every rational multiplier fails at `17/6`.

From the checkout root, use the pinned tools and run
`merci capture check frozen-work ellipsoid-curl` to check the captured receipt
kernel and the rational checks called by the Rust verifier. Use
`python3 -B verification/ellipsoid_curl_fixtures.py --check-lean` to check
the shared tables. In `proofs`, build `Max.Whitney.EllipsoidCurlCapturedControls`
for the replay and `Max.Whitney.EllipsoidCurlWhitneyVerdict` for near-neutral
admission at `121/150`, strict exclusion at `1/2`, and mixed feasibility
at `27/50`. These proofs use the captured receipt scan and checked word
operations. The physical conclusions use signed work and curl assembly
premises for the supplied tables.

## Verify a sharp reciprocal gradient defect

Register the two affine residual blocks with
`ReciprocalGradientSystem::new`. The objective is the sum of `w (L F - b)^2`
over the forward and reverse rows. Each block takes up to 64 rows and both
blocks share up to 64 columns. Coefficients and right-hand sides use
row-major `i32` data with one positive rational `u64/u64` weight per row.
If a row is multiplied by a factor `h` to clear its denominators, divide
its weight by `h^2`.

For physical assembly, use the forward gradient commutator and the reverse
commutator with the physical mass adjoints. In rational mass-orthogonal
coordinates, one can use the signed work matrix `X = M_target F` as the
unknown and reconstruct the reverse action as `M_source^-1 X^T`.
Weight each squared entry of a commutator by its output mass divided by
its input mass, then account for the row clearing. The caller supplies
this assembly, including the prescribed scalar transfer and orientation.

`check_minimum` verifies a candidate with a common positive `u32`
denominator `d`, exact `i32` residual numerators `r = L x - d b`, and
`i64` weighted residual numerators `z` with `w r = z / lambda` for a
positive `u32` denominator `lambda`. It checks the combined `L^T z = 0`
and returns the exact minimum as the unreduced fraction
`sum(r z) / (d^2 lambda)`. The normal equations suffice even with free
columns. The verifier borrows the tables, uses bounded integer arithmetic,
and reports which validation or equation failed.

The two physical controls keep all five edges in each frame. The
`1/3` to `1/2` split has minimum squared defect `13225/39168`. The `1/3`
to `2/3` reflection has zero defect. Run
`cargo test --locked --test reciprocal_gradient` and
`python3 verification/reciprocal_gradient_bipyramid.py --check-lean` from
the checkout root. With the pinned tools, run
`merci capture check reciprocal-gradient` to check the captured
kernel and `cd proofs && lake build Max.Whitney.ReciprocalGradientBipyramid` to
check the two verdicts and their physical sharpness.

## Verify Whitney curl budgets across two patches

`WhitneyPatchCurlSystem::new` checks a common refinement of two affine
tetrahedral meshes. It verifies face-to-face separation within each mesh,
keeps the declared directed edge order, and partitions the target cells between
two nonempty patches. Unlisted edge coefficients are zero. The geometric
checks can refuse pairs that lack the required separating facet.

`WhitneyPatchSource::new` binds the original coefficients and signed Gram to
the physical declaration, including the exact test combinations and positive
tick length. Check the receipt through `source.frozen_work()`. Admission uses
the frozen declaration and checks that the receipt comes from that source.
It integrates the signed Whitney cross Gram from the refinement and compares
every entry with the original Gram.
The target work rows and unweighted physical squared-curl metric come from the
owned target cells. Edge coefficients represent oriented line integrals. For
physical tick length `h`, the work Gram scales by `h` and the curl Gram by `1/h`
relative to their tick-coordinate values.

The global and patch primal methods check the original work and a closed
squared-curl budget. The patch method also checks equality on shared edges.
Adjoint checks require a common work covector. Local adjoints use one reaction
in the shared edge order, with its opposite on the right. Strict exclusion
requires a squared work pairing strictly larger than the budget times the
adjoint energy. At zero energy the strict test requires a nonzero pairing.

The adjoint contract is the same here and on chains, trees and seam graphs.
Local adjoint fields need not agree on shared edges. In the submitted field
coordinates of a patch, with curl Gram `A`, work map `W`, trace map `T`,
adjoint `z`, common covector `y` indexed by work rows and `r` the signed sum
of the patch's incident reactions in its trace order, replay checks
`Az = Wᵀy + Tᵀr`. The strict comparison must also hold. `Balanced.excludes` in
`Max.Whitney.WhitneyPatchGraphSoundness` proves that, with positive semidefinite local
curl forms, these conditions exclude every global field with the original work
and squared curl at most the budget. Only the primal checks trace agreement.

`check_charts` prepares reusable stationary lifts. Let `H` stack the full
trace and original work rows, `P` select retained rows, `L` lift retained
coordinates, and `A` be the local curl Gram. Replay checks `PL = I`,
`H = HLP`, and `LᵀA = (LᵀAL)P`. Reduced witnesses then use the stored
trace, work, and energy tables. Full patch and global replay remain available
when a proposed chart fails or exceeds the arithmetic range.

The fixed profile admits at most 64 cells per mesh, 128 overlap pieces,
64 edges per basis, and 64 test rows. Witness entries use `i64` numerators
with positive `u64` denominators. An arithmetic range error leaves the
budget decision open.

Run `cargo test --locked --test whitney_patch_curl` and
`python3 -B verification/whitney_patch_curl.py` for the independently split
bipyramid. In the five-edge target span, global, patch, and reduced
witnesses admit squared curl `140625/11858` at equality and certify strict
exclusion at `140624/11858`.
The two local fields have four coordinates each. Their checked charts
have three each and require two 4 by 3 lifts at preparation. The same
global field uses five coordinates. The three shared reaction entries and
one work multiplier are additional to either patch adjoint payload.

In a source checkout, `python3 -B verification/whitney_patch_curl_lean.py --check`
verifies the Lean data from the same exact geometry. From the checkout root,
`merci capture check tetrahedral frozen-work ellipsoid-curl` checks the
pinned translations. Build `Max.Whitney.WhitneyPatchBipyramidReplay` and
`Max.Whitney.WhitneyPatchBipyramidAdjointReplay` in Lean to check the captured
arithmetic, the weak-curl threshold in the registered span, and the signed
interface reactions. Rust tests exercise admission and all three public
replay paths.

## Verify Whitney curl budgets across a chain

`WhitneyPatchChainGeometry` declares the same affine meshes, common refinement
and directed edge frames, with a dense, nonempty sequence of target cell
owners. `WhitneyPatchChainSource::new` binds the original signed Gram and
coefficients to this declaration. Check a receipt through that source's
`frozen_work()` and pass it to `WhitneyPatchChainCurlSystem::new`. Admission
checks the overlap, every cross-Gram entry and the running-intersection
condition. An active edge must occur on a contiguous interval of patches.
The checker derives these occurrences from admitted cell incidences.

Submit one field slice per patch in the order returned by `patch_edges`.
The primal checks agreement on each adjacent seam, the sum of the original
signed work and the closed squared-curl budget. The adjoint uses one work
covector and a reaction on each seam in `seam_edges` order. An interior
patch receives its outgoing reaction minus its incoming reaction. A spine
shared by several seams occupies one row in each incident patch trace.
The chain stores local forms and seam lists.

`check_charts` accepts one `WhitneyChartEvidence` per patch and checks the
same completeness and stationarity identities as the two-patch verifier.
Chart trace coordinates come from the union returned by `patch_trace_edges`.
The checked charts replay reduced fields and the same receipt and reactions.
A chain can have one patch or empty seams. The profile allows up to 64
patches and 64 cells per mesh, 128 overlap pieces, and 64 selected edges
and work rows. Arithmetic range failure leaves the budget decision open.

### Four-patch chain

The chain splits opposite ends of a four-tetrahedron fan in the source and
target meshes. Each mesh has five cells, with six certified overlap pieces.
The same directed spine edge crosses all three seams. The full and reduced
chain paths check the original signed work `1/320` with a single receipt.
The two-patch prefix/suffix cuts provide a separate control. The exact
threshold in the registered eight-edge target span is `65347/3279827360`.
Swapping the middle owners creates a gap on a selected target edge.

| Patch | Full width | Trace rank | Work rank | Work rank beyond trace | Chart width |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 4 | 2 | 1 | 1 | 3 |
| 1 | 3 | 3 | 1 | 0 | 3 |
| 2 | 3 | 3 | 1 | 0 | 3 |
| 3 | 4 | 2 | 1 | 1 | 3 |

Six independent seam equalities reduce the broken full width from 14 to 8
and the broken chart width from 12 to 6. The single aggregate work constraint
has rank one on both matched spaces. The endpoint charts need a work
coordinate beyond their trace. Reusing the source coefficient words in the
target frame would give work `109/160`, which fails the frozen constraint.

The exact oracle reports maximum numerator/denominator bit lengths for
individual operations and ordered sum prefixes. Chart identity checks reach
`15/18` bits after reduction and `17/18` before reduction. Projecting and
lifting the witness reaches `29/39` and `33/41`. The receipt checks reach
`10/11` reduced and `12/12` in checked integer words. The full and reduced
public chain paths each reach `46/64` bits in both measurements. The
two-patch prefix/suffix cuts peak at `47/64` in left-then-right row order.
The measurements cover the fixture's certificate arithmetic. Geometry
assembly and witness construction have separate costs.

Run `cargo test --locked --test whitney_patch_chain` and
`python3 -B verification/whitney_patch_chain.py --check-rust` from either
the source checkout or the Cargo archive. In a source checkout, use
`python3 -B verification/whitney_patch_chain.py --check` to check both
generated fixtures. After checking the `tetrahedral` and `ellipsoid-curl`
captures above, build
`Max.Whitney.WhitneyPatchChainPhysicalReplay` in Lean. The replay runs the captured
support scan, strided dot products, carried energy accumulator and signed
stationarity checks on the four full and reduced blocks. It binds them to
the original receipt and proves the exact threshold for the physical weak
curl.

## Verify Whitney curl budgets across a patch tree

`WhitneyPatchTreeGeometry` pairs a chain declaration with one parent per
nonroot patch. Patch 0 is the root and every parent precedes its child, so
the links form one tree. Seam `i - 1` joins patch `i` to its parent and holds
their shared edges, possibly none. `WhitneyPatchTreeSource::new` binds the
original signed Gram and coefficients. Check a receipt through that source's
`frozen_work()` and pass it to `WhitneyPatchTreeCurlSystem::new`. Admission
first bounds the patch count at 64 and refuses a malformed parent list by
patch. It then applies the chain's receipt, geometry, ownership and
cross-Gram checks. The patches containing each active edge
must induce a connected subtree. The checker counts the members that are the
root or lack their parent and accepts at most one.

A patch trace is the union of its parent seam and all child seams. The primal
checks agreement on every seam, the original signed work and the closed
squared-curl budget. The adjoint takes one reaction per seam in `seam_edges`
order. A reaction acts positively on the parent and negatively on the child,
so each patch balances its child reactions minus its parent reaction. Charts,
reduced replay and bounds are those of the chain. Parents `[0, 1, ..., n - 2]`
reproduce the chain's seams, traces and verdicts. Once the patch-count and
parent checks pass, they also reproduce its errors, wrapped in
`WhitneyPatchTreeError::Patches` with tree seam indices. A path of more than
64 patches reports `PatchCount` even with a foreign receipt.

The completeness theorems give the converse of `Balanced.excludes` for the
adjoint contract of the two-patch section. Over any ordered field, on a glued
cover with finitely many patches and seams, finite patch supports and positive
semidefinite patch energies, every true exclusion at a nonnegative budget has
a balanced certificate
(`WhitneyPatchGraphCompleteness.balanced_exclusion_iff`, with
`Tree.exclusion_iff` on an admitted rooted tree and `Chain.exclusion_iff` on a
chain with interval occurrences). On a glued cover with finitely many patches
and seams, every unreachable work has a separator (`unreachable_iff`). The
rational case is the one a Rust witness lives in. `Physical.exclusion_iff` is
the real-valued statement on a certified mesh with a glued seam graph, where
feasibility ranges over target fields in the span of the registered edge
basis. All of these are existence results in exact arithmetic and do not bound
certificate words. A failed check, whether a
rejected primal (`TraceMismatch`), a rejected adjoint (`PatchEquilibrium`,
`AdjointDoesNotExclude`) or an arithmetic or allocation failure, leaves the
feasibility question open.

### Branching four-patch tree

A central target tetrahedron carries one tetrahedron on each of three faces.
The source splits one outer cell and the target splits another, with six
certified overlap pieces. Patch 1 is the hub, with parents `[0, 1, 1]`.
Target edges 0, 1 and 2 are its spokes. Each lies on the hub and two outer
patches, and edge 2 lies on both children of the hub. Every seam has two
edges. Edge 1 lies on patches 0, 1 and 3, a gap in patch order, so the chain
constructor refuses this ownership with `RunningIntersection { edge: 1 }`.
The full and reduced tree paths check the original signed work `23/720` with
a single receipt. They admit squared curl `70127/1736656` at equality and
exclude `70126/1736656` strictly. Each of the three arc cuts gives the same
threshold through the two-patch verifier.

| Patch | Parent | Full width | Trace rank | Work rank beyond trace | Chart width |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | root | 4 | 2 | 1 | 3 |
| 1 | 0 | 3 | 3 | 0 | 3 |
| 2 | 1 | 4 | 2 | 1 | 3 |
| 3 | 1 | 4 | 2 | 1 | 3 |

Six independent seam equalities reduce the broken full width from 15 to the
nine-edge target span and the broken chart width from 12 to 6. The hub trace
fills its frame, so a hub chart with a work coordinate exceeds its width.
Reusing the source coefficient words in the target frame would give work
`-47/1080`. The full tree path reaches `39/44` bits after and before
reduction. The reduced tree path reaches `37/43` and `43/44`, and the arc
cuts peak at `39/44`.

Run `cargo test --locked --test whitney_patch_tree --test whitney_patch_tree_cuts`
and `python3 -B verification/whitney_patch_tree.py --check-rust` from either
the source checkout or the Cargo archive. The oracle integrates both meshes
exactly, decides running intersection by search over the declared arcs and
derives each seam reaction from the residual of the child's subtree. Use
`--check` to also replay the four-patch chain as a path-parent tree and check
the chain's Rust fixture. In a source checkout, `--check-lean` also checks the
generated Lean data. After checking the `whitney-tree`, `frozen-work`,
`tetrahedral` and `ellipsoid-curl` captures, build `Max.Whitney.WhitneyPatchTreePhysicalReplay` in
Lean. The replay runs the captured parent scan and top count on the declared
parents and every edge's patch occurrences. It then runs the strided dot
products, carried energy accumulator and signed stationarity checks on the
four full and reduced blocks. Each hub force adds the child reactions in seam
order before subtracting the parent reaction. The target mesh is not convex,
so each exterior facet is separated from every cell by a facet plane. The
replay binds these checks to the original receipt and proves the exact
threshold for physical weak curls in the registered nine-edge target span.
Fields outside that span, such as nodal gradients, are not covered.

## Verify Whitney curl budgets across a seam graph

`WhitneyPatchGraphGeometry` pairs a chain declaration with declared seams
`[left, right]`, `left < right < patch_count`, in strictly increasing
lexicographic order. The checker computes each seam's edges as those its two
patches share, possibly none. `WhitneyPatchGraphSource::new` binds the
original signed Gram and coefficients. Check a receipt through that source's
`frozen_work()` and pass it to `WhitneyPatchGraphCurlSystem::new`. Admission
bounds the patch count at 64 and the seam count at 2016 before reading a
seam, and refuses a reversed, out-of-range, repeated or unordered pair by
seam. Strict order is a canonical form, not a soundness requirement: the
Lean gluing theorems hold for any seam list, repeated pairs included. It then
applies the chain's receipt, geometry, ownership and cross-Gram checks. For
each active edge, every patch containing it except the least needs a declared
seam from a smaller patch containing it. This scan is sufficient for
connected occurrences, not necessary. Seams `[0, 2]` and `[1, 2]` join an
edge on all three patches through patch 2, yet patch 1 has no seam from patch
0 and is refused. Adding `[0, 1]` repairs it.

A patch trace is the union of its incident seams. Admission contract: the
primal checks agreement on every declared seam, the original signed work and
the closed squared-curl budget, so a passing witness glues to one global field
within the budget. Exclusion contract: the adjoint takes one work covector and
one reaction per seam in `seam_edges` order, positive on the lower patch and
negative on the higher. Each patch balances its lower-end reactions minus its
higher-end reactions, each summed in seam order and joined by one
subtraction, and the squared pairing must strictly exceed the budget times
the adjoint energy. Every declared seam adds
one reaction entry, of width zero when its patches share no edge. A redundant
seam adds self-stresses only when it closes a cycle on a shared edge. It
preserves the exact feasibility threshold.
A witness written in the changed reaction coordinates can still overflow in
checked replay, because each patch sums its reactions in seam order before
cancelling, even when the net patch forces agree. Rooted
parents give the sorted pairs `(parent, child)`. On them the scan agrees with
the tree's top count and the force order is the tree's children-then-parent
order, so trees and chains keep their seams, traces, reactions and verdicts.

### Cyclic three-wedge ball

Target wedges `abc0c1`, `abc1c2` and `abc0c2` about the axis `ab` fill the
bipyramid with `a, b = (0, 0, ∓1)`, `c0 = (1, 0, 0)`, `c1 = (0, 1, 0)` and
`c2 = (-1, -1, 0)`. The source cuts the same ball along `c0c1c2` into two
cells, with six certified overlap pieces. Each wedge is a patch and every pair
of wedges shares an axis face, so the face seams form a 3-cycle. The single
test `f = M⁻¹Ae(c0c1)` has denominator 33 in the full ten-edge target space.
The source gives frozen work 1, while its words on the same target edges give
`13/3`. The conforming minimum is `E(1) = 3/4`.

No rooted tree on the wedges has running intersection. The tree constructor
refuses all twelve tested registrations, six wedge labelings under two parent
arrays, which cover all nine rooted trees on the three wedges. With all three
seams the full and reduced graph paths admit squared curl `3/4` at equality
and exclude
`2/4` and `3221225468/4294967292` strictly. The scan refuses each two-seam
list. Without seam `02`, the wedge-0 gradient at `c0` scaled to unit work has
zero curl and agrees on seams `01` and `12`, so those two arcs alone would
admit budget 0. Added to the conforming adjoint, the same gradient breaks
seam `02` but keeps balance and energy, and still excludes both budgets below
`3/4`. Flipping one reaction sign still fails balance.

| Patch | Full width | Trace width | Work rank beyond trace | Chart width |
| --- | ---: | ---: | ---: | ---: |
| 0 | 6 | 5 | 1 | 6 |
| 1 | 6 | 5 | 0 | 5 |
| 2 | 6 | 5 | 0 | 5 |

Nine seam equalities have rank eight, since the axis lies on all three seams
and carries one self-stress. They reduce the broken full width from 18 to the
ten target edges and the broken chart width from 16 to 8. Adding `(1, -1, 1)`
to the axis reactions in seam order keeps both verdicts, since patch 2 reads
both of its higher seams there. With `(1, -1, 2)` patch 1 fails balance. The
full and reduced graph paths reach `30/31` bits after reduction and `32/33`
before, set by the comparison at the tight budget.

Run `cargo test --locked --test whitney_patch_graph --test whitney_patch_graph_trees --test whitney_patch_graph_cuts`
and `python3 -B verification/whitney_patch_graph.py --check-rust` from either
the source checkout or the Cargo archive. The oracle integrates both meshes
exactly, certifies the minimum by stationarity, decides connectivity by search
over the declared pairs and derives reactions edgewise. Use `--check` to also
replay the branching tree and the four-patch chain as sorted pairs in graph
order and check their Rust fixtures. In a source checkout, `--check-lean`
also checks the generated Lean data. After checking the `whitney-graph`
capture, build `Max.Whitney.WhitneyPatchGraphReplay` in Lean. With seam words of equal
length, as `graph.rs` builds them (checked by inspection),
`Max.Whitney.WhitneyGraphKernelSoundness` proves that the captured declaration scan
cannot fail and returns `None` if and only if every pair is ordered, below the
patch count and strictly increasing, and otherwise `Some` of the least failing
seam. After that `None`, the captured earlier-neighbor scan cannot fail; on
words recording a Lean seam list and one entry per patch it accepts an edge if
and only if its occurrences pass `EarlierNeighbors`, so passing scans give
`Glued`. The replay runs both scans on the face seams and every edge's
occurrences, proves the face seams `Glued`, and shows each two-seam list
refused at its first failing edge. It proves the nonconforming adjoint above
balanced, unmatched on seam `02`, and excluding `2/4` and
`3221225468/4294967292` through `Balanced.excludes`, in full coordinates only.

The `whitney-verdict` capture covers the shared chain, tree and graph witness
decoders and verdict loops. From `proofs/`, run `max-proof-extract check frozen-work ellipsoid-curl whitney-verdict --repo-root ..`
then `lake build Max.Whitney.WhitneyWitness Max.Arithmetic.CheckedRefinementRefusal`. On registered
tables and the original receipt, the proofs give the first returned shape,
allocation or verdict failure and its public payload. The adjoint adds lower
and higher reactions in separate seam-order sums before one subtraction.
The verdict decides the exact word-level predicate when arithmetic completes.
Checked arithmetic refusal leaves the budget decision open.

## Verify a bounded planar Whitney remap

`PlanarWhitneyRemap::register` accepts a conforming planar mesh of two
through sixteen counterclockwise triangles on integral grid ticks. The
triangles must connect through full edges, and each boundary vertex must
have exactly two incident boundary edges. Registration bisects one
boundary edge at its midpoint, inherits the parent's cellwise constant
material, and assembles the exact electric Whitney masses. The
magnetic flux sum uses both child fluxes in the parent orientation. Inherited
magnetic weights and equal child areas make this sum contractive.

Each edge is oriented from the smaller vertex ID to the larger one. The
maximum face-dual distance of an unchanged edge's incident cells gives its
write release layer. Even at a seam, an edge copies if one incident cell lies
beyond the requested radius. Both boundary subedges and the new median point
toward the appended midpoint.

Submit the two projected detail columns and the writable correction `T` in
original coarse edge order. Replay checks the original mass residual, the
original face circulations of both tables, all protected rows, and the full
two-detail gain inequality. The nonnegative excess `e` bounds squared
physical gain by `1 + e`. A successful check returns a writer borrowing its
registration and owning its accepted correction. Its `apply` method evaluates
the exact old-edge trace plus `T` times the extracted details. Uncorrected
unchanged rows retain their rational words. Exact arithmetic and output
width failures return an error before exposing a result.

A failed candidate budget check leaves open whether another map passes at
the same radius. The radius-one fan regression exercises its optimum at
`8/25` excess and the combined-detail PSD check. Run
`cargo test --locked --test whitney_remesh` for the native controls.

### Replay an annulus vacuum time edge

On a registered annulus, `verify_loop_time_edge` checks preservation of the
literal counterclockwise inner-boundary integral on the coarse return.
`verify_harmonic_time_edge` checks preservation of the original-mass
projection coefficient onto the unit-circulation harmonic field. Submit
both meshes' representatives for the harmonic check. They must have zero
curl and zero mass pairing with every nodal gradient. The two entry points
return distinct writers and observation types.

Both writers retain the original curl, signed flux and squared gain
guarantees. They also check coarse Gauss charge against inherited nodal
tests by testing the mass image of the write's two deviations from
projection. Submit exact before and after fine fields and a positive
duration in `PlanarVacuumStep`. The writer checks both vacuum midpoint
equations in the registered masses before returning the coarse field.
Midpoint conserves energy and harmonic amplitude. Literal loop circulation
can evolve during the step. The composed squared gain is at most
`1 + excess`.

The nonclosed replay starts with an injected harmonic electric field and
a magnetic wave on the two fine children. Its harmonic amplitude stays at
`1` while the literal loop reading changes from `1` to `44/53`. The two
checked writers preserve their respective readings on return. Run
`cargo test --locked --test whitney_remesh_period` for these controls.

### Capture two reads of the original annulus history

`PlanarWhitneyRemap::verify_loop_observation` prepares the signed inner
loop at capture and after one positive rational vacuum midpoint step.
Supply the original-mass projected columns and a fine electric wave in
the registered edge order. Replay checks both projection columns, their
signed curl, and the normalized wave. Let `p` be the fine face vector
with `+1` on the first child, `−1` on the appended child, and zero
elsewhere. On a curl-admitted split, solve `M_e v = Cᵀ M_b p` using
the original fine masses and signed fine curl `C`. Divide `v` by its
signed first-child curl to get `w`. Replay requires `C w = p` and
`M_e w = (wᵀ M_e w / (pᵀ M_b p)) Cᵀ M_b p`.

Declare the fine Gauss pairing against the inserted vertex's nodal
gradient. Together with the coarse projection it fixes the original
fine Gauss datum. Capture checks this pairing and the input's original
energy budget. It retains the physical coarse projection and zero, one,
or two additional scalars. A single retained combination uses weights in
current, future order. Weights `[1, 0]` preserve the current loop exactly
when it sees the hidden wave. Two coordinates give both reads exactly.

`CapturedPlanarLoop::read` checks a supplied coarse arrival against the
declared midpoint equations on the lifted endpoints. It returns estimates
of the two original fine loop integrals and a bound on the sum of their
squared errors in loop units. The joint bound uses the original energy
remaining after the coarse, stationary Gauss, and retained observation
charges. A stale endpoint, insufficient energy budget, excessive joint
error, or exact arithmetic failure returns a typed error.

### Replay a declared midpoint word

`PlanarWhitneyRemap::verify_loop_word` uses the same projection and wave
witnesses for a chronological word of at most 64 positive rational durations.
Declare a nonempty, strictly increasing set of prefix lengths. Prefix zero
reads the capture, including for an empty word. One retained combination
takes one weight per declared prefix. The plan owns its schedule and binds
it to the registered original reference.

Capture charges the coarse projection, stationary Gauss contribution, and
any retained coordinate once against the original energy budget. Let `L` be
the remaining budget and `H` the two-mode original mass. For the residual read
rows `q_j` at the declared prefixes, capture checks that
`squared_tolerance * H - L * Σ_j q_jᵀ q_j` is positive semidefinite.
This two-by-two check includes the cross term for any number of declared
prefixes. Both hidden coordinates give exact reads.

Supply one coarse arrival per duration to `CapturedPlanarLoopWord::read`.
Replay checks every lifted midpoint from its actual predecessor before
returning signed estimates in declaration order. The bound covers the
sum of squared errors over those estimates on the original fine word.
Preparation, capture, and replay may refuse exact arithmetic outside the
supported width. Schedule storage and replay work grow with the word even though
capture adds at most two field-dependent scalars.

### Refresh the fixed PEC square projection

`VerifiedPlanarPecSquareBank` checks a two-row encoder for the unit square
with eight counterclockwise fine triangles and PEC electric boundary data.
The electric tensor is the identity and the magnetic coefficient is one.
With consistent masses `M_e` and `M_b` and signed curl `C_f`, the original
midpoint generator is `[[0, M_e⁻¹ C_fᵀ M_b], [-C_f, 0]]` and the energy
norm is `sqrt(eᵀ M_e e + bᵀ M_b b)`.

The chart uses the pullback of those masses and encodes zero Gauss charge
at the center and zero total signed flux. The three output rows read the
projected oriented coarse diagonal, lower-right signed flux, and
upper-left signed flux in that order and in fixed units.

The checker binds the chart mass and inverse, generator invariance, and
original-energy skew identity. It checks the reconstruction residual,
generator defect, and observed covariance using symmetric diagonal
dominance, and requires the covariance to commute with the reduced skew
generator. The two encoder rows and all three reconstruction rows have
fixed sizes.

Capture checks the original energy radius and keeps the exact coarse
projection and two field scalars. `replay` starts from those two values
on every call and returns signed estimates after each positive midpoint
step. For a prefix of elapsed time `t`, the Euclidean error of the three
components is at most `radius * (reconstruction_bound + t * defect_bound)`.
Use `coarse()` for the exact initial projection. Replaying an empty word
returns an empty vector. Replay uses at most 64 steps and the actual elapsed
duration determines the error budget. Checked exact arithmetic may refuse
a wide intermediate. The return values have signed 128-bit numerators and
positive 128-bit denominators.

## Admit a remesh step certificate

`ledger_step::verify` admits one remesh step in active coordinates. A `Step`
holds the Gram table `G` of the active fields, the Gram table `D` of their
target residuals, the read `h` of each residual, a positive weight `a`, a
nonnegative coefficient `c`, and a factor `L`, `d` with unit lower-triangular
`L`. Every table carries `i128` numerators over one `NonZeroU64`
denominator, and square tables are row-major. The dimension runs from 1 to
`MAX_DIMENSION`, which is 8. Zero denominators, a nonpositive weight and a
negative coefficient cannot be represented.

With `W = 2c D - a h hᵀ - G/a`, replay requires every pivot to be
nonnegative and every row of `E = W - L diag(d) Lᵀ` to satisfy
`E[i][i] >= Σ_{j≠i} |E[i][j]|`. Symmetric `G` and `D` make `E` symmetric.
A symmetric dominant `E` and `L diag(d) Lᵀ` with `d >= 0` are positive
semidefinite, so acceptance means that `W` is positive semidefinite. An
exact factorization is the case `E = 0`, and the dominance slack lets a
producer round `L` and `d` to small denominators. Only `verify` constructs
an `Admitted`, which keeps the checked step and its coefficient. That `G`,
`D` and `h` are the tables of a particular mesh pair is an input, not a
check.

Checks report the first failure in this order: the dimension, the lengths
of `G`, `D`, `h`, `L` and `d`, the symmetry of `G` and then of `D`, the unit
pattern of `L`, the pivot signs, and the rows of `E`. Within a row an
overflow is reported before dominance, and a refuted row ends replay.
`Error` separates malformed input, refutation of the certificate, and
resource refusal. Replay clears denominators in signed 512-bit words without
allocating and refuses any intermediate of magnitude `2^512` or more. The
denominator multipliers take at most 448 bits, so an arithmetic refusal can
occur only while computing a row of `E`.

`tests/ledger_step.rs` admits the three nontrivial steps of the diamond
remesh word with coefficients `1247/10000`, `11/100` and `397/10000`, using
factors rounded to multiples of `2^-24`, and a constructed step of dimension
8. For a deterministic corpus of
small constructed and perturbed steps, it checks
`a (h·u)² + uᵀGu/a <= 2c uᵀDu` at every point `u` of `{-2, ..., 2}^n` for
each admitted step. Run `cargo test --locked --test ledger_step` for these
cases and the refutation and refusal controls. In a source checkout, the
Remesh step certificate replay section of `proofs/README.md` describes the
hand-written Lean model of the checker, its soundness theorem and the
Charon/Aeneas capture of `verify` and the accessors of `Admitted`. The
capture binds each `NonZeroU64` read to the projection of a `u64` value that
carries a proof that it is nonzero, after checking the pinned getter and the
inner niche layout. It reads `rust-src` from the pinned nightly sysroot to
check the transparent outer `NonZero` declaration. Its `verify_spec` shows
that the extracted `verify` returns the model's verdict on the decoded step,
error for error, and `verify_accessors` shows that the accessors of an
accepted result return the checked step, its coefficient and its dimension.
Its `pairCertificate_of_verify` keeps the span, Gram, residual and read
relations as hypotheses. With the pinned tools,
`max-proof-extract check ledger-step` recaptures `verify` from a source
checkout.

## Direct Navier interface

Max and Navier are independent libraries. The application supplies ordered
face data to Max via `Inputs` or `PotentialInputs`, then reads
`FaceState::lorentz_force()` and `FaceState::ohmic_heat()` from the result.
The package verifier exercises this exchange with the pinned Navier `0.2.0`
archive using `cartesian::Grid2`.

For Navier's `cartesian::Grid2`, collect `grid.faces()` in its existing order
(each cell's positive x face, then positive y face). Map `tail()` and `head()`
to `Node::Cell`, and Navier `Axis::X/Y` to Max `Axis::X/Y`. For a physical depth
`t` metres, x faces use `d=dx`, `A=dy*t`; y faces use `d=dy`, `A=dx*t`.
Each cell volume is `grid.cell_area()*t`. Insulated exterior faces are already
absent; periodic seam faces are already included once. Retain this exact order
for conductivity, velocity, imposed induction and returned force/heat.

Navier's normal face velocity alone is insufficient for `u × B`; the caller
must reconstruct all three velocity components at each face. When transferring
force back to a fluid velocity layout, use the weighted transpose of that same
interpolation so the work equals the reported `u·F`. Transfer directional heat
with compatible dual-volume quadrature. The application owns interpolation,
scatter, and updates to the Navier state.

`RigidMotionTransfer::check` certifies six exact tests for sparse interpolation
rows in a shared Cartesian chart. It reproduces signed component velocities
from three translations and three rotations. Applying the transpose of those
same rows to integrated loads then preserves net force and torque, as well as
the work pairing. Supply the physical slot positions and orientations, and
use one declared common unwrapped chart for periodic seam slots. The checked
rows remain borrowed from their registration.

## Admission and failure

`Circuit::new` bounds cells, electrodes and faces before scratch allocation,
checks incidence, positive finite geometry and conductivity, finite positive
inverse cell volumes, conductance and dual volumes. `evaluate` checks every
field's length and all scalar/vector components. Scratch allocation uses
`try_reserve_exact`. Exact accumulators hold two words in the common case and
allocate fixed-width storage when needed. Each running cell current, electrode
supply and face power subtotal must round finite at each contribution. The
signed power balance checks finiteness after cancellation of its independently
finite channels. Nonfinite arithmetic returns `Error` without a partial result.
A returned `CurrentState` borrows its source circuit and exposes immutable results.

Shared face reordering alone cannot make finite completed totals sufficient
for admission. The three-face circuit in `tests/circuit_ordering.rs` has
positive face heat and representable completed totals. Every face order
overflows a central-cell continuity, electrical power, or mechanical power
subtotal at its second contribution.

The face expressions, density scaling and power products use ordinary
IEEE-754 `f64` in the source's evaluation order. These operations can underflow
or lose precision through cancellation. Limits bound storage counts and linear
work. Evaluation depends only on the supplied geometry and fields.

`solve_potential` returns a `SolveError` with no partial state. Refusals include
invalid input or tolerance, incompatible floating inflow, nonfinite arithmetic,
breakdown, `Nonconvergence` at the iteration limit and `Stagnation` on a detected
cycle of bit-identical potentials at measured restart boundaries before that
limit. The last two report completed iterations and the latest full residual
maximum in amperes. A nearby potential can still satisfy continuity and accounting.

## Run

Run these commands from the Max source directory.

```sh
cargo test --locked
cargo run --locked --example periodic_damping
cargo run --locked --release --example heat_certificate
cargo package --locked
```

The damping example reports `current=3 A; Lorentz work=-4.5 W; Ohmic heat=4.5 W;
balance=0 W`. Tests cover resistors/electrodes, volume-scaled conservation,
periodic Lorentz damping, open-circuit potential cancellation, all three axis
signs, gauge shifts, current reversal, nested cancellation, tolerance ties,
and input/arithmetic refusal.
Solver tests cover manufactured static solves, electrode and ideal-port power,
independent floating gauges, measured residual restarts, and budget refusal.

### Package verification

The Cargo archive contains the library, examples, tests, and verification
scripts. The source checkout also contains the Lean development under
`proofs/`, with proofs and extracted replays for specific discrete models and
kernels. See `proofs/README.md` in the checkout for its pinned tools and scope.

The verifier builds warning-denied docs, checks Cargo's archive inventory and
compares the archived source and license bytes, tests the extracted Max
package, and runs a fresh consumer with exact release archive inputs.
`verification/release-files.txt` records the complete source inventory for both
checkouts and unpacked crates. The verifier accepts an archive
directory containing `navier-0.2.0.crate`, `minerva-0.3.0.crate`,
`vav-0.1.0.crate` and the verified `consumer-Cargo.lock` seed. The expected hashes,
source commits and provenance are in `verification/release-pins.json`.

The heat verifier solves small anchored and floating circuits independently
with exact rational arithmetic. It checks replay heat, steady heat, the signed
error of the returned word, and the squared current error against the packaged
Rust output. Cases cover exact port compatibility, signed load cancellation,
rounding ties, and positive heat below the least positive binary64 word.

Run `python3 -E -S -B -m verification.volume_pairing.oracle` from the repository
root to replay the exact tetrahedral pairing control. It uses two independent
partitions of a cube, zero-normal conserved face currents, and edge fields
with zero tangential boundary trace. A shared polynomial shear bends both
meshes. The covariant field and contravariant current preserve signed work
under this map, while their physical volume norms change. In the affine
control, omitting an interior cube of side 1/32 loses more than 1/16 of
the product of the two physical norms on a conserved current and field
probe. The omitted cube occupies 1/32,768 of the unit volume. This oracle
uses a shared chart in which the intersection predicates are affine.

The pinned Navier `Grid2` consumer exercises the original supplied-potential
case and a heterogeneous static solve. The latter checks reconstruction,
transpose force transfer, heat scatter, and one explicit impulse followed by
Navier projection. A localized periodic check compares reconstructed face
velocity, transferred native force, and heat at each endpoint against
independently expected values. A periodic slice with out-of-plane velocity
checks signed face currents and damping. Centered averaging gives a rate of
1/4 on a mode with continuum rate 1/2 in unit material constants. On the partially
Nyquist fixture the centered transfer gives zero current and damping. Sampling
at the tail instead gives 1/3 for the same velocity samples. The specified
continuum continuation has rate 1/5.

```sh
CARGO_TARGET_DIR=/absolute/private/build TMPDIR=/absolute/private/tmp \
  CARGO_HOME=/absolute/private/cargo-home \
  bash verify.sh /absolute/path/to/pinned-archives
```

The consumer uses Navier `8ecc814`, clean Minerva archive `3ebdda3`, and genuine
registry Vav 0.1.0 at `123f442`. Only the separate consumer patches crates-io
Minerva to its verified extracted archive. Its registry versions/checksums must
match the verified seed lock. Every extracted source file is hashed before and
after the build; Cargo metadata must resolve local packages inside that private
closure and registry packages inside the private cache. Vav's cached source
bytes must match its exact published archive. No moving primary checkout is
used. Neither Potentia nor Affectus is in this consumer graph. Max's library
still has no dependencies.

The pinned Navier archive retains the historical `dirty:true` provenance of
that compatibility fixture. The verifier checks native consumer behavior
against the byte-pinned package inputs.

The verifier requires Rust 1.98, Python 3.12 or later, and the pinned
registry cache. Use an executable `CARGO_TARGET_DIR` for compiler products
and test binaries. The verifier extracts sources and records evidence under
`TMPDIR`.

Checkout verification also requires Git to compare the release inventory to
the index. After staging additions or removals of package files, refresh the
inventory from the checkout root.

```sh
git -c core.quotePath=false ls-files --cached -- \
  Cargo.lock Cargo.toml CHANGELOG.md LICENSE README.md verify.sh \
  src tests examples verification > verification/release-files.txt
```

## License

Max is distributed under the GNU Affero General Public License version 3 only
(`AGPL-3.0-only`). The package includes the full text in `LICENSE`.
