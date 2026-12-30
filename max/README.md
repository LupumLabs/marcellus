# Max

Max is a Rust library for conservative electric currents in conducting media
with imposed magnetic induction. Use a `Circuit` to evaluate supplied
potentials or solve for steady potentials on an orthogonal finite-volume
network. Both paths reuse each signed face current for charge continuity,
Lorentz force, and Ohmic heating.

For time-dependent fields, `field::Maxwell` advances a staggered grid and
reports the energy balance, conductor losses and power through openings.
Max also provides checked mesh transfers, heat certificates and exact
checks for discrete changes to a circuit. Each certificate applies to the
inputs and assumptions of its model.

Max requires Rust 1.98, has no runtime dependencies and is licensed under
**AGPL-3.0-only**.

## Getting started

Add the published release of Max to the dependencies of your Rust project.

```toml
[dependencies]
max = "0.2"
```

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

## Migrating from 0.1.0

For 0.2.0, keep the circuit types at the crate root. The methods on
`Circuit` keep their names. Update these imports in code using 0.1.0.

| Type of input or result | Import from | Examples |
| --- | --- | --- |
| Heat and branch probes | `max::heat` | `HeatCheckedSolution`, `WattInterval`, `BranchHeatProbes` |
| Box, tetrahedral and rigid motion transfers | `max::mesh` | `BoxTransfer`, `TetraMesh` |
| Resistance updates and capacitor contacts | `max::cert::circuit` | `ResistanceReplayLoad`, `Contact` |

Enable `cert` for `Circuit::prepare_resistance_patch` and the
`cert::circuit` types.
Replace `cert-circuit` with `cert` and remove the `cert-curl`, `cert-whitney`,
`cert-euler` and `cert-fracture` flags. The research checkers for curl,
Whitney meshes, Euler traces, fracture, two-bath covariance and related
witnesses are private. Code using those checkers can stay on 0.1.0.

### Cargo features in the source checkout

| Feature | Enables | Implies |
| --- | --- | --- |
| `std` (default) | Circuits, experiments, heat and mesh transfers | |
| `field` (default) | The time-dependent Maxwell solver | `std` |
| `field-io` | `field::io`, `Maxwell::save`, `Maxwell::load` and ParaView output | `field` |
| `cert` | Resistance and capacitor contact checks | `std` |

With default features disabled and no features selected, only
`max::governor` is available. It uses `core` alone and needs no allocator.
Import `Action`, `Impulse`, `Governor`, `CoupledGovernor` and `BoundedGovernor`
from that module. The crate-root aliases are gone. To keep the circuit
library without the time-dependent solver, disable defaults and enable
`std`. Existing checkpoint files retain the same format.

### Cartesian field components

Pass `max::Axis` to `Maxwell::electric` and `Maxwell::induction`. Initial
fields and antenna densities receive the same axis type. Use `Axis::ALL`
for iteration and `axis.index()` to select an array entry in x, y, z
order. In a plane, TM callbacks sample `Axis::Z`. TE callbacks sample
`Axis::X` and `Axis::Y`. Readings outside the grid return `None`.

The axis fields of `FieldError`, `StepError`, `LoadError` and `SeriesError`
use `Axis` too. Their display messages keep the numeric component order.
Checkpoint version 1 and ParaView component ordering are unchanged.

## API guide

| Task | Entry points |
| --- | --- |
| Sample states at physical times | [`experiment::Schedule`](#sample-a-trajectory) |
| Compare grid and continuum resonances | [Conducting cavity](#measure-cavity-dispersion) |
| Load a field winding with a resistor or series RL circuit | [Passive winding](#connect-a-resistor-to-a-field-winding) |
| Measure current amplitude and phase | [Series RLC](#measure-series-resonance) |
| Track induction between resistive windings | [Coupled eddy currents](#couple-two-closed-loops) |
| Trace current and energy in a periodic loop | [RL experiment](#measure-a-periodic-rl-loop) |
| Compare a driven conductor with a half space | [Skin depth experiment](#measure-skin-depth) |
| Measure signed reflection and transmission | [Fresnel experiment](#scatter-a-pulse) |
| Evaluate currents or solve for potentials | [`Circuit::evaluate`](#continuity-and-boundaries), [`Circuit::solve_potential`](#solve-for-steady-potential) |
| Bound total or marked-face heat | [`heat::HeatCheckedSolution`, `heat::BranchHeatProbes`](#certify-total-steady-heat) |
| Check an exact circuit edit or contact event | [`PreparedResistancePatch`](#verify-sparse-resistance-edits), [`CapacitorContactEvent`](#check-heat-at-an-ideal-capacitor-contact-event) |
| Transfer between registered meshes | [`mesh::BoxTransfer`](#transfer-between-registered-box-meshes), [`mesh::TetraTransfer`](#transfer-between-affine-tetrahedra) |
| Exchange currents, force, and heat with Navier | [Direct Navier interface](#direct-navier-interface) |

The source checkout also contains `proofs/REPLAYS.md`. It describes the
two-bath, curl, Whitney, exterior cancellation and remeshing fixtures
and the assumptions behind their certified bounds.

## Sample a trajectory

`experiment::Schedule::new(dt, period, steps)` selects states at the grid
times nearest to multiples of the requested period in seconds. Both
durations must be finite and positive, with `period >= dt`. The grid runs
from step zero through `steps` (at most 2^53). It includes the half step
after the last state. Ties go to the earlier state.

Pass the absolute step number to `schedule.at(step)`, including after a
checkpoint. Read the observation number with `index()`, the absolute step
with `step()` and the requested and actual times with `target()` and `time()`.
Selection uses the exact binary64 input ratios.
Use the integer indices to join traces and the actual times to fit a wave.
The displayed times are rounded. The caller still advances every step.

## Measure cavity dispersion

The [cavity example](https://github.com/LupumLabs/marcellus/blob/main/max/examples/cavity_dispersion/cavity.rs) uses
`field::Maxwell::tm` to model a lossless rectangular dielectric with
perfectly conducting walls. It starts at a signed electric crest. Each
positive mode number counts half waves and must be below the cell count
on that axis. The example advances without forcing and compares the
measured z field to the grid and continuum predictions at one edge.

Run `cargo run --release --features field --example cavity_dispersion`
for a three-grid CSV. The TM(2,1) mode starts at 3 V/m in a 0.60 by 0.45 m
vacuum cavity. A probe at (0.15, 0.225) m measures the frequency from the
second differences of **every** step. The fit assumes a single undamped
mode. The continuum prediction uses the speed in the medium. The grid
prediction includes both space and time discretization.

Append `-- --trace` for observations of the finest grid every 0.1 ns.
The field comparisons use the actual observation time. The energy in J
is for a cavity one metre deep. All comparisons use binary64 arithmetic.

## Connect a resistor to a field winding

`Maxwell::resistive_port` connects one closed winding to a positive resistance
in ohms. On a planar TE grid periodic in both x and y, use
`field.resistive_port(5.0, |a, i| i16::from(a == Axis::X && i[1] == 0))?`
for a 5 Ω load along the first row. The callback gives
signed turns at the lower vertex of each edge. Each transverse opening
halves the effective turns. They must balance at every vertex.

`port.step(&mut field)?` solves for one midpoint current using that same
winding for voltage pickup and current injection. The grid stores the
magnetic energy. The report counts resistor heat once, alongside conductor
heat, with zero external work. Read the last accepted current in A and the
resistor's share in J with `port.current()` and `port.heat()`. A refused step
changes neither the field nor those readings. Field checkpoints keep their
format. Reconnect the winding after loading, as the readings are observations
and the resistor has no stored energy.

For additional magnetic storage outside the grid, connect a resistor and an
inductor in series. For example, `field.rl_port(5.0, 0.25, -1.0, turns)?`
starts a 5 Ω, 0.25 H load at a signed current of −1 A. Both components must
be positive. The same winding can now either draw energy from the field or
return it. Even a winding with no turns can dissipate stored energy.

Read the endpoint current with `port.current()` and the energy `L I² / 2`
with `port.energy()`. The step report includes this storage at both ends
of the step. The current injected into the grid is `port.midpoint()`.
It can differ by rounding from the mean of the two stored currents. The
solver checks the voltage law at both values. Resistor heat is `R dt`
times the square of the injected current.
Both `midpoint()` and `heat()` start at zero. A step that cannot resolve
the voltage law or energy exchange returns `StepError::PortRange` without
advancing either state. To restart, save the endpoint current alongside
the field checkpoint and pass it to `rl_port` with the same components
and winding after loading.

## Measure series resonance

`experiment::SeriesRlc::new(resistance, inductance, capacitance)` checks the
components of a series circuit driven by a voltage source. Supply an initial
current and capacitor voltage to `start`. Pass a signed midpoint
voltage to `step` and read `midpoint()`, `end()` and `energy()` from the
returned step. The energy balance includes source work and Joule heat.
Positive current charges the capacitor. Negative work returns energy to
the source. A refused step leaves the run unchanged. Use zero resistance
for a lossless LC tank. The step refuses a nonzero inductive history term,
midpoint current or half-step voltage rise that underflows to zero or
rounds into the subnormal range. A zero midpoint current must also satisfy
`dt (source − voltage) + 2 L current = 0` exactly for the supplied inputs.
A nonzero computed imbalance within four binary64 epsilons of the
inductive history magnitude is refused. This prevents rounding at a
current reversal from producing spurious work. All nonzero products
and quotients in the energy meters must be normal.
Equal missing work and heat could otherwise hide behind a zero residual.
The energy residual includes binary64 rounding.

Run `cargo run --release --example rlc_resonance` for a frequency sweep.
The drive is a cosine with 1 V peak, the resistance is 10 ohms, the
inductance is 10 mH and the capacitance is 1 µF. Each trial starts at
rest. The last eight of 160 cycles give the cosine and sine coefficients
of the midpoint current. Positive phase means the current lags the drive.
The CSV compares this complex response with the analog prediction and
the implicit midpoint prediction, which replaces angular frequency
`w` by `2 tan(w dt / 2) / dt`. Relative error uses the analog response.

Append `-- --trace` for the first 16 cycles at the analog resonance with
64 steps per cycle. Times and stored energies refer to interval ends.
Work and heat are per interval.

## Couple two closed loops

`experiment::CoupledLoops::new(resistance, inductance, mutual)` checks two
resistive windings and factors their reciprocal inductance matrix.
Pick a positive direction for each winding.
Supply two positive resistances, two positive self inductances and one
signed mutual inductance `M`. The product of the self inductances must
strictly exceed `M²`, including after rounding. In both factorizations
at least `sqrt(f64::EPSILON)` of the second diagonal must remain after
eliminating the first winding. This limits cancellation in the second
pivot to 26 bits. Reversing a winding reverses its current, its voltages
and the sign of `M`.

Start with two currents in A and a fixed time step in seconds. Its
half must be exactly representable as a normal binary64 value. For each
interval supply a `LoopDrive` with source and motional voltages in V
at the midpoint. A shorted secondary needs neither. The update solves
`(L + dt R / 2) rate = source + motion - R I_old` for the two current
rates. The induced voltage is `-L rate`. Read `midpoint()`, `end()` and
`induced()` in winding order. The step also reports `source_work()`,
`mechanical_work()`, per-winding `heat()` and the full `energy()` balance.
A refused step changes neither winding. The solver rejects underflow
of nonzero scaled terms in the triangular solve and half-step changes.
A long step could otherwise turn an unresolved rate into stored energy.
As in the series case, the energy meters check each nonzero product
and quotient before the step is committed.

The midpoint current in each winding has two equivalent forms. When
`R dt / 2 ≥ L` for that winding, divide the sum of applied and induced
voltages by its resistance. Otherwise advance by half the current change.
On very long steps, subtracting two nearly equal currents could turn a
rounding error into a large heat measurement.

Mechanical output is minus the work of the motional voltages. Net input
subtracts this output from source work. The magnetic energy includes
`M I₁ I₂` once. The energy residual includes rounding. Coupling close
to the singular limit can magnify numerical errors.

The solve tracks an absolute error bound through each interval, starting
at the stored currents. It checks each midpoint current, induced voltage,
work and heat reading separately, including net input and total heat.
The bound must be at most
`sqrt(f64::EPSILON)` times the reading's magnitude. End currents use the
larger endpoint magnitude so that the current can pass through zero.
The same relative limit applies to the balance residual, scaled by the
largest magnitude among the two stored energies, heat and net work.
The solver may refuse an interval whose exact readings would be valid
when it cannot resolve a cancellation. Errors from earlier intervals
are outside this check.

Run `cargo run --release --example coupled_eddy` to drive a 1.5 ohm,
0.25 H winding next to an identical shorted loop. The mutual inductance
is 0.125 H. The primary has a 5 V source and a motional voltage of
−1 V. Both currents start at zero. Their sum and difference relax with
time constants of 1/4 s and 1/12 s. The CSV compares the two measured
currents with this analytic solution over half a second. The error is
the maximum Euclidean distance in A at interval ends. The signed peak
is the sampled secondary current of greatest magnitude.

Append `-- --trace` to record the finest run. Each row reports end time,
end currents, midpoint currents, Faraday voltages, final stored energy
and the work, heat and balance residual for that interval.

## Regulate one sample at a time

`Governor::step` consumes an `Impulse` and returns an `Action`. Both
carry one signed 16-bit count. The caller chooses the scale, samples
the error and applies the action. No clock or allocation is needed.

```rust
use max::governor::{Action, CoupledGovernor, Governor, Impulse};

let mut governor = CoupledGovernor::default();
assert_eq!(governor.step(Impulse(16)), Action(6));
assert_eq!(governor.step(Impulse(0)), Action(3));
```

`CoupledGovernor` starts at rest. For error `e`, the slow mode becomes
`(3 * slow + e) / 4` and the fast mode becomes `(fast + e) / 2`.
The action is their new mean. All three divisions round toward zero.
A persistent error of one count leaves a resting governor at rest.
A zero action can conceal a nonzero mode.

Neither mode nor the action exceeds the largest input magnitude so far.
After 37 consecutive zero inputs both modes are zero. These guarantees
apply to this implementation. Stability of a feedback loop also depends
on how the caller uses the output.

`BoundedGovernor::new(limit, deadband, rise, fall)` starts with zero bias.
The limit and both rates must be positive. The inclusive deadband radius
must be in `0..i16::MAX`. Outside the band the bias integrates the excess
error, capped per sample by the corresponding rate and in total by the
symmetric limit. If that bias would act against the demand, the request
is zero. In the band the request is zero and the bias halves toward zero.
Read `bias()` to see the retained history even during a quiet interval.

The [governor examples](https://github.com/LupumLabs/marcellus/blob/main/max/src/governor.rs) use queue depth to set a bounded
admission budget. Run `cargo test --locked --no-default-features` to test
the freestanding library. The [extraction root](https://github.com/LupumLabs/marcellus/blob/main/max/src/governor_no_std.rs)
uses the same source as the public module.

## Measure a periodic RL loop

Run `cargo run --example eddy_loop` to write a CSV trajectory to standard
output. Two conducting links form a closed loop. The return link crosses
the periodic seam. Both have unit area and length, with conductances of
2 S and 1 S. The 0.25 H winding starts at 1.5 A. A 5 V source acts on the
first link and motion contributes -1 V on the return.

Each run lasts one second. Group rows by `source_V` and `dt_s` to compare
four time steps and both drive orientations. The link currents and the
potential at B are midpoint values with A set to zero as the gauge. Compare
`end_A` with `exact_end_A`, the continuous solution for constant drive.
The example uses `Circuit::solve_potential` with equivalent ports and
restores the physical link currents before measuring heat and work.

The first quarter-second step gives 2 A on both links and ends at 2.5 A.
Of the 2.5 J supplied, 0.5 J goes into magnetic storage and 0.5 J into
mechanical work. Each cell receives 0.75 J of heat. All energy columns
refer to the reported interval. Reversing the initial current and both
voltages preserves each energy.

## Scatter a pulse

Run `cargo run --release --features field --example fresnel` for a CSV
comparison on four grids. A unit electric pulse travels to the right at
1 m/s. At x = 1 m the permittivity rises from 1 to 4 F/m while permeability
stays at 1 H/m. The wave impedance falls from 1 to 0.5 ohm. Continuity
of the tangential electric and magnetic fields gives the signed Fresnel
amplitudes of −1/3 in reflection and 2/3 in transmission.

The pulse centre reaches the interface at 0.5 s. The probes sample the
outgoing centres at 1 s, at x = 0.5 and 1.25 m respectively. The final
column is the change in field energy plus the energy through both openings.

## Measure skin depth

Run `cargo run --release --features field --example skin_depth` for a CSV
comparison of three grids. A 1 Hz current sheet at x = 0.25 m drives a
transverse magnetic wave into a conductor starting at x = 0.5 m. The box
has open ends along x and is periodic along y. Both media have permittivity
0.8 F/m and permeability 5 H/m. Conductivity jumps from zero to 40 S/m.

The example samples the electric field at x = 0.525 m and 0.625 m. It uses
the amplitude ratio and phase lag over the tenth cycle to estimate the
complex propagation constant. The reference is the decaying solution in
a conducting half space. Skin depth is the inverse attenuation rate.
`relative_error` compares the complex constants, including the phase.
The far boundary of the finite strip and the initial transient can also
affect this comparison.

Append `-- --trace` for the 320-cell run at every step. Time, fields and
stored energy are end-of-step values. The sheet current is evaluated at
the midpoint. Heat, outflow and signed input work are per step in the
trace and cumulative in the comparison. All energies are in joules for
a slab one metre deep. The residual equals the change in stored energy
plus heat and outflow, less work.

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
Conductivity is a supplied positive scalar face value. Between two cells
`Block` takes it from their halves in series, and at an electrode from the
one half cell there. Other averages, anisotropic materials, Hall terms, or
composition-to-conductivity laws are outside this package.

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

Matrix-free conjugate gradients (CG) solve the free rows, preconditioned with the
diagonal at first and after 32 iterations with an incomplete Cholesky factor.
Electrodes anchor their components and can balance net inflow. Each floating
component, including an isolated cell, pins its lowest-index cell at zero volts.
Exact continuity there requires zero net prescribed inflow. The solver lets
opposing inflows cancel exactly before checking the completed net for finite
rounding and against the finite nonnegative absolute `tolerance_amperes`.

Before accepting any iterate, the solver compares every cell's full
continuity residual, including at pins, with the ampere tolerance. A trial checks
finite rounding after summing binary64 face inflows and the ideal-port inflow
exactly, while full accounting still checks each running face-current subtotal.
While the largest recursive residual exceeds the tolerance, budget remains, and
no accounting refusal is on record, the solver first sums only the cell with that
residual, and refuses the iterate if the exact sum exceeds the tolerance too. It
measures every other iterate in full.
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
cargo test --locked --all-features
cargo test --locked --no-default-features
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
