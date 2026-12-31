# Navier

Simulate incompressible flow in Rust or Python. Track the energy of a vortex,
measure heat transport between plates, or restart a run from a checkpoint.
Navier also provides checked numerical operators, hybrid simulations with
audited interventions, and exact arithmetic environments for verifiable rewards.

> **Standalone Use & Dependencies (`#![no_std]` core / `std` simulation, `#![forbid(unsafe_code)]`, `AGPL-3.0-only`):**
> Use `navier` standalone via `cargo add navier@0.5.0` (or `pip install navier`) for 2D/3D incompressible flow, conservative transport, and exact certificate kernels.
> Workspace crates: `navier-arith` (exact integer/polynomial sign kernels), `navier-core` (staggered grids and projections), `navier-rounding` (nearest-`f64` rational bounds), and `stokes` (Fourier Stokes solver); optional `minerva` (causal concurrency helpers) and `vav` (bounded fragment helpers) are feature-gated.

## Pick Your Entry Point

Rust requires 1.98 or later. Put Rust dependency lines under `[dependencies]` in `Cargo.toml`.
See the [Rust API](https://docs.rs/navier/latest/navier/) and
[Python examples](https://pypi.org/project/navier/) for the full interfaces.

| Goal | Dependency or install command |
| --- | --- |
| Run 2D or 3D `flow` in memory | `navier = { version = "0.5.0", default-features = false, features = ["flow"] }` |
| Add ParaView output and exact checkpoints | `navier = { version = "0.5.0", default-features = false, features = ["io"] }` |
| Use `film` and `unit_sign` with `no_std` | `navier = { version = "0.5.0", default-features = false }` |
| Compute low-induction currents and forces with `no_std` and `alloc` | `navier = { version = "0.5.0", default-features = false, features = ["maxwell"] }` |
| Run audited hybrid episodes, checked Stokes steps or electrolyte models | `navier = "0.5.0"` (default `simulation`) |
| Use `navier.flow` or RLVR with TRL or `verl` | `pip install navier` |
| Use the six RLVR environments in Rust | `navier-env = { version = "0.2.0", features = ["certificates"] }` |

## Measure a channel flow

How close is the mean speed to its steady value? Use the `flow` feature.
Hold the Reynolds number and geometry fixed and change only the grid.

```rust
use navier::flow::{Case, TimeStep};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let channel = Case::PlanePoiseuille { reynolds: 10.0, aspect: 2.0 };
    for ny in [4, 8, 16] {
        let mut flow = channel.build([2 * ny, ny])?;
        flow.advance_to(32.0, TimeStep::Cfl(0.8))?;
        println!("{ny} layers, mean speed {:.6}", flow.bulk_velocity()[0]);
    }
    Ok(())
}
```

The steady parabola `4y(1-y)` has mean `2/3`. At time 32 the three
grids give 0.750000, 0.687500 and 0.671875. Doubling the resolution
cuts the error by a factor of four. Try the
[same experiment in Python](https://github.com/LupumLabs/marcellus/blob/main/navier/py/README.md#measure-a-channel-flow).

## Choose an experiment

Each pair writes the same CSV columns. Run, for example,
`cargo run --release --example channel_shutdown > coast.csv` from the
repository or `python py/examples/channel_shutdown.py > coast.csv` with
[the Python package](https://github.com/LupumLabs/marcellus/blob/main/navier/py/README.md#incompressible-flow) installed.

| Question | What to compare | Rust | Python |
| --- | --- | --- | --- |
| What changes if the drive stops? | Branch a warm channel. Keep one branch driven and compare the other with viscous decay. | [channel_shutdown](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/channel_shutdown.rs) | [channel_shutdown](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/channel_shutdown.py) |
| Can one probe hide a grid error? | Compare centre speed with the largest error along a whole line. | [channel_refinement](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/channel_refinement.rs) | [channel_refinement](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/channel_refinement.py) |
| Do both cavity profiles converge? | Measure both velocity components at the same physical stations on each grid. | [cavity_centrelines](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/cavity_centrelines.rs) | [cavity_centrelines](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/cavity_centrelines.py) |
| Is the dye mixing? | Track a point and the spatial variance with and without diffusion. | [tracer_mixing](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/tracer_mixing.rs) | [tracer_mixing](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/tracer_mixing.py) |
| Can convection start while heat transport looks steady? | Compare the energy growth of a small perturbation with undisturbed conduction. | [convection_onset](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/convection_onset.rs) | [convection_onset](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/convection_onset.py) |

## Quick Starts

### Drive a cavity and restart it

Enable `io`. The lid moves at 1 m/s over a square metre of fluid carrying
a passive dye. Take a step, inspect the energy and dye balances, then write
five pressure snapshots and save the flow in a new directory.

```rust
use navier::flow::{Case, Flow, SampleTimes, Side, TimeStep};
use navier::flow::io::{Limits, Series};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let cavity = Case::LidDrivenCavity { reynolds: 100.0 };
    let mut flow = cavity.build([32; 2])?
        .with_scalar(0.002, |_, _| Side::Insulated, |[_, y]| y)?;
    let step = TimeStep::Cfl(0.7);
    let report = flow.step(step)?;
    println!("Energy residual = {}", report.energy.residual());
    if let Some(dye) = report.scalar {
        println!("Dye residual = {}", dye.residual());
    }

    let mut series = Series::in_new_directory("cavity", "flow")?;
    let times = SampleTimes::new(0.0, 1.0, 5)?;
    let mut run = times.run(&mut flow, step)?;
    while let Some(state) = run.next_sample()? {
        series.append(state, &[("pressure", &state.pressure()?)])?;
    }
    flow.save("cavity/state.bin")?;
    let limits = Limits::for_flow(&flow, 1e-10)?;
    let mut resumed = Flow::<2>::load("cavity/state.bin", limits)?;
    assert_eq!(resumed.step(step)?, flow.step(step)?);
    Ok(())
}
```

Open `cavity/flow.pvd` in ParaView. `Limits` bounds the cell count, the
number of faces held by drags and the divergence accepted on load. With
the same build, processor and step sequence, changing the worker count
with `Flow::set_threads` preserves the bits of the result. Keep the same
output times too. To land on a target the solver may shorten the last
step or extend it by up to one part per million within its stability limit.
`SampleTimes` computes each target from its index, starting one interval
after the origin. Reuse the same grid on restart to skip every time through
the checkpoint. For a single target use `flow.advance_to(end, step)?`.

### Branch a warm flow

To compare treatments from one state, call `let mut trial = flow.try_fork()?;`
after the shared startup. The branch keeps the exact fields, sampled
forcing, walls and clock. It starts on one thread and allocates its own
field buffers. Use the same `SampleTimes` for both runs.

For a closed cavity, change the lid speed with `set_wall_velocity`.
A uniform force can be balanced by pressure there. In a periodic
channel, use `set_force` to change the streamwise drive.

In the [shutdown experiment](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/channel_shutdown.rs), only the
trial loses its driving force at time 32. Compare the coasting bulk
velocity with the diffusion of the steady parabola between fixed walls.
Halving the cell width should cut the maximum discrepancy by about four.

### Compare grids at fixed physical parameters

Each `Case` starts at rest and builds an ordinary `Flow<2>`. Reuse the
case with a finer grid to keep the same geometry and physical inputs.
For example, `cavity.build([64; 2])?` repeats the setup at twice the
resolution along each axis. Apply the same dye if comparing scalar fields.

| Case | Reference quantities |
| --- | --- |
| `LidDrivenCavity { reynolds }` | Unit square and unit lid speed. Viscosity is `1 / reynolds`. |
| `PlanePoiseuille { reynolds, aspect }` | Periodic width `aspect`, unit full gap and unit steady continuum centreline speed. A uniform acceleration of `8 / reynolds` drives the flow. |
| `RayleighBenard { rayleigh, prandtl, aspect, perturbation }` | Unit height, temperature drop and buoyant acceleration. One cosine wave spans the periodic width `aspect`. Set the perturbation to zero for conduction. |

The [channel refinement experiment](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/channel_refinement.rs)
doubles the resolution at Re = 10. A point at the centre gives a speed
close to one on all three grids. On an even grid, interpolation between
the two middle layers cancels the steady grid offset. Sampling every
layer along a line reveals the error. It drops by a factor of four on
each refinement.

For the cavity at Re = 100, [two probes](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/cavity_centrelines.rs)
give `u(0.5, s)` up the cavity and `v(s, 0.5)` across it at time 15.
Compare the two grids at the same stations with
[the reference profiles](https://github.com/LupumLabs/marcellus/blob/main/navier/tests/flow/cavity.rs).

Use `flow.probe_line([0.5, 0.0], [0.5, 1.0], 101)?` for a finer
sampling of the vertical line. `line.sample_flow(&flow)?` yields
positions paired with velocity, time and optional scalar. `line.cells(&pressure)?` reads a
cell field. Both reuse the stencils without allocating. The count
includes both endpoints and ranges from 2 to 65,536.

### Check for growing rolls

In the [onset experiment](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/convection_onset.rs) at Ra = 2500,
the Nusselt number stays close to one through time 50. With a small
perturbation, kinetic energy grows more than tenfold from time 40 to
50 on both grids.
Compare the unperturbed control. At Ra = 1600 even the sign of growth
changes with resolution. These short runs cannot locate the critical
Rayleigh number.

`settled` requires both signals to stay within tolerance over the last
five observations, spaced two free-fall times apart. `mean_nu` is the
time mean over those eight time units, including when the run reaches
time 200 without settling. The energy ratio is blank for the control.

For a vector plot on the pressure grid, use `flow.cell_velocity(0)?` and
`flow.cell_velocity(1)?`. Each component averages its two faces at the
cell centre. Reuse the result with `flow.cell_velocity_into(0, &mut u)?`
or pass it to a `FieldAverager`. A fine alternating pattern can disappear
in the plot. Measure energy with `flow.kinetic_energy()` on the original
faces.

The [thermal layer example](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/thermal_layers.rs) compares heat
transport at the walls and in the volume. For other initial fields,
moving walls or a third dimension, use `Flow::new` or `Flow::at_rest`.

### Heat a channel and sample it

The `flow` feature suffices here. A no-slip floor injects heat, a free-slip
ceiling holds a fixed temperature, and a volumetric sink cools the fluid.
The horizontal force varies with height. Sample at fixed times so smaller
solver steps do not give a time interval extra weight.

```rust
use navier::flow::{
    Boundary, Domain, Ends, Flow, Side, TimeStep, Viscosity, Wall, diagnostics::Trace,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let walls = Ends::Mixed {
        lower: Boundary::NoSlip([0.0; 2]),
        upper: Boundary::FreeSlip,
    };
    let channel = Domain::new([2.0, 1.0], [Ends::Periodic, walls])?;
    let plates = |_, wall| match wall {
        Wall::Lower => Side::Flux(0.02),
        Wall::Upper => Side::Held(0.0),
    };
    let mut flow = Flow::at_rest(channel, [32, 16], Viscosity::new(0.02)?)?
        .with_scalar(0.02, plates, |_| 0.0)?
        .with_scalar_source(|_| -0.01)?
        .with_body_force(|axis, [_, y]| if axis == 0 { y } else { 0.0 })?;

    let probe = flow.probe([1.0, 0.5])?;
    let mut profiles = flow.profile_averager(1)?;
    let mut energy = Trace::new(4)?;
    let mut run = flow.sample_every(0.125, 4, TimeStep::Cfl(0.75))?;
    while let Some(state) = run.next_sample()? {
        energy.record(state.time(), state.kinetic_energy())?;
        profiles.record_flow(state)?;
    }
    println!("Steady kinetic energy? {:?}", energy.is_steady(3, 0.0, 1e-4)?);
    println!("Mean from t = 0.125 to 0.5 = {:?}", energy.time_mean(4)?);
    println!("Bulk velocity = {:?}", flow.bulk_velocity());
    println!("Temperature over the grid = {:?}", flow.scalar_statistics());
    println!("Centre temperature = {:?}", probe.sample_flow(&flow)?.scalar);
    println!("Layer means = {:?}", profiles.mean_scalar());
    Ok(())
}
```

**Did the dye mix or just pass the probe?** A
[cosine wave](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/tracer_mixing.rs) travels once around a periodic
box. After a quarter turn the probe sees nearly the mean in both runs.
Compare how much spatial variance remains after a full turn. For
diffusivity `κ` the continuum ratio at time `t` is `exp(-8π²κt)`.
Refine the grid to see the numerical damping in the zero-diffusivity
control.

For the scalar distribution at a single time, `scalar_statistics()`
returns the whole-grid mean, population variance, minimum and maximum.
For a channel with a uniform cross-section, multiply the streamwise
component of `bulk_velocity()` by the area for the mean flow rate. Both
queries work without allocating.

`Trace` keeps a bounded list of (time, value) pairs. `is_steady` returns
`None` until the window fills, then compares the range with the absolute
tolerance plus the relative tolerance times the largest magnitude in the
window. It checks the sampled signal alone. For a periodic signal,
`oscillation()` estimates frequency over whole periods.

For adaptive steps, use `time_mean(last)` to give each interval its
physical duration. `time_integral(last)` gives the signed area under
the same piecewise-linear curve. For a speed rising from 0 to 8 with
readings at times 0, 1 and 4 and values 0, 2 and 8, the mean is 4 and
the distance is 16. Both queries need at least two readings and return
`None` until the window fills. Record the initial state to include
the interval before the first output time.

Positive wall flux points into the fluid. Checkpoint v1 stores mixed
walls, prescribed fluxes and the sampled body force and scalar source,
including fields of zeros. The `io` feature adds `save` and `load` to this
example. A restart keeps the current samples until you change them.

### Evolve a periodic ring

With default features, `PeriodicTransport` takes a cell count, domain
length (m), diffusivity (m²/s) and velocity (m/s). It evaluates the
exponential of the discrete finite-volume generator by FFT. The generator
conserves the total exactly. The computed total has rounding error.

```rust
use navier::periodic::PeriodicTransport;

fn main() -> Result<(), navier::NumericalError> {
    let transport = PeriodicTransport::new(8, 1.0, 0.01, 0.2)?;
    let amounts = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0];
    let next = transport.evolve(&amounts, 0.1)?;
    assert!((next.iter().sum::<f64>() - 1.0).abs() < 1e-12);
    Ok(())
}
```

### Two Tiers of Assurance

**Flow diagnostics.** `navier::flow` advances the incompressible
Navier-Stokes equations in `f64`. Its step reports measure energy and
scalar balances on the grid. They give no certificate for a continuum
PDE solution.

**Checked operators.** `navier::cartesian` checks discrete projection and
Stokes operations on supported grids. The `surface` and `tube` features
expose bounded geometry and error checks through `free_surface`.
`unit_sign` checks polynomial sign certificates on `[0, 1]`. Each result
depends on its operator's stated premises.

### Formal Verification

The [verification guide](https://github.com/LupumLabs/marcellus/blob/main/navier/proofs/Verification.md#flow-in-050) maps each
result to its kernel, assumptions and tests. For example, the Lean proofs
bound the mass error in a rounded scalar step and enclose its dissipation
using the measured divergence. They also explain why merging exact sums
in a different order can give the same final bit pattern.

Other proofs cover grid addresses, drag work, the step limit, probe
weights, running moments and checkpoint framing. The pressure proof
derives the inverse transform and mean removal in real arithmetic.
The FFT implementation and its rounding errors remain outside that
proof. The checkpoint proof starts from parsed words. Rust and Python
tests exercise the worker pool, file reader and bitwise restart together.

Four historical Aeneas external declarations in `proofs/Navier/FreeSurfaceGeometrySource/` (`core.sync.atomic.private.Align1`, `core.sync.atomic.Atomic`, `alloc.sync.Arc` in `TypesExternal.lean`, and `free_surface.response.Cancellation.is_cancelled` in `FunsExternal.lean`) remain axiomatized as host cancellation/atomic primitives outside the arithmetic kernel proofs.

If your binary relies on the checked integer behavior of the Lean-captured
kernels, set `overflow-checks = true` under `[profile.release]` in your
own workspace and keep `panic = "unwind"`. Cargo does not inherit these
settings from dependencies.

## Feature Flags

Disable default features to pull only the operators you need. The crate is `#![no_std]` when `flow` and `surface` are both disabled (`maxwell` uses `alloc`).

| Feature | Public entry points |
| --- | --- |
| `simulation` (default) | Periodic ring transport, Cartesian projection and Stokes stepping, dilute electrolytes, and owned hybrid episodes. Includes `io`, `maxwell` and `tube`. |
| `flow` | 2D and 3D incompressible flow with mixed no-slip and free-slip walls, immersed bodies, buoyancy, spatial body forces, volumetric scalar sources, probes and averages. |
| `io` | ParaView files and exact checkpoints for `navier::flow`. Includes `flow`. |
| `maxwell` | Low-induction face currents, Lorentz force, and Ohmic heating from supplied electric potentials, velocity, and magnetic induction. |
| `surface` | Bounded free-surface arithmetic, ray geometry, and the owned finite-slab producer. |
| `surface-response` | Alias for `surface`. |
| `periodic-reference` | Integer reference bounds for periodic transport endpoints. Includes `surface`. |
| `tube` | The `surface` API plus rational checks for a specified linear free-surface error tube. |
| Always enabled | `film` for bounded drop dynamics and `unit_sign` for exact polynomial sign checks. |

## Bundled Examples

Run these commands from the repository or an unpacked crate.

### Incompressible Flow and ParaView

Give each series a fresh directory or use one that has no series of that
name. Open the resulting `.pvd` file in ParaView.

```sh
cargo run --release --example cavity -- /tmp
cargo run --release --example cylinder -- /tmp
cargo run --release --example convection -- /tmp
```

- [Cavity](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/cavity.rs) drives a square cavity at Reynolds number 1,000.
- [Cylinder](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/cylinder.rs) measures drag, lift and Strouhal number
  in the wake at Reynolds number 100.
- [Convection](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/convection.rs) shows the rolls at Rayleigh number
  100,000 and reports heat transport as a Nusselt number.

### Flow Measurements and Bitwise Restart

These examples write CSV to standard output and summaries to standard
error. Each has regression tests in the example source.

```sh
cargo run --release --no-default-features --features io --example thermal_layers > layers.csv
cargo run --release --no-default-features --features io --example free_slip_layer > probe.csv
cargo run --release --no-default-features --features io --example pulse_restart > decay.csv
```

With `io`, all three check a four-thread restart against an uninterrupted
run. The first two also run with just `flow`, skipping the restart check.

- [Thermal layers](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/thermal_layers.rs) compares wall and volume
  estimates of the Nusselt number. The two can differ as the layer warms up.
- [Free-slip layer](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/free_slip_layer.rs) follows a shear instability
  with a `PointProbe` and a `FieldAverager`. Opposite wall fluxes conserve
  the total dye while viscosity removes kinetic energy.
- [Pulse and restart](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/pulse_restart.rs) checks each step during
  the second half of a forcing pulse and throughout its decay. The final
  columns give the continuous-time solution on the discrete grid.

### Checked Operators, Hybrid and Maxwell

```sh
cargo run --example owned_episode
cargo run --example periodic_stokes3
cargo run --no-default-features --features maxwell --example periodic_damping
```

- [Owned episode](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/owned_episode.rs) commits an audited Petri
  action and continues from its returned owner. It exercises refusal and
  cancellation as well.
- [Periodic Stokes](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/periodic_stokes3.rs) writes momentum,
  divergence and work to a new `periodic-stokes3.csv`. For another run
  pass all six arguments, for example `-- 8 8 8 8 0.025 second.csv`.
- [Periodic damping](https://github.com/LupumLabs/marcellus/blob/main/navier/examples/periodic_damping.rs) computes currents,
  Lorentz force and Ohmic heating with `maxwell`.

## RLVR Environments & Language Packages

The workspace crate [`navier-env`](https://crates.io/crates/navier-env) (`crates/navier-env`) wraps Navier's exact checkers as six work-metered, forkable RLVR environments (`unit_sign`, `action`, `film`, `residue_sign`, `observation`, and moving-sphere PDE `barrier`) with canonical task binding (an `action` bracket binds its model, not the task's `target_gap`), split seeds that are disjoint within each domain's injective index range, pure reward graders, and parallel batch verifiers. `film` is the default; the other five need the crate's `certificates` feature.

| Package | Version | Contents |
| --- | --- | --- |
| Rust: `navier`, `navier-env` | `0.5.x`, `0.2.x` | Core fluid/certificate library and the six RLVR environments, five of them behind the `certificates` feature. |
| Python: [`navier`](https://pypi.org/project/navier/) | `0.5.x` | Core simulation/certificate kernels, the fast solver as `navier.flow`, and the `navier.rlvr` toolkit (TRL/`verl` adapters, atomic split exporter, zero-trust trajectory auditor, CLI). |
| Node.js: [`navier`](https://www.npmjs.com/package/navier) | `0.3.0` | Core simulation and certificate kernels only. |

## Upgrading

[0.5.0](https://github.com/LupumLabs/marcellus/blob/main/navier/CHANGELOG.md#050) adds `flow`, with mixed walls, body forces,
buoyant scalars, probes and exact restart, including active sampled fields.
The verifier types moved from `navier-core` to `hce`. In `navier-env`,
enable `certificates` for every environment except `film`.

The `flow` API first ships in 0.5.0. If upgrading from a development
snapshot, start with `let mut ledger = ScalarLedger::ZERO;` and assign
the fields you need, including `ledger.source` for scalar injection.
Use `..` in report patterns and a fallback arm in error matches. Handle
`FlowError::ScalarSource` explicitly to distinguish source failures.
`FieldAverager::record` and `ProfileAverager::record_flow` now return
`ProfileError`. A mismatched layout or an exhausted sample counter leaves
the accumulated statistics unchanged.

### From `vav` 0.1

With `simulation` enabled, `hybrid::selection::Selector::new` takes `vav` 0.2 `record` values, and `hybrid::selection::Continuation::SelectionRefused` carries a `vav` 0.2 `record::Error`. Callers migrating from `vav` 0.1 should note that `boolean::Program::parse` now rejects inner attributes, non-literal attribute values (write `#[doc = "ab"]`, not `#[doc = concat!("a", "b")]`), and empty generic lists (`fn f<>`), and refuses expressions nested deeper than 32 levels, counting parentheses and blocks. See the `vav` 0.2.0 changelog for full details.

## License

Licensed under the [GNU Affero General Public License v3.0 only](https://github.com/LupumLabs/marcellus/blob/main/navier/LICENSE) (`AGPL-3.0-only`). Commercial dual-licensing inquiries: [hello@lupum.io](mailto:hello@lupum.io).
