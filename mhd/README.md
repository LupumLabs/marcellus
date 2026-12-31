# MHD

`mhd` is a Rust library for magnetohydrodynamics on three-dimensional periodic grids. Its main parts are:

- **Quasi-static Stokes-MHD** ([`PeriodicMhd3`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/periodic.rs)) advances incompressible Stokes flow in a uniform imposed magnetic field. It reports the Ohmic energy allocated to each cell by splitting every face's loss equally between its two endpoint slots.
- **The eddy-current solver** ([`eddy`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/eddy.rs)) advances a small closed Max circuit with exact reciprocal inductive coupling.
- **Implicit Hall induction** ([`hall_ct`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/hall_ct.rs)) advances magnetic flux on cell faces with implicit midpoint steps, including Hall and resistive terms.
- **Certificates** ([`hall_ct::certify`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/hall_ct/certify.rs) and [`certs`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/certs.rs)) check sufficient conditions for error bounds, uniqueness and coercivity under stated assumptions. The `certs` checkers use exact arithmetic. Further exact integer and rational checkers are in [`signed_current_replay`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/signed_current_replay.rs), [`replay`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/replay.rs), [`outward_log`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/outward_log.rs) and [`simplicial_helicity`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/simplicial_helicity/mod.rs). Lean proofs cover much of the mathematics behind them and selected kernels extracted from the Rust source. Some steps from those theorems to the reported bounds are trusted. The floating-point solvers are not proved.
- **Verifiable reinforcement learning** ([`rlvr`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/rlvr.rs)) wraps periodic Stokes-MHD and Hall-CT in five families of seeded tasks with replayable transcripts. The `mhd_rlvr` binary serves them over JSONL and audits recorded rollouts.

The Stokes-MHD part uses Navier for the staggered fluid grid and pressure solve, and Max for the conducting circuit and steady potential solve. The Hall runtime uses neither. [Quasi-static MHD equations](https://onlinelibrary.wiley.com/doi/full/10.1002/fld.5321)

> **Standalone Use & Dependencies (`std`, `#![forbid(unsafe_code)]`, `AGPL-3.0-only`):**
> Use `mhd` standalone via `cargo add mhd@0.3.0` for periodic quasi-static MHD, implicit Hall induction, and numerical certificates (add `--features rlvr` for RLVR tasks).
> Sibling dependencies: `max` (electromagnetics and conducting circuits) and `navier` (incompressible fluid grids and pressure solves), plus standard `num-*` and `thiserror`.

## Install

`mhd` 0.3.0 requires Rust 1.98 or later. The examples below target the 0.3 API.
See [Migrating from 0.2.0](https://github.com/LupumLabs/marcellus/blob/main/mhd/CHANGELOG.md#migrating-from-020).
Choose features in the application that uses MHD.

| Build | Includes |
| --- | --- |
| Default | Periodic and Hall solvers, circuits, experiments, live helicity, checkpoints and field export |
| `cert` | Integer replay, mesh witnesses, midpoint and branch binding, layer and wave checks, NativeCt tangents |
| `rlvr` | All of `cert`, seeded environments, replay and the `mhd_rlvr` CLI |

Every build checks solver acceptance before installing a step. The default
build includes frozen, directional, temporal and resistive Hall checks.
With `cert`, pure Hall states also retain the preceding face flux for
branch replay. Clones and restored states start fresh histories.
Use `cargo install --path . --features rlvr --bin mhd_rlvr` for the CLI.

### Moving from 0.2

- Import native types from `mhd::interop`, including `Grid3`, `Stokes3Limits`,
  `Circuit` and `SolveOptions`. Use `StepLimits::for_grid` for a preset or
  `StepLimits::new` for explicit settings. A step rechecks edited tolerances.
  Use `CouplingWorkspace::max_depth()` to size Anderson history.
- Read accepted periodic results through methods. For example,
  `receipt.energy.ohmic_heat` becomes `receipt.energy().ohmic_heat()`.
  Borrow the allocation with `cell_ohmic_heat()` or consume either periodic
  receipt with `into_cell_ohmic_heat()`. Use the same field-to-method change for
  `HallCtReceipt`, including `step()` and `energy_defect()`. Keep a fallback
  arm for extensible errors.
- Enable `cert` for offline checks. Look for the checked operation in the
  parent module of each former `kernel`. Some low-level functions are now
  internal. For the eight-site-per-axis Hall witness, call
  `certs::hall::h2_shadow::verify_ideal_hall_negative_energy_n8_boxed`
  without supplying `IdealNegativeEnergyScratch`. The checker allocates
  its own buffers.
- With `cert`, use `mhd::replay::{thermal, neutral, accretive_repair}` for
  those three families. Signed-current replay, including `native_ct` and
  `midpoint`, lives under `mhd::signed_current_replay`. Shared arithmetic
  and the tangent remain in `mhd::cert::common` and
  `mhd::cert::ct_induction::tangent`.
- Enable `rlvr` to use environments or replay transcripts. Feature selection
  leaves the transcript and JSONL formats unchanged.

In 0.3, `Case::limits()` returns a copy. Edit it and call
`case.set_limits(limits)?` before borrowing the case for a run. See the
[checked example](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/case.rs).

Eddy current, flux change and work observations borrow the state or receipt.
Compare them directly, call `value.to_f64()?` for a rounded observation or
reconstruct the fraction from `value.to_signed_bytes_le()`. Both integers are signed
little-endian bytes, numerator first. A positive denominator can need a
zero byte at the high end to keep its sign. The eddy solver enforces its
resource limits internally.

## Run from source

Build with Rust 1.98 or later and sibling source checkouts of Max 0.2.0 in `../max` and Navier 0.5.0 in `../navier`. No other sibling checkouts are needed. The lockfile matches those releases, so `--locked` can fail with later development versions.

```sh
cargo run --locked -- 4
```

The command runs four steps of a periodic magnetic shear and writes CSV with time, kinetic energy, Ohmic heat, viscous loss, energy balance and endpoint residuals.

## Library

For small SI experiments, [`case::grid`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/case.rs) accepts up to 64³ cells.
`Case::uniform` takes one conductivity. `Case::from_fn` samples it at oriented
face centres. Read the model with `case.model()`. To change a tolerance, edit the copy
returned by `case.limits()` and call `case.set_limits(limits)?` before
borrowing a state. A rejected change leaves the previous policy intact.
`case.budget()` supplies native credits for the configured number of trials.
The absolute tolerances assume order-one data. Set them to match the scale
and accuracy of the experiment.

For explicit resource limits and native circuit models, `mhd::interop` exposes the grid, solver and circuit types. For example, build a `PeriodicMhd3` from a Navier `Grid3`, constant positive density and kinematic viscosity, one positive conductivity per face, and a uniform magnetic induction vector. All inputs use SI units. Conductivity and normal velocity follow `Grid3::faces()` in x/y/z blocks. The grid admits at least three cells per axis. Each periodic seam appears once with its native orientation.

Call `PeriodicMhd3::state` with the starting velocity, time and a divergence limit. The resulting `MhdState` borrows the model. `advance` takes a timestep in seconds, `StepLimits`, and a mutable `StepBudget`. It returns a `StepReceipt` with the accepted endpoint's electric solution, measured momentum and divergence residuals, energy ledger and the per-cell Ohmic energy allocation. [Doctested library example](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/lib.rs)

Acceptance installs velocity, kinematic pressure and time together. Refusal or cancellation leaves the installed state intact and charges any native work already spent. The budget covers Stokes trials and endpoint measurements. Potential solves use their own per-solve limit. Cancellation is checked before and after each potential solve, and during the Stokes solve, circuit energy scan and cell heat allocation.

## Physical presets

Hold the [physical setup](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/case/presets.rs) fixed while changing the mesh.
All reference scales are in SI. The characteristic length L is independent
of the cell size. For instance, this run keeps Ha = 8 and N = 2.

```rust
//! Periodic damping at fixed Hartmann and interaction numbers.

use mhd::{interop::Axis3, case::{Hartmann, Reference, grid}};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let shear = Hartmann {
        reference: Reference { length: 4.0, speed: 1.0, density: 2.0 },
        hartmann: 8.0, interaction: 2.0, conductivity: 1.0, axis: Axis3::Y,
    };
    let case = shear.build(grid([8, 8, 4], [4.0; 3])?)?;
    let mut state = case.uniform_state([1.0, 0.0, 0.0], 0.0)?;
    let step = state.advance(0.01, case.limits(), &mut case.budget()?)?;
    assert!(step.energy().ohmic_heat() > 0.0);
    Ok(())
}
```

| Setup | Resolved quantities |
| --- | --- |
| `Hartmann` | ν = NUL/Ha² and B² = NρU/(σL) on a periodic grid |
| `HallWave` | η = UL/Rm, B₀ = SU√(μρ)/Rm and Hall coefficient dᵢ/√(μρ) |
| `EddyRing` | σ = Rm/(μUL) with circumference L and prescribed total inductance |

`HallWave::spec` leaves the initial face flux to the caller. Use the
`induction` field alone for an uncoupled Hall-CT experiment. The ring
reference speed sets conductivity. Drive voltages are supplied separately.
The [Lean scaling laws](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Bridges/CaseScaling.lean) apply before
rounding. The builders round each derived coefficient once and refuse
overflow or a positive result rounded to zero. If the segment length or conductance
is subnormal, rounding can change the effective loop resistance by a large
fraction under refinement. Check the material and length scales.

## Sampling a run

Use [`experiment::Run`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/experiment.rs) with successive absolute times
in seconds. `step` takes the live clock, one target and a closure performing
a single native step. It returns every accepted receipt, including intermediate
steps. Retain `PeriodicSample` or a Hall receipt per step to track dissipation
between frames. `eddy` uses the exact winding clock. A refusal preserves
earlier steps. Continue from the installed time with the same target.

### Restarting a trajectory

[`io::checkpoint`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/io/checkpoint.rs) writes a versioned binary frame
from a periodic, Hall-CT or coupled Hall state. `Frame::save` replaces one file
atomically. `write_to` streams to any writer. Use `read_periodic` or
`read_owned` with the same compiled model, site and byte limits, and a
divergence ceiling in 1/s. A successful load preserves the field words,
time and cumulative step count and recomputes divergence.

Capture installed fields with `Frame::hall` or `Frame::coupled`. On
restore, `read_hall` checks a net flux ceiling in Wb. `read_coupled`
also checks net volume flow in m³/s and absolute mean pressure in Pa.
Allow for rounding of each cell after the solver enforces zero mean.
The reader checks the exact sum and preserves every pressure word.

A new step can supply a fresh Hall branch certificate. An integer
midpoint chain anchored at the run origin cannot continue across
a checkpoint at a nonzero step.

For reproducibility record the solver build, floating-point environment,
work limits, forcing and observation schedule alongside the frame.
The checksum detects accidental corruption. A frame cannot certify its
producer, the step history or work already spent.

### Magnetic shear

```text
cargo run --locked --example magnetic_shear -- shear-output > shear.csv
```

The optional output directory must be new. Each series has four frames and
a `series.pvd` index. The CSV reports **every** step. A frame's `ohmic_heat`
is the last step's cell deposit, in J. Compare the measured amplitude with
`backward_euler` for the fully discrete reference and `continuum` for the
continuum exponential. The example checks the entire staggered velocity
field, the viscous loss and the deposited heat on three meshes.

For velocity along z, field along y and x/y mode numbers (m, 1), the
[charge projection](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Joule/ShearMode.lean) retains b/(a+b) of
the unprojected drive power. Here a = 4 sin²(πm/n), b = 4 sin²(π/n).
The midpoint transfer adds a factor 1 − a/4, the oriented quadratic
1 − 3(a/4)²/4. At m = 2 and n = 4 these are zero and one quarter.
The analytic comparison uses a periodic shear without wall friction.

### Axial magnetic helicity

[`axial_helicity`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/simplicial_helicity/axial.rs) takes the grid shape,
Hall-CT face flux triples in Wb and a propagation axis. It returns magnetic
helicity in Wb² for the plane-averaged transverse field after subtracting
the mean. Use it to track handedness or dissipation of an axial wave in a
constant guide. Oblique modes and the axial component are discarded.
A zero value cannot rule out helicity in other modes.

The [periodic primitive](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Helicity/Axial.lean) closes exactly.
The two-pass computation uses integer numerators through the final
rounding and stores no auxiliary field.

### Full periodic magnetic helicity

[`periodic_helicity`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/simplicial_helicity/spatial.rs) also sees oblique
modes. Pass the same grid shape and lower-face flux, and an absolute
correction ceiling in Wb. Start with zero for a field constructed as an
exact periodic curl plus a uniform guide. The diagnostic removes the guide
and checks the curl of its reconstructed edge potential at every face.

For rounded solver output choose a ceiling based on your flux error budget.
Record both `whitney` in Wb² and `max_correction` in Wb. A nonzero
correction means the helicity describes a nearby solenoidal field. The
reported correction bounds the change of each face integral only. Changing
the origin or order of integration can change that correction. The scan
stores one offset triple per line along the longest axis.

### Restart an oblique mode

```text
cargo run --locked --example oblique_restart -- restart-output > restart.csv
```

The [experiment](https://github.com/LupumLabs/marcellus/blob/main/mhd/examples/oblique_restart.rs) evolves a 4³ periodic grid
at unit spacing and permeability. It adds a 1 T guide to the curl of an
edge potential (cos θ, sin θ, −cos θ − sin θ)/32 Wb, with θ = π(x+y+z)/2.
All axial projections of the fluctuation vanish. Its initial Whitney
helicity is −1/32 Wb² and its energy is 3/8 J.

The Hall coefficient is zero and η = 1/8 m²/s. The grid decay rate is
λ = 6η. Each free midpoint step multiplies the amplitude by
g = (1 − λΔt/2)/(1 + λΔt/2). Compare `midpoint_Wb2` to the measured
`whitney_Wb2`. The `semidiscrete_Wb2` column uses exact time evolution
on this grid. All three helicities scale as amplitude squared.

At 0.25 s read the same `switch-*.mhd` checkpoint twice. One branch
continues freely, checking receipts and the exact checkpoint bytes against
an uninterrupted run after every step. The other applies −λ times the
predicted switch potential as an external edge EMF. Its work replaces
Ohmic loss. This constant drive depends on the timestep. Both series
include the common prefix and end at 0.5 s. Compare the free branch
at 16, 32 and 64 steps/s to isolate temporal error. Omit the directory
to run the same experiment with in-memory checkpoints.

### Hall quadrupole and flux transfer

```text
cargo run --locked --release --example hall_reconnection -- sheets > sheets.csv
```

Open `sheets/resistive/series.pvd` and `sheets/hall/series.pvd` side by
side. Color the z component of `magnetic_field` with the same limits
(±0.15 T) and inspect `current_density_magnitude`. Omit the directory
for CSV only. Both runs include the initial state and 32 steps of 0.25 s.

The [double Harris sheet](https://github.com/LupumLabs/marcellus/blob/main/mhd/examples/hall_reconnection.rs) reverses a
1 T field at y = 16 and 48 m with a 2.5 m tanh scale. On 64 × 64 × 1
unit cells, add the CT curl of −cos(2πx/64) sin(2πy/64) Wb on z edges.
Dyadic samples admit exactly zero initial divergence. Density and
permeability are one in SI units, η = ν = 1/32 m²/s and the initial
velocity is zero. Only the Hall coefficient changes, from 0 to 3.
The nonlinear Hall EMF sees the evolving field. The fluid tangent uses a fixed
x guide of 1/8 T for Lorentz and motional coupling. The experiment
cannot establish a fully nonlinear reconnection rate.

`psi_Wb` measures A_z(X) − A_z(O) along y = 16 m, x = 0 (O) to 32 m
(X), using the negative sum of native y fluxes. `delta_psi_Wb` measures
change from the seeded 2 Wb. At 8 s expect approximately 1.981 Wb
in the control and 2.029 Wb in the Hall run, with peak |Bz| of 0 and
0.141 T respectively. `quadrupole_T` averages Bz with alternating
quadrant signs around both X points, positive weight in the upper right.
`odd_defect` is the largest sum in absolute value over reflected Bz
pairs in either axis divided by twice the peak, defined as zero for a
zero field. The y-axis helicity projection discards oblique structure.

The ledger gives step losses and residuals (zero at initialization).
`segment_defect_J` bounds the cumulative energy imbalance using native
step enclosures. With `--features cert`, `native_ct_work=paired` checks
the exact integer tangent work identities on each quantized snapshot.
It does not certify the floating trajectory or a pure Hall branch.

### A Hall pulse crossing a material interface

```text
cargo run --locked --release --example hall_packet -- packet > packet.csv
```

Open `packet/{alfven,uniform,inclusion}/series.pvd` separately. Compare
the z component of `magnetic_field` and `current_density_magnitude` at
the same time and scale. All three runs have identical initial fields
and include 20 steps of 0.25 s on 32 × 16 × 16 periodic unit cells.
Omit the directory to write only CSV.

The [packet](https://github.com/LupumLabs/marcellus/blob/main/mhd/examples/hall_packet.rs) is the CT curl of a compact
z-edge potential added to a 1 T x guide. For offsets (x,y,z) from
(16,8,8) m, use A_z = 0.25 cos(1.05 x) max(0, 1 − r²)³ Wb with
r² = (x/4)² + (y/5)² + (z/5)². Sample A_z at z-edge midpoints and
round to the nearest multiple of 2⁻⁴⁰ Wb (ties away from zero) before
taking the curl. This gives exactly zero initial divergence. Velocity
starts at zero. The fixed fluid guide equals the background. Density
and permeability are one in SI units and η = ν = 1/128 m²/s.

The Hall coefficient is 0 in the control and 1.5 in the uniform run.
The inclusion raises it to 3 in 112 cells whose centers lie within
3 m of (24.5,8,8) m. Compare against **uniform** to isolate scattering.
The control checks both transverse y modes at axial wavenumber π/2
against their discrete midpoint solution. The two Elsasser rates
on this grid are −2η ± i. Even this control has grid dispersion.

The target and downstream columns sum |B − guide|²/2 on cell centers
inside that sphere and at x ≥ 28 m respectively. These are regional
snapshots in joules. They differ from the native face energy ledger
and give no integrated transmission coefficient on this periodic box.
`rotation_x` measures handedness for transverse pairs a,b = (By,Bz)
one cell apart in x, both in the right half of the box. It divides
twice the sum of det(a,b) by the sum of |a|² + |b|², with zero
for no signal. The energy ledger and optional NativeCt checks have
the same meaning as in the double-sheet experiment.

### Hall dispersion and decay

```text
cargo run --locked --features cert --example hall_waves -- wave-output > waves.csv
```

Six modes run on 2 × 2 × n periodic grids with n = 8, 16, 32, length
8 m and guide 1 T. Each uses the same output times through 1/16 s.
`phase_rad` is the phase of the measured complex mode Bx + i By after
removing the positive spatial phase. Compare it with `midpoint_rad`
for the discrete prediction and `continuum_rad` for the continuum law.

For axial spacing Δz, write K = 2 sin(π/n)/Δz and k = K cos(π/n).
The induction frequency is h = dᵢ k². The coupled frequencies solve
ω² − hω − k² = 0 at unit Alfven speed, including both signs with
dᵢ = 0. The [midpoint factor](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Hall/Waves.lean) is
(1 + z)/(1 − z), z = Δt (−ηK² + iω)/2. Viscosity equals diffusivity
in coupled runs. Use 2π/8 in place of both wavenumbers and the exact
exponential for the continuum reference. Axial helicity uses native face
fluxes. The example checks both losses
and all magnetic flux and velocity components.

Each ideal Hall row carries a conditional [point or slab endpoint
bound](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/hall_ct/certify/branch.rs) in Wb for that one installed step,
including reconstruction mismatch. It assumes the producer's physical
anchor, continuous centers, lift, slab estimates and any point attachment.
Each resistive Hall row gives a lower bound on the Hodge-scaled Jacobian's
least singular value using the exact midpoint current before commit.
These certificates establish
neither continuum accuracy nor accumulated trajectory error. Coupled
rows carry neither certificate. All `_bits` columns preserve directed bounds
as hexadecimal binary64 words. Empty cells mean inapplicable.

The last three columns on coupled rows come from
[`experiment::CoupledTrajectory`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/experiment/drift.rs). They bound
changes since the initial state in the mean normal flux of any grid cut
(Wb per face), each cell's net outgoing flux (Wb), and the absolute
energy balance |ΔE + viscous loss + Ohmic loss| (J). The bounds assume
the native per-step enclosures. The sums round upward once at readout.
Recombining rounded energy columns can give a different result. Starting
a new observer after a restart measures only that new segment.

### Driven ring and free decay

```text
cargo run --locked --example eddy_ring -- ring-output > ring.csv
```

The 7 m ring has ideal resistance 1 Ω and inductance 0.25 H.
A 1.25 V source against a 0.25 V motional drop drives it from rest
through 0.5 s. Both turn off for the next 0.5 s. Compare `current_A`
with the continuous solution 1 − exp(−4t) during the drive and an
exponential decay from the switch current afterward.

The example uses 2, 8, 25 and 32 links at 8, 16 and 32 steps per second.
It checks the [discrete law](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Eddy/Pulse.lean) using the
assembled resistance, including conductance rounding. `delta_R_ohm`
subtracts the ideal resistance before rounding. At every step the exact
cumulative source work equals mechanical work plus magnetic storage and
heat. [`eddy::Exact`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/eddy.rs) borrows one value. Use `to_f64()` for
a single rounding at output or `to_signed_bytes_le()` to recover the
reduced numerator and positive denominator without loss.

The series unwraps the ring along x. Each cell shows midpoint potential,
current and induced voltage on its outgoing link, and heat deposited
during the last step. Individual potentials and induced voltages depend
on the spanning forest gauge. Use loop totals for mesh comparisons.

## Discrete step

Let `R` reconstruct all three velocity components on each current face. Its normal component is the native face velocity. By default each transverse component is a four-point average over the two cells' incident faces. Max solves the closed circuit with motional voltage from `R u × B`. The same currents produce the integrated Lorentz forces and Ohmic heat. Each transverse sum rounds once from the stored velocity words. The fluid receives `Rᵀ F / (ρV)` as acceleration, with each transpose row divided by the exact product of the stored density and cell volume before rounding. The model admits a mass product whose binary64 projection is positive and finite. Each cell rounds its half of the timestep times the exact sum of its incident Ohmic face powers.

Use `model.with_transverse_transfer(TransverseTransfer::OrientedQuadratic)`
before creating a state to select a signed nine-point tensor rule and its
force transpose. The one-dimensional weights are `(-1, 6, 3)/8` toward the
half step. This preserves magnetic damping in the [alternating shear
test](https://github.com/LupumLabs/marcellus/blob/main/mhd/tests/coupling.rs). It breaks reflection symmetry and can overshoot
the input range. A nonfinite result refuses the step. The [projected heat
bound](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Joule/ResolvedShear.lean) applies to a unit grid with
constant material, y-directed field and z-independent z velocity.

Navier solves backward Euler with each proposed Lorentz load. The coupling then solves the circuit at the trial velocity and measures the momentum residual with that endpoint's own load. An accepted step meets the fluid and current tolerances and bounds the measured signed defects in force transfer, heat transfer, closed-circuit electromagnetic work and full energy balance. The full balance adds the kinetic energy change, backward-Euler temporal loss, viscous loss and the Ohmic heat allocated to cells. The ledger reports pressure, momentum and current residual work separately.

Strong Lorentz coupling can require a smaller timestep for Picard convergence.
For an alternative, allocate `CouplingWorkspace::for_model(&model, 8)?` and
call `state.advance_with_anderson(dt, limits, &mut workspace, &mut budget)?`.
This starts with zero load and accelerates the measured acceleration residual
with a bounded history. Each trial performs one Stokes solve and one potential
solve. At depth d the reusable workspace holds 2d + 4 binary64 values per face
for Anderson history plus 6 values per face and 1 value per cell for reusable
velocity, induction, and cell-heat scratch (or allocate
`QuasiStaticWorkspace::for_model(&model)?` for Picard scratch alone).
History resets between calls. The trial limit and depth bound the extra vector
operations separately from native work credits. Initial damping uses the scale
of the source velocity. It offers no convergence guarantee.

The full-step energy gate compares the exact balance of the stored velocities, native diffusion coefficients, cell volume, timestep, density and allocated cell heats to the joule limit. Navier applies density before rounding both kinetic energies, temporal and viscous losses, force work, pressure work and momentum residual work. Pressure and momentum work use the candidate’s measured binary64 divergence and momentum rows. The receipt rounds the full balance and the sum of allocated cell heats separately to binary64. The electromagnetic gate sums the stored signed mechanical and Ohmic face powers and multiplies by the timestep exactly before comparing with the joule limit. The circuit heat and Lorentz work each round once after time integration of the corresponding stored face powers. Heat and force transfer compare those projections with the allocated heat and native work. Field-error bounds require separate residual and rounding certificates.

## Eddy currents

Use `eddy::EddyModel::new` with a zero-port Max circuit, one signed turn
column per winding in face order, and a symmetric positive semidefinite
inductance matrix in henries. Each winding must close at every cell even at
zero current. The winding span selects the allowed currents. A full cycle
basis retains every circulating mode. The model supports up to 128 cells,
128 links and eight loop coordinates.

For a periodic pair with distinct A to B and B to A links of 2 S and 1 S,
use turns `&[&[1, 1]]`, inductance `&[&[0.25]]` and initial current 1.5 A.
Over 0.25 s, apply a 5 V source on the first face and a motional voltage of
-1 V on the seam. The midpoint current is 2 A and the endpoint is 2.5 A.
The source delivers 2.5 J. Magnetic storage and mechanical work take 0.5 J
each. The remaining 1.5 J of heat is the same loss viewed by link (0.5 J
and 1 J) or by cell (0.75 J each).

The state advances on exact rational values of the supplied binary64 data.
Reduced fractions are checked against a precision budget, so long or
ill-scaled runs can refuse an interval. Refusal preserves time and currents.

## Implicit Hall induction

The separate [Hall CT runtime](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/hall_ct.rs) advances face flux on a periodic
rectangular mesh. The default iteration is Picard. To use matrix-free Newton
corrections, allocate `HallCtWorkspace::for_model_with_newton(&model, 8)?` and
pass it to the same `prepare` or `advance` call. One bounded GMRES cycle per
trial uses the analytic Hall and resistive derivative and a right inverse for
a uniform background. The [Fourier solve](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/hall_ct/solver/whistler.rs)
retains staggered phases, the averaging stencil and the longitudinal mode.
The transform tables are built once. The extra workspace costs 192 + 24d bytes
per site at Krylov dimension d, plus transform tables and line scratch.

The binary64 proposals can stall or overflow. Acceptance always uses the native
scaled Faraday, divergence and energy checks. Solver convergence alone establishes
neither branch identity nor temporal accuracy. The [stiff comparison](https://github.com/LupumLabs/marcellus/blob/main/mhd/examples/hall_stiff.rs)
reports discrete residuals and elapsed time excluding setup on increasingly
large boxes at fixed spacing. Logical work credits include FFT levels and
orthogonalization. They are not measurements of elapsed time.

```sh
cargo run --release --locked --example hall_stiff
```

For isolated material inclusions, use
`HallCtWorkspace::for_model_with_newton_background(&model, 3, k0)?` with
the surrounding signed Hall coefficient. This keeps a single large
coefficient from shifting the Fourier inverse across the whole grid.
The Jacobian and acceptance checks retain the actual material. The original
Newton constructor still averages the product of coefficient and field.

For a uniform field and pure Hall, changing s sites adds rank at most 2s.
With an exact reference inverse the first 2s + 1 Krylov vectors suffice for
the [linear solve](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Hall/HallDefectRank.lean). Rounding and
nonlinear corrections can require more work. Compare the two references with
`cargo run --release --locked --example hall_inclusion`.

For unforced pure Hall, call `step.certify_frozen(criterion, &mut budget)?`
on a prepared step. Success returns the transition and an error bound before
commit. Refusal drops the candidate. `FrozenCriterion::InitialFluctuation`
checks uniqueness along the entire branch from zero. Its sufficient factor
depends on the fluctuation around a constant guide. `MidpointCurrent` uses
the accepted trial's gathered current and bounds a single step, even when
the initial fluctuation test is inconclusive. Both use the full Faraday
defect to bound unweighted endpoint field error in tesla. The
[Lean proofs](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Hall/HallFrozenStencil.lean) assume valid numerical
enclosures. The Rust stencil and outward rounding remain trusted.

For smooth currents on refined meshes, `step.certify_directional(&mut budget)?`
tests how fast the coefficient-weighted current varies. Two billed grid passes
reuse existing scratch and sum the squared defect on individual faces. The
[integer sum](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Bridges/HallSquare.lean) is verified through Aeneas.
The [endpoint theorem](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Bridges/HallDirectional.lean) assumes valid
floating-point enclosures. It gives uniqueness at this step only. The defect
tolerance can still tighten with refinement. Compare the two midpoint tests
on a fixed physical cube with `cargo run --release --locked --example hall_refinement`.

To check **local time accuracy**, call
`step.certify_temporal(max_error_tesla, &mut budget)?` before commit. The
limit bounds the unweighted Euclidean distance from the candidate to the
continuous-time pure-Hall solution on the same grid, starting at the installed
field for the requested duration. The check requires zero forcing and
resistivity, reuses workspace buffers and costs 51 site passes. Refusal
drops the trial, so a caller can retry with a shorter duration.
It excludes accumulated and spatial error.

The [four-site wave](https://github.com/LupumLabs/marcellus/blob/main/mhd/examples/hall_temporal.rs) has a step with exactly zero
Faraday residual and more than 0.02 T of time error. Run
`cargo run --release --locked --example hall_temporal` to compare the
[exact rotation](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Hall/HallTemporalWhistler.lean) with the
[certified bound](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/Mhd/Bridges/HallTemporal.lean). The comparison
assumes valid floating-point enclosures of the native stencils and scalar bounds.

For a **multi-step wave comparison**, enable `cert` and start a
[`WaveRun`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/hall_ct/certify/wave.rs) with registered material moments,
reference point samples and an initial energy bound. Each unforced pure-Hall
step measures the transverse field against a positive layered reference
taking the same midpoint steps. The run reports spatial, initial, accumulated
residual and final observation errors in T √m. A step exceeding the requested
bound leaves both the state and the error history intact. The comparison
assumes valid physical inputs and numerical enclosures. It excludes the
time error of the reference midpoint scheme. Run the heterogeneous example
with `cargo test --locked --features cert --doc wave`. [Proof and assumptions](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/README.md#inexact-midpoint-trajectories)

For a link with measured dynamic response, [`pencil::complete`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/certs/hall/pencil.rs)
certifies a positive local mass with one internal amplitude. It keeps
the signed coupling that scalar compliance misses. With two measured
loads, [`pencil::complete_pair`](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/README.md#two-internal-amplitudes)
retains the signed bubble coupling and certifies the four-coordinate mass.
Both local models leave `WaveRun` and its restart state unchanged.
Use [`resonance::orientation`](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/README.md#resonant-orientation-words)
to generate reflected test layers on arbitrary grids with more than four
cells per carrier period.

For signed Hall reversals, the `cert` function [`reversal::certify`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/certs/hall/reversal.rs)
checks a bound on the joint reconstruction error of a visible wave and
its companion. For incident data (1,0), `reversal::quarter_turn` takes
just the two squared column bounds and encloses the full field error
through a quarter turn and the terminal loss of squared norm.
For the four registered sharp and ramp profiles, `reversal::graded_quarter`
selects the orbit and both bounds. The [graded integration proof](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/README.md#graded-cell-integration)
checks them on the exact cell. The physical interpretation requires a
contractive realization of the generator and a loss balance. A vanishing
visible signal alone cannot distinguish reversible transfer from physical loss.

For partial records, [`omission::certify`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/certs/hall/omission.rs)
checks a tolerance for scalar loss since restart. Subtract modeled retained
survival from its exact rational offset. This requires exact masses and
[window bounds](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/README.md#loss-from-a-partial-record) on the model,
coupling and omitted survival. Keep the full state to continue the wave.

## RLVR environment

The [`rlvr`](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/rlvr.rs) module turns `mhd`'s Hall-CT and owned 3D periodic
Stokes-MHD (`OwnedMhdState`) runtimes together with their numerical certificates
into a seeded Reinforcement Learning with Verifiable Rewards (RLVR)
environment with zero extra Cargo dependencies. Every transition separates hard
soundness, certificate, safety, and budget gates (`GateReport`) from continuous
task metrics (`ObjectiveScore`), and rolls back physical state atomically on any
refusal while retaining billed logical work credits. Non-cancelled episodes on
canonical seeded tasks export a version-2 SHA-256 `Transcript` (`MHDRLVR\x02`,
whose binary encoding requires finite action values). `replay_and_verify` and
`replay_and_verify_parallel` rebuild the task from its seed, check the digest
and recompute the verdict.

The environment itself is not extracted or proved in Lean. Its gates trust the
native stencils and outward rounding.

| Task family (`TaskKind`) | Backend | Control action | Gate | Failure mode caught |
| --- | --- | --- | --- | --- |
| `AdaptiveWhistler` | Pure-Hall CT | Timestep, solver (`Picard` / `Anderson` / `Newton` / `NewtonBackground`), relaxation | `certify_temporal` + `certify_frozen` pre-commit | Temporal reward hacking (zero Faraday residual with large ODE error) |
| `ResistiveControl` | Resistive Hall CT | Sinusoidal `CoilDrive` modes, timestep, solver | `certify_resistive_coercivity` + outward-rounded peak edge-current safety bound, exact comparison with the energy band | Unstable Hall shear or over-current coil spikes |
| `BranchWitnessSynthesis` | Pure-Hall CT | Continuation slab count + terminal point attachment | Tier-1 `certify_midpoint_branch` | Under-resolved continuation slabs or seam-radius failure |
| `MaterialWaveDesign` | Layered Hall CT | Per-cell Hall coefficient profile + timestep | Multi-step `WaveRun` accumulated-defect bound | Material profiles whose wave dynamics depart from the reference |
| `StokesShearControl` | Periodic 3D Stokes-MHD | Per-step 3-axis imposed induction, timestep, Anderson depth | `BigInt` energy balance within the joule limit, lower bound on the cumulative Ohmic heat, error bound on the kinetic energy band, cap on each cell's heat in a single step, optional Tier-1 `MidpointModel` binding | Thermal hotspots, work-balance violations, or braking that exists only in a coarse timestep |

What a verified episode does not establish:

- **`AdaptiveWhistler`** bounds the time error of each step from the stored state on the same grid. It does not bound the error accumulated over the episode or the spatial discretization error.
- **`ResistiveControl`** compares the exact energy of the installed field with the target band. It does not certify time accuracy. Seeded tasks in this family keep the timestep small. A custom `max_timestep` is the caller's responsibility.
- **`BranchWitnessSynthesis`** bounds the distance to the solution of the midpoint equation for one step. It does not certify time accuracy.
- **`MaterialWaveDesign`** is decided by its accumulated-defect limit in seeded tasks. The limit is proportional to the timestep, so a short timestep cannot hide a wrong profile. The seeded field-error limit is far above the field size and does not constrain the design. On the four-cell `Easy` grid, different profiles can have identical wave dynamics.
- **`StokesShearControl`** requires every kinetic energy that the exact flow on the same grid could have after the same inductions to lie inside the target band. The bound covers the time error of backward Euler and whatever the solvers left open. It is evaluated with outward rounding from the installed velocity, pressure and potential, not from the reported residuals. The hotspot limit must hold for the reported heat of every cell and for an upper bound on the Ohmic heat that any one cell gets from the exact flow over the step, including its distance from the installed start. That bound is close for short steps and for flows that decay at one rate, as long as the errors of the solvers and of earlier steps are small. When parts of the flow decay at different rates, it can be many times too large on a long step. A step can therefore be refused although no cell gets too hot. The Ohmic heat target must be met by a lower bound on the heat of the exact flow. The observed heats are the backward Euler values.

### Replay scope

The four Hall families replay bit for bit on every platform, including observations, feature vectors, margins, reported error bounds and digests. Their solvers, and the observations of all families, use only operations that IEEE 754 defines exactly, plus the crate's own [elementary functions](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/portable.rs) and [Fourier transform](https://github.com/LupumLabs/marcellus/blob/main/mhd/src/hall_ct/fourier.rs). The crate does not build for 32-bit x86 without SSE2, where the x87 unit rounds every result twice.

`StokesShearControl` also runs Navier's Fourier solve, which uses the platform sine and the FFT kernels that RustFFT selects for the CPU. Its low bits are not guaranteed to match on another build, operating system or CPU. The [recorded episodes](https://github.com/LupumLabs/marcellus/blob/main/mhd/tests/rlvr_portable_replay.rs), which cover every family, difficulty and proposal engine, did match on our x86-64 Linux and arm64 macOS machines. Audit Stokes records on the platform that wrote them. To see whether another platform agrees, run `cargo test --locked --features rlvr --test rlvr_portable_replay -- --include-ignored` there.

`verify-batch --jsonl` compares claimed verdicts exactly, with no tolerance and only `-0.0` treated as equal to `0.0`. One mismatch fails the whole batch. Records written by version 0.2.0 can fail this comparison. `AdaptiveWhistler`, `ResistiveControl` and `BranchWitnessSynthesis` records can differ in the low bits of their margins and error bounds. A `ResistiveControl` record whose energy only rounded onto the edge of the band is no longer verified. The gates of `MaterialWaveDesign` and `StokesShearControl` are stricter now, so their margins, target errors, progress and verified flag can change. Replay the transcripts to write new records. An episode that 0.2.0 verified can replay as unverified.

### Training, evaluation and auditing

- **Branching & dense codecs:** `VecEnv::fork_group` branches sibling rollouts sharing `Arc` models for deterministic parallel stepping; `Observation::to_feature_vector` and `decode_normalized_action` provide dense numeric tensor codecs; `BaselinePolicy` supplies `ZeroControl` and `HeuristicClosedLoop` references across all five families.
- **Anti-reward-hacking scoring & GRPO/RLOO:** `RewardScheme` (`BinaryVerified`, `GatedEfficiency`, `ShapedWithStrictGap`) enforces a strict `>= 0.5` dominance gap between verified (`[1.0, 2.0]`) and unverified (`[0.0, 0.5]`) episodes; `score_group` computes standardized GRPO advantages, leave-one-out centered RLOO advantages, and bounded unbiased `pass_at_k`.
- **Split-safe evaluation, curriculum, and A/B regression gating:** `EvalSplit::{Train, Validation, Test}` derives top-2-bit disjoint seeds via `derive_split_seed`; `BenchmarkSuite::evaluate_parallel` emits SHA-256 digest-bound `SuiteReport`s; `compare_suite_reports` checks paired gains, regressions, and jointly verified credit ratios; `CurriculumScheduler` tracks integer-exact `Easy -> Medium -> Hard` progression with hysteresis and transition generations.
- **Zero-trust dataset auditing & JSONL stdio server:** `RolloutRecord` parses and stores JSONL rollout records (performing structural and header checks), while `audit_rollout_dataset_parallel` replays them, checks digests and rejects any claimed verdict that differs from the replay; `RlvrSession` (protocol v2, 21 commands) and the `mhd_rlvr` binary expose bounded JSONL stdio serving plus standalone `verify`, `verify-batch`, and `benchmark` subcommands.

### Reference baseline (`EvalSplit::Test`, 2 episodes per family)

Reproduce with `cargo run --release --locked --features rlvr --bin mhd_rlvr -- benchmark --split test --difficulty <easy|medium|hard> --episodes 2 --policy <zero_control|heuristic_closed_loop> --threads 4`:

| Difficulty | `zero_control` | `heuristic_closed_loop` | `zero_control` digest prefix | `heuristic_closed_loop` digest prefix |
| --- | --- | --- | --- | --- |
| `easy` | 5/10 (50%, 125,456 credits) | 10/10 (100%, 90,704 credits) | `71368cdee078a28e` | `a1d825aace409a20` |
| `medium` | 4/10 (40%, 287,136 credits) | 10/10 (100%, 432,144 credits) | `0478961072c2a969` | `13c7fda04c73715b` |
| `hard` | 4/10 (40%, 554,912 credits) | 10/10 (100%, 1,049,536 credits) | `fb37bd5f06562367` | `b2719ac292a49b5e` |

Arm64 macOS and x86-64 Linux gave the same digests, pass counts and credits.

### Quickstart commands

```sh
# End-to-end 5-family CSV rollout showcase + JSON SuiteReport on stderr
cargo run --release --locked --features rlvr --example rlvr_rollout

# Bounded JSONL stdio RLVR server (protocol v2)
cargo run --release --locked --features rlvr --bin mhd_rlvr

# Standalone transcript and JSONL dataset auditors
cargo run --release --locked --features rlvr --bin mhd_rlvr -- verify --hex -
cargo run --release --locked --features rlvr --bin mhd_rlvr -- verify-batch --jsonl --threads 4 -

# Parallel split-safe baseline benchmark
cargo run --release --locked --features rlvr --bin mhd_rlvr -- benchmark --split test --difficulty easy --episodes 2 --threads 4
```

`verify` and `verify-batch` exit with 0 when every episode is verified, 3 when replay succeeds but an episode did not reach its goal, and 1 on invalid input or a failed replay. `benchmark` exits with 0 whatever the pass rate, and with 1 if the evaluation fails. The server answers an invalid request with `"ok":false` and keeps running. If an oversized request line continues more than 1 MiB past `MAX_PROTOCOL_LINE_BYTES` without a newline, the server writes the `line_too_long` error response and closes the stdio session cleanly with exit code 0, discarding any remaining queued input. Otherwise it exits with 0 at end of input and with 1 only on an I/O error. Incorrect usage exits with 2.

## Verification

Run `cargo test --locked` for the default build and `cargo test --locked --all-features` for all integrations, examples and library doctests. For the Stokes-MHD model, the suite checks periodic seams, force and work pairing, analytic shear damping, endpoint potential and heat, and rollback after refused steps. It also tests the Hall runtime, the certificate checkers and the RLVR environment.

The crates.io package includes the Rust sources, examples, tests and text fixtures. In the source checkout, `merci verify run default --repo-root .` runs the hygiene and Rust checks, verifies the extractions, and builds the Lean transfer and energy proofs. Use `merci verify list --repo-root .` to see every suite. Use `merci verify run replay helicity-replay restart-replay --repo-root .` for the three replay suites or `merci verify run --all --repo-root .` for all suites, including pressure and independent frontier proofs. The pinned tools and commands are in `proofs/README.md`. The exact models also cover Joule damping, current reconstruction, endpoint error bounds and coupled block spectra. [Proof assumptions and scope](https://github.com/LupumLabs/marcellus/blob/main/mhd/proofs/README.md)

Review the files that ship with `cargo package --list`.

## License

AGPL-3.0-only. The package includes the full text in `LICENSE`.
