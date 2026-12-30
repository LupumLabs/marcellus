# Changelog

What changed in `navier` and the crates released with it, from 0.4.1 on. The git
history has the rest.

## 0.5.0

The Rust crates are `navier` 0.5.0, `navier-core` 0.2.0, `navier-action` 0.3.0,
`navier-env` 0.2.0 and `navier-rounding` 0.1.1. `navier-arith` 0.1.0 and `stokes`
0.2.1 are unchanged. The Python package is 0.5.0.

### What you can run

Start with [five paired experiments](README.md#choose-an-experiment).
Each has a Rust and a Python version with matching CSV columns.

- `navier::flow` advances incompressible flow in 2D or 3D on a staggered
  grid. Choose periodic axes, no-slip or free-slip walls, or different
  conditions at opposite ends. Start at rest or use a supplied vortex,
  shear layer, channel flow or periodic solution.
- Reuse a [2D case](README.md#compare-grids-at-fixed-physical-parameters)
  on different grids. The lid-driven cavity and plane Poiseuille channel
  take a Reynolds number. Rayleigh-Bénard convection takes Rayleigh and
  Prandtl numbers, the aspect ratio and a thermal perturbation. Each
  returns a regular `Flow`. Python offers the same three setups.
- Apply a uniform acceleration or sample a force on moving faces. Attach
  immersed bodies, porous layers or wake treatments. Inspect the reaction
  force, drag work, wall power, shear and friction Reynolds number.
- Carry a scalar with insulated walls, fixed values or prescribed inward
  flux. Attach a volumetric source or sink and couple the scalar to
  buoyancy. Each step reports energy and scalar balances, separating wall
  transfer from the volume source.
- Branch an experiment with `Flow::try_fork` or Python `flow.fork()`.
  Each branch starts on one thread at the same clock, with independent
  fields and forcing. It needs no checkpoint or repeated setup callbacks.
  The [channel shutdown study](examples/channel_shutdown.rs) compares
  continued driving with free decay from the same initial state.
- Measure one position with `PointProbe` or a segment with `LineProbe`.
  The [refinement example](examples/channel_refinement.rs) compares both
  with the analytical velocity profile and repeats the run on four workers.
  Take a `PlanarProfile` or record equally weighted samples with `FieldAverager` and
  `ProfileAverager`. Diagnostics include vorticity, enstrophy, the
  Q-criterion, energy spectra, dissipation, the Nusselt number and
  oscillation frequency.
- Measure `bulk_velocity()` and `scalar_statistics()` without copying
  the grid. The velocity comes from the stored faces. Scalar extrema,
  mean and population variance cover the physical cells at one time.
  Variance uses the unrounded mean and can round to positive infinity.
- Use `Flow::cell_velocity` or `cell_velocity_into` to plot velocity
  on the pressure grid. Python fields expose `face_axis` and
  `positions(axis)` to distinguish staggered components from cell data
  of the same shape. The [energy identity](proofs/Verification.md#verify-velocity-at-cell-centres)
  quantifies what averaging opposite faces can hide.
- Advance directly with `Flow::advance_to` or stream observations with
  `sample_every`. `SampleTimes` computes each target from its index and
  [resumes after the saved clock](proofs/Verification.md#verify-a-sampling-schedule).
  `Trace` stores a bounded scalar series, measures whole periods
  and tests the range of a chosen window against
  absolute and relative tolerances. This checks the signal at observation
  times only. `Trace::time_mean` and `time_integral` weight each interval
  by its duration, with linear interpolation between observations and
  one final rounding per query. The [convection study](examples/convection_onset.rs)
  checks both kinetic energy and heat transfer before reporting a steady
  window. The [Python version](py/examples/convection_onset.py) writes
  the same CSV columns.
- Compare both [cavity centrelines](examples/cavity_centrelines.rs)
  against the reference at Re = 100, or distinguish translation from
  diffusion in the [dye experiment](examples/tracer_mixing.rs). Both
  experiments also run from [Python](py/examples).
- The `io` feature adds `Series` for ParaView and checkpoint v1. Saving
  preserves mixed walls, signed fluxes, drags and sampled fields, including
  the distinction between an absent field and an attached zero field.
  Reload a checkpoint with caller-supplied limits and choose the new
  worker count. `Limits::for_flow` takes the cell and held-face counts from
  a trusted flow and the divergence tolerance from the caller.
  `Series::in_new_directory` refuses any existing directory. Python callbacks
  and worker threads stay local.
- Python exposes the same flow solver through `navier.flow`, including
  inspection and replacement of sampled forcing, wall conditions,
  probes, averages, checkpoints and bounded snapshots of drag faces.
- The [three CSV examples](README.md#flow-measurements-and-bitwise-restart)
  compare a four-worker restart with an uninterrupted run. Keep the same
  binary, processor, time steps and output times when comparing bits.
- `navier-core::staggered` provides the grid kernels and `ExactSum`,
  including checked compact storage and division by factored counts.
  `navier-rounding::Divisor::bounds` returns the tight binary64 enclosure
  of an exact ratio.

### Numerical fixes

The flow fixes below address cases found while developing the new solver.
The tube fix also affects callers of the earlier checked operators.

- The upper bound for a ratio below the finite binary64 range, including
  `-2^1024`, is the most negative finite word. Returning negative infinity
  there could exclude the exact value from a tube.
- Large sums of individually finite rates could overflow before taking a
  reciprocal. Small terms could also disappear beside a large rate.
  The step limit keeps the exponent range, bounds rates upward and takes
  the reciprocal downward. It accounts for overlapping drags, moving
  walls, buoyancy, coupled forces and fluxes meeting at a corner.
- A subnormal time step could make a stage weight vanish. Work and
  integrated scalar input now combine the stage contributions before
  final scaling and rounding. The weighted rate conversion keeps distant
  terms that decide a rounding tie or remain after cancellation.
- Kinetic energy uses one final rounding across all layers. A square
  that overflows or underflows on its own can still contribute after
  volume scaling. Viscous loss and wall power retain jumps that exceed
  binary64 before scaling. Wall shear and friction calculations also
  rescale extreme wall differences before taking the final result.
- A mean wall gradient could overflow before multiplication by a small
  diffusivity. Held-wall flux now rounds after scaling and averaging.
  The Nusselt number keeps the signed wall and cell differences through
  division. A subnormal gap lost to averaging could give 4 instead of 3,
  and opposite extreme plates could give NaN instead of 4.
- Energy residuals keep cancelling terms through the final signed sum.
  A nonfinite divergence sample can no longer disappear in a maximum.
- Drag reaction and fluid work accumulate the signed products before
  scaling. This keeps representable results across very large velocity
  differences and preserves low bits when several drags share a face.
- Point interpolation keeps small positive distances distinct from exact
  wall hits, rounds one axis at a time and skips unused corners. A finite
  wall mixture can survive even when the unscaled products underflow.
- Spatial means and covariances cancel before division. Averages can
  recover a finite flux after two individually overflowing observations.
  Taking the root in scaled units preserves a representable RMS when
  the variance would overflow or underflow.
- A tiny pressure coefficient could round to zero before division by
  a small eigenvalue. The spectral solver changes the order of scaling
  in that range and discards only the real constant mode of a pair.

### Verification and restart

The [verification guide](proofs/Verification.md#flow-in-050) describes the
captured kernels and their premises. The results include stability bounds
for frozen modes, exact reductions across worker partitions, signed
energy and scalar intervals, grid indexing, pressure modes, point interpolation,
line coordinates, spatial variance, clock separation, restart index selection,
sampled ranges, time integrals, drag work and checkpoint framing.
[Restart tests](proofs/Verification.md#compare-branches-and-restarts)
compare the bytes of whole flows. A flow report gives no continuum
error certificate.

Checkpoint loading checks counts, length and header parameters before
reserving field storage. It also verifies both CRCs, the decoded state
and the caller's divergence limit. CRCs detect accidental corruption.
A writer can recompute them for arbitrary content. Existing v1 cases
retain their bytes. A development reader that predates the added tags
cannot load every new v1 file.

### Upgrading from 0.4.x

- Change a `navier = "0.4.0"` requirement to `"0.5.0"` and refresh the
  lockfile. The default `simulation` feature includes `flow` and `io`.
  Use `default-features = false` with `features = ["flow"]` for the
  in-memory solver alone. The Rust minimum is 1.98.
- `navier-core` 0.2.0 holds the 2D grid and checked projection. Verifier
  types such as `Owner`, `WorkMeter`, `Verdict` and `CanonicalId` moved to
  [`hce`](https://crates.io/crates/hce) 0.1.1. `navier::cartesian` exports
  the grid and projection under the same names.
- `navier-action` 0.3.0 and `navier-env` 0.2.0 use those types from `hce`.
  Add a direct dependency on `hce` if you name them. `navier-env` enables
  only `film` by default. Enable `certificates` for the other five
  environments. The feature choice leaves task IDs, seeds and prices
  unchanged.
- When moving from a development build of `flow`, start scalar ledgers
  from `ScalarLedger::ZERO`, use `..` in extensible report patterns and
  include a fallback in non-exhaustive matches. The new `source` field
  records integrated scalar input. `FlowError::ScalarSource` reports
  source errors. Handle `ProfileError` from `FieldAverager::record`
  and `ProfileAverager::record_flow`.
  `SampleLimit` refuses the next observation before changing the averages.
- In earlier development builds a reserved `~nav` prefix on a series stem
  caused a write error. Both constructors now return `SeriesError::Stem`
  (Python `ValueError`) for that prefix in any letter case, before creating
  a file or directory.

### Faster

- While `navier-action` replays a certificate, it remembers up to 16 sign obligations
  it has accepted, and does not check an equal one again. What it charges is
  unchanged.

## 0.4.1

The Rust crates are `navier` 0.4.1 and `navier-env` 0.1.1. The Python package is
0.4.1.

- `navier-env` gives reference solutions for `action`, `observation` and
  `unit_sign` tasks.
- `BinaryVerdictGrader::grade_for_task` pays nothing for a receipt from another task.
  `ActionGapGrader::grade_for_task` pays nothing for a bracket on another model.
  Tasks that differ only in `target_gap` share a model, so a bracket from one earns
  the same reward in the other, though it may not settle it.
- `try_split_seed` refuses an index that would leave its split.
- A `barrier` target with a very long continued fraction no longer overflows the
  stack.
- Python: an audit requires the default budget of a domain unless the auditor names
  another.
- Python: scores for `verl` have no `None` and no `reward` key, and proofs may have
  as many leaves as the kernel takes.
